// png-squeeze-01 entry: a lossless PNG recompressor.
//
// It reads every /input/<id>/image.png (1280x720 RGBA screenshots) and writes a smaller
// PNG of the exact same pixels to /output/<id>/image.png. Lossless means every channel of
// every pixel decodes back identical, a fully transparent pixel's colour included.
//
// How it squeezes:
//   1. Pick the cheapest exact form for the picture: a palette when it holds at most 256
//      colours, grey or grey+alpha when every pixel is grey, RGB when opaque, RGBA
//      otherwise; a single transparent colour can be keyed by tRNS instead of an alpha
//      channel.
//   2. Pick each row's PNG filter by the rule that compresses best (fixed filters,
//      minimum-sum, fewest distinct byte pairs, or brute force: each filter actually
//      deflated after the 32 KiB before it).
//   3. Deflate the filtered bytes with the best of several zlib settings.
//   4. (Revision) An optimal-parsing deflate of my own, kept only when it beats zlib.
//
// Node 22 standard library only; nothing is installed before it runs. Deterministic:
// no clock, no randomness, no file outside /input, /output and this repository is read.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants as Z } from 'node:zlib';

// ---------------------------------------------------------------------------
// PNG plumbing: CRC-32, chunk assembly, Adler-32.
// ---------------------------------------------------------------------------

const CRC_TABLE = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) !== 0 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32Of(bytes, from, to) {
  let c = -1;
  for (let i = from; i < to; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32Of(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const PNG_SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS_OF = Object.freeze({ 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 });
const READABLE_CHUNKS = ['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'];

function chunkOf(type, data) {
  const out = new Uint8Array(12 + data.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  view.setUint32(8 + data.length, crc32Of(out, 4, 8 + data.length));
  return out;
}

function pngOf(chunks) {
  let size = PNG_SIGNATURE.length;
  for (const c of chunks) size += c.length;
  const out = new Uint8Array(size);
  out.set(PNG_SIGNATURE, 0);
  let at = PNG_SIGNATURE.length;
  for (const c of chunks) {
    out.set(c, at);
    at += c.length;
  }
  return out;
}

function ihdrData(width, height, colourType) {
  const data = new Uint8Array(13);
  const view = new DataView(data.buffer);
  view.setUint32(0, width);
  view.setUint32(4, height);
  data[8] = 8;
  data[9] = colourType;
  return data;
}

// ---------------------------------------------------------------------------
// PNG decoding to RGBA.
// ---------------------------------------------------------------------------

function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array) || bytes.length < PNG_SIGNATURE.length) return fail('not a PNG');
  for (let i = 0; i < PNG_SIGNATURE.length; i++) if (bytes[i] !== PNG_SIGNATURE[i]) return fail('no PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = PNG_SIGNATURE.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idatParts = [];
  let sawIdat = false;
  let idatDone = false;
  let ended = false;
  while (at < bytes.length) {
    if (ended) return fail('bytes after IEND');
    if (at + 12 > bytes.length) return fail('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('chunk length out of range');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return fail('chunk without a type');
    if (crc32Of(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail(type + ' fails its CRC');
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!READABLE_CHUNKS.includes(type)) return fail('unread chunk ' + type);
    if (header === null && type !== 'IHDR') return fail('first chunk is not IHDR');
    if (type !== 'IDAT' && sawIdat) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null) return fail('IHDR twice');
      if (len !== 13) return fail('IHDR is not 13 bytes');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return fail('zero width or height');
      if (header.depth !== 8) return fail('bit depth is not 8');
      if (!Object.hasOwn(CHANNELS_OF, header.colourType)) return fail('colour type ' + header.colourType + ' is not read');
      if (header.compression !== 0 || header.filter !== 0) return fail('compression or filter method is not 0');
      if (header.interlace !== 0) return fail('interlaced');
    } else if (type === 'PLTE') {
      if (palette !== null) return fail('PLTE twice');
      if (header.colourType !== 3) return fail('PLTE with colour type ' + header.colourType);
      if (sawIdat) return fail('PLTE after IDAT');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('PLTE is not 1 to 256 entries');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null) return fail('tRNS twice');
      if (sawIdat) return fail('tRNS after IDAT');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null) return fail('tRNS before PLTE');
        if (len > palette.length / 3) return fail('tRNS holds more entries than the palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('tRNS is the wrong size for colour type ' + ct);
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail('tRNS names a sample over 255');
      } else return fail('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) return fail('IDAT chunks are not in a row');
      if (header.colourType === 3 && palette === null) return fail('IDAT before PLTE');
      sawIdat = true;
      idatParts.push(data);
    } else {
      if (len !== 0) return fail('IEND is not empty');
      ended = true;
    }
  }
  if (!ended) return fail('no IEND');
  if (idatParts.length === 0) return fail('no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS_OF[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idatParts.length === 1 ? idatParts[0] : Buffer.concat(idatParts), { maxOutputLength: expected + 1 });
  } catch (err) {
    return fail('IDAT is not one whole zlib stream: ' + String(err && err.message).split('\n')[0]);
  }
  if (raw.length !== expected) return fail('IDAT inflates to ' + raw.length + ' bytes, not ' + expected);

  // Unfilter row by row.
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail('row ' + y + ' has filter type ' + ft);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      samples.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paethPredictor(a, b, c);
      }
    }
  }

  // Expand to RGBA.
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail('pixel names palette entry ' + e + ' of ' + entries);
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, rgba };
}

// ---------------------------------------------------------------------------
// PNG filters.
// ---------------------------------------------------------------------------

function paethPredictor(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

// Row `cur` (stride samples, bpp bytes a pixel, `prev` the row above or null)
// filtered by `type` into out[0, stride).
function filterRowInto(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredictor(a, b, c);
    }
  }
}

// The minimum-sum heuristic's cost: the sum of a filtered row's bytes read signed.
function signedSumOf(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// The fewest-distinct-pairs heuristic's cost: how many distinct neighbouring
// byte pairs a filtered row holds. `seen`/`stamp` are reused scratch.
function distinctPairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// ---------------------------------------------------------------------------
// What the picture holds, and the exact forms it can be written in.
// ---------------------------------------------------------------------------

// A colour as one 32-bit word: r in the top byte, a in the bottom.
function wordOf(r, g, b, a) {
  return (((r << 24) | (g << 16) | (b << 8) | a) >>> 0);
}

function analyseImage(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const w = wordOf(rgba[d], rgba[d + 1], rgba[d + 2], rgba[d + 3]);
      const k = counts.get(w);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(w, 1);
      } else counts.set(w, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((w) => ({
        word: w,
        r: (w >>> 24) & 0xff,
        g: (w >>> 16) & 0xff,
        b: (w >>> 8) & 0xff,
        a: w & 0xff,
        count: counts.get(w),
      }));
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the picture may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at alpha 0,
// and no opaque pixel of the same value. Null when there is none.
function transparentKeyOf(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The picture's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOfType(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// A palette's entries in trial order: transparent ones first (by alpha), then
// by `order` ('count': most used first; 'luminance': darkest first).
function paletteFormOf(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(wordOf(rgba[d], rgba[d + 1], rgba[d + 2], rgba[d + 3]));
  }
  return { plte, trns, indices };
}

// The forms the picture can be written in exactly: each {colourType, bpp,
// samples, plte, trns, filters} where filters lists the filter choices to try.
function formsOfImage(rgba) {
  const { opaque, grey, colours } = analyseImage(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum']],
    ]) {
      const p = paletteFormOf(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKeyOf(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOfType(rgba, ct), plte: null, trns, filters: [0, 1, 2, 3, 4, 'minsum', 'pairs'] });
  return forms;
}

// ---------------------------------------------------------------------------
// Filtering a whole picture by one choice.
// ---------------------------------------------------------------------------

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// The raw data of a picture of `samples` (height rows of width x bpp samples),
// each row behind its filter byte. `choice` is a filter type (0 to 4) for every
// row, or 'minsum', 'pairs' or 'brute' (per-row choice by that rule, the lower
// type on a tie). Brute force deflates each row's five trials at level 4 after
// the 32 KiB written before it and keeps the smallest.
function filteredData(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRowInto(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRowInto(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSumOf(trial[t].subarray(1));
      else if (choice === 'pairs') cost = distinctPairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(
          trial[t],
          before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// The bytes a form's PLTE and tRNS chunks take in its file.
const chunkOverheadOf = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// Screen every form and filter choice at zlib level 6; the winner is the
// smallest total (zlib stream plus its PLTE/tRNS chunks). Brute force is not
// screened here: the driver runs it on the winning form alone.
function screenImage(rgba, width, height) {
  let best = null;
  for (const form of formsOfImage(rgba)) {
    const chunks = chunkOverheadOf(form);
    for (const choice of form.filters) {
      const data = filteredData(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, choice, data, zlib, bytes };
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Final encoding: several zlib settings, the smallest stream kept.
// ---------------------------------------------------------------------------

function bestZlibEncoding(data, bpp) {
  const tried = [
    deflateSync(data, { level: 6, memLevel: 8 }),
    deflateSync(data, { level: 9, memLevel: 9 }),
    deflateSync(data, { level: 9, memLevel: 9, strategy: Z.Z_FILTERED }),
    // memLevel 8 with the filtered strategy wins on some images where the
    // level-9 table (memLevel 9) overfits: i003, i004 and i006 on practice.
    deflateSync(data, { level: 9, memLevel: 8, strategy: Z.Z_FILTERED }),
    deflateSync(data, { level: 9, memLevel: 8 }),
  ];
  // The optimal-parsing deflate beats zlib level 9 on one-byte-per-pixel
  // pictures (palette and grey: i001, i005, i008 on practice). Try it there
  // and keep it only when it is smaller and it inflates back to exactly the
  // filtered data; anything else falls through to the zlib candidates.
  if (bpp === 1) {
    try {
      const opt = optimalZlib(data);
      const bestSoFar = Math.min(...tried.map((t) => t.length));
      if (opt.length < bestSoFar) {
        const back = inflateSync(opt);
        if (back.length === data.length && back.every((v, i) => v === data[i])) tried.push(opt);
      }
    } catch {
      // The zlib candidates below are the fallback.
    }
  }
  let best = tried[0];
  for (const t of tried) if (t.length < best.length) best = t;
  return best;
}

// ---------------------------------------------------------------------------
// Optimal-parsing deflate (my own implementation, in the manner of zopfli):
// a hash-chain LZ77 match finder, a two-pass dynamic-programming parse
// (first priced by the fixed Huffman table, then repriced by the dynamic
// table the first parse implies), and dynamic Huffman blocks of 128 KiB.
// Deterministic: no clock, no randomness, no environment reads. It wins over
// zlib level 9 on one-byte-per-pixel pictures (palette and grey), where long
// runs of equal bytes give the match finder plenty to work with; on RGB/RGBA
// pictures zlib level 9 is better, so the driver only tries it for bpp 1 and
// keeps whichever stream is smaller.
// ---------------------------------------------------------------------------

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymbol(len) {
  let s = 0;
  while (s < 28 && LEN_BASE[s + 1] <= len) s++;
  return s;
}
function distSymbol(dist) {
  let s = 0;
  while (s < 29 && DIST_BASE[s + 1] <= dist) s++;
  return s;
}
const FIXED_LIT_COST = new Float64Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_COST[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_COST[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_COST[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_COST[i] = 8;
const FIXED_DIST_COST = new Float64Array(30).fill(5);

function findMatches(data, start, end, maxChain, niceLen) {
  const n = end - start;
  const mlen = new Uint16Array(n);
  const mdist = new Int32Array(n);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  for (let i = 0; i < n; i++) {
    const pos = start + i;
    if (i + 2 < n) {
      const h = (((data[pos] << 10) ^ (data[pos + 1] << 5) ^ data[pos + 2]) & 65535);
      let cand = head[h];
      let chain = 0;
      let best = 0;
      let bestDist = 0;
      const cap = Math.min(258, n - i);
      while (cand >= 0 && i - cand <= 32768 && chain < maxChain) {
        const a = start + cand;
        const dist = i - cand;
        let l;
        if (best > 0 && (data[a] !== data[pos] || (best < cap && data[a + best] !== data[pos + best]))) {
          l = best;
        } else {
          l = 0;
          while (l < cap && data[a + l] === data[pos + l]) l++;
        }
        if (l > best) {
          best = l;
          bestDist = dist;
          if (l >= niceLen) break;
        }
        cand = prev[cand];
        chain++;
      }
      mlen[i] = best;
      mdist[i] = bestDist;
      prev[i] = head[h];
      head[h] = i;
    }
  }
  return { mlen, mdist };
}

function optimalParse(data, start, end, mlen, mdist, litCost, lenCost, distCost) {
  const n = end - start;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const prevPos = new Int32Array(n + 1);
  const tokLen = new Uint16Array(n + 1);
  const tokDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (!isFinite(ci)) continue;
    const lc = ci + litCost[data[start + i]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      prevPos[i + 1] = i;
      tokLen[i + 1] = 1;
      tokDist[i + 1] = 0;
    }
    const ml = mlen[i];
    if (ml >= 3) {
      const dc = distCost[distSymbol(mdist[i])];
      for (let s = 0; s < 29; s++) {
        const base = LEN_BASE[s];
        if (base > ml) break;
        const L = Math.min(ml, s === 28 ? 258 : LEN_BASE[s + 1] - 1);
        const c = ci + lenCost[257 + s] + LEN_EXTRA[s] + dc;
        if (c < cost[i + L]) {
          cost[i + L] = c;
          prevPos[i + L] = i;
          tokLen[i + L] = L;
          tokDist[i + L] = mdist[i];
        }
      }
    }
  }
  const pairs = [];
  let j = n;
  while (j > 0) {
    const p = prevPos[j];
    pairs.push([tokLen[j], tokDist[j]]);
    j = p;
  }
  pairs.reverse();
  const tokens = [];
  for (const [l, d] of pairs) tokens.push(l, d);
  return tokens;
}

function huffmanLengthsTree(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Array(n).fill(0);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  const heap = syms.map((s) => ({ w: freqs[s], sym: s, left: null, right: null }));
  const swap = (i, j) => {
    const t = heap[i];
    heap[i] = heap[j];
    heap[j] = t;
  };
  const up = (i) => {
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p].w <= heap[i].w) break;
      swap(p, i);
      i = p;
    }
  };
  const down = (i) => {
    for (;;) {
      let m = i;
      const l = 2 * i + 1;
      const r = 2 * i + 2;
      if (l < heap.length && heap[l].w < heap[m].w) m = l;
      if (r < heap.length && heap[r].w < heap[m].w) m = r;
      if (m === i) break;
      swap(i, m);
      i = m;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) down(i);
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      down(0);
    }
    return top;
  };
  const push = (node) => {
    heap.push(node);
    up(heap.length - 1);
  };
  while (heap.length > 1) {
    const x = pop();
    const y = pop();
    push({ w: x.w + y.w, sym: -1, left: x, right: y });
  }
  const root = heap[0];
  // Walk the tree: leaf depths are the code lengths, and `overflow` counts
  // every node (leaf or internal) deeper than maxLen — the count zlib's
  // gen_bitlen uses. Counting only leaves under-corrects and oversubscribes
  // the code (Kraft > 1, inflate rejects it).
  let overflow = 0;
  const walk = (node, depth) => {
    if (depth > maxLen) overflow++;
    if (node.sym >= 0) {
      lengths[node.sym] = depth;
      return;
    }
    walk(node.left, depth + 1);
    walk(node.right, depth + 1);
  };
  walk(root, 0);
  // Length limiting, zlib gen_bitlen style: clamp, then rebalance blCount.
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) {
    if (l === 0) continue;
    blCount[Math.min(l, maxLen)]++;
  }
  if (overflow > 0) {
    let bits;
    do {
      bits = maxLen - 1;
      while (bits > 0 && blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxLen]--;
      overflow -= 2;
    } while (overflow > 0);
    const byFreq = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
    let idx = 0;
    for (let len = 1; len <= maxLen; len++) {
      for (let k = 0; k < blCount[len]; k++) lengths[byFreq[idx++]] = len;
    }
  }
  return lengths;
}

function canonicalCodes(lengths) {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Array(lengths.length).fill(0);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l > 0) codes[i] = nextCode[l]++;
  }
  return { codes, maxLen };
}

class BitWriter {
  constructor() {
    this.out = [];
    this.buf = 0;
    this.cnt = 0;
  }
  bits(value, count) {
    this.buf += value * 2 ** this.cnt;
    this.cnt += count;
    while (this.cnt >= 8) {
      this.out.push(this.buf & 0xff);
      this.buf = Math.floor(this.buf / 256);
      this.cnt -= 8;
    }
  }
  huff(code, len) {
    let rev = 0;
    for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >> i) & 1);
    this.bits(rev, len);
  }
  bytes() {
    if (this.cnt > 0) {
      this.out.push(this.buf & 0xff);
      this.buf = 0;
      this.cnt = 0;
    }
    return Uint8Array.from(this.out);
  }
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitBlock(bw, tokens, data, start, isFinal) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  let p = 0;
  for (let t = 0; t < tokens.length; t += 2) {
    const len = tokens[t];
    const dist = tokens[t + 1];
    if (len === 1) {
      litFreq[data[start + p]]++;
      p += 1;
    } else {
      litFreq[257 + lenSymbol(len)]++;
      distFreq[distSymbol(dist)]++;
      p += len;
    }
  }
  litFreq[256] = 1;
  const litLengths = huffmanLengthsTree(litFreq, 15);
  if (litFreq.filter((f) => f > 0).length < 2) litLengths[0] = 1;
  let distLengths = huffmanLengthsTree(distFreq, 15);
  if (distFreq.every((f) => f === 0)) distLengths = new Array(30).fill(0);
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLengths[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLengths[i] > 0) { hdist = i + 1; break; }
  if (distFreq.every((f) => f === 0)) {
    distLengths[0] = 1;
    hdist = 1;
  }
  const allLengths = litLengths.slice(0, hlit).concat(distLengths.slice(0, hdist));
  const clSymbols = [];
  let i = 0;
  while (i < allLengths.length) {
    const v = allLengths[i];
    let run = 1;
    while (i + run < allLengths.length && allLengths[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) {
        const take = Math.min(left, 138);
        clSymbols.push(18, take - 11);
        left -= take;
      }
      if (left >= 3) {
        clSymbols.push(17, left - 3);
        left = 0;
      }
      while (left > 0) {
        clSymbols.push(0);
        left--;
      }
    } else {
      clSymbols.push(v);
      let left = run - 1;
      while (left >= 3) {
        const take = Math.min(left, 6);
        clSymbols.push(16, take - 3);
        left -= take;
      }
      while (left > 0) {
        clSymbols.push(v);
        left--;
      }
    }
    i += run;
  }
  const clFreq = new Array(19).fill(0);
  for (let k = 0; k < clSymbols.length; k++) {
    const s = clSymbols[k];
    clFreq[s]++;
    if (s === 16 || s === 17 || s === 18) k++;
  }
  const clLengths = huffmanLengthsTree(clFreq, 7);
  const clCodes = canonicalCodes(clLengths);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLengths[CL_ORDER[k]] > 0) { hclen = k + 1; break; }

  const litCodes = canonicalCodes(litLengths);
  const distCodes = canonicalCodes(distLengths);

  bw.bits(isFinal ? 1 : 0, 1);
  bw.bits(2, 2);
  bw.bits(hlit - 257, 5);
  bw.bits(hdist - 1, 5);
  bw.bits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.bits(clLengths[CL_ORDER[k]], 3);
  for (let k = 0; k < clSymbols.length; k++) {
    const s = clSymbols[k];
    bw.huff(clCodes.codes[s], clLengths[s]);
    if (s === 16) bw.bits(clSymbols[++k], 2);
    else if (s === 17) bw.bits(clSymbols[++k], 3);
    else if (s === 18) bw.bits(clSymbols[++k], 7);
  }
  p = 0;
  for (let t = 0; t < tokens.length; t += 2) {
    const len = tokens[t];
    const dist = tokens[t + 1];
    if (len === 1) {
      const b = data[start + p];
      bw.huff(litCodes.codes[b], litLengths[b]);
      p += 1;
    } else {
      const ls = lenSymbol(len);
      bw.huff(litCodes.codes[257 + ls], litLengths[257 + ls]);
      if (LEN_EXTRA[ls] > 0) bw.bits(len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSymbol(dist);
      bw.huff(distCodes.codes[ds], distLengths[ds]);
      if (DIST_EXTRA[ds] > 0) bw.bits(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
      p += len;
    }
  }
  bw.huff(litCodes.codes[256], litLengths[256]);
}

function costsFromTokens(tokens, data, start) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  let p = 0;
  for (let t = 0; t < tokens.length; t += 2) {
    const len = tokens[t];
    const dist = tokens[t + 1];
    if (len === 1) {
      litFreq[data[start + p]]++;
      p += 1;
    } else {
      litFreq[257 + lenSymbol(len)]++;
      distFreq[distSymbol(dist)]++;
      p += len;
    }
  }
  litFreq[256] = 1;
  const litLengths = huffmanLengthsTree(litFreq, 15);
  const distLengths = huffmanLengthsTree(distFreq, 15);
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLengths[i] > 0 ? litLengths[i] : 15;
  const distCost = new Float64Array(30);
  for (let i = 0; i < 30; i++) distCost[i] = distLengths[i] > 0 ? distLengths[i] : 15;
  return { litCost, distCost };
}

// Optimal-parsing deflate: hash-chain match finder, two-pass
// dynamic-programming parse, dynamic Huffman blocks of 128 KiB.
function optimalZlib(data) {
  const bw = new BitWriter();
  let pos = 0;
  const blockSize = 131072;
  const maxChain = 1024;
  const niceLen = 258;
  while (pos < data.length) {
    const end = Math.min(data.length, pos + blockSize);
    const { mlen, mdist } = findMatches(data, pos, end, maxChain, niceLen);
    let tokens = optimalParse(data, pos, end, mlen, mdist, FIXED_LIT_COST, FIXED_LIT_COST, FIXED_DIST_COST);
    const { litCost, distCost } = costsFromTokens(tokens, data, pos);
    tokens = optimalParse(data, pos, end, mlen, mdist, litCost, litCost, distCost);
    emitBlock(bw, tokens, data, pos, end === data.length);
    pos = end;
  }
  const raw = bw.bytes();
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(raw, 2);
  const view = new DataView(out.buffer);
  view.setUint32(2 + raw.length, adler32Of(data));
  return out;
}

// ---------------------------------------------------------------------------
// The PNG of a picture of `form` whose IDAT holds the zlib stream `idat`.
// ---------------------------------------------------------------------------

function pngOfForm(width, height, form, idat) {
  const chunks = [chunkOf('IHDR', ihdrData(width, height, form.colourType))];
  if (form.plte !== null) chunks.push(chunkOf('PLTE', form.plte));
  if (form.trns !== null) chunks.push(chunkOf('tRNS', form.trns));
  chunks.push(chunkOf('IDAT', idat));
  chunks.push(chunkOf('IEND', new Uint8Array(0)));
  return pngOf(chunks);
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(IN_DIR).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(IN_DIR, id, 'image.png'))));
  if (!image.ok) throw new Error(id + '/image.png: ' + image.why);
  const best = screenImage(image.rgba, image.width, image.height);
  // Brute-force filter choice on the winning form alone (a palette's rows are
  // already won unfiltered in practice); keep it when it wins.
  if (best.form.colourType !== 3) {
    const bruteData = filteredData(best.form.samples, image.width, image.height, best.form.bpp, 'brute');
    const bruteZlib = deflateSync(bruteData, { level: 6, memLevel: 8 });
    if (bruteZlib.length < best.zlib.length) {
      best.data = bruteData;
      best.zlib = bruteZlib;
      best.choice = 'brute';
    }
  }
  const stream = bestZlibEncoding(best.data, best.form.bpp);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'image.png'), pngOfForm(image.width, image.height, best.form, new Uint8Array(stream)));
}
