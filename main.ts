// png-squeeze: squeeze 1280x720 RGBA screenshots into the smallest lossless PNG.
// Node 22 stdlib only. Reads /input/<id>/image.png, writes /output/<id>/image.png.
// Strategy: decode the stored PNG, analyse the image (palette / grey / alpha), try
// several colour forms and per-row filter choices, screen each candidate with zlib,
// and keep the smallest. All work is fixed per image (no clock, no randomness), so
// two runs write identical bytes.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- CRC32
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

// ---------------------------------------------------------------- PNG decode
const PNG_SIG = [137, 80, 78, 71, 13, 10, 26, 10];

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

// Unfilter one row of channel samples in place. `prev` is the previous row's
// decoded samples (null for the first row). `bpp` is bytes per pixel.
function unfilterRow(f: number, row: Uint8Array, prev: Uint8Array | null, bpp: number): void {
  const n = row.length;
  if (f === 0) return;
  if (f === 1) {
    for (let x = bpp; x < n; x++) row[x] = (row[x] + row[x - bpp]) & 0xff;
  } else if (f === 2) {
    if (prev) for (let x = 0; x < n; x++) row[x] = (row[x] + prev[x]) & 0xff;
  } else if (f === 3) {
    for (let x = 0; x < n; x++) {
      const left = x >= bpp ? row[x - bpp] : 0;
      const up = prev ? prev[x] : 0;
      row[x] = (row[x] + ((left + up) >> 1)) & 0xff;
    }
  } else if (f === 4) {
    for (let x = 0; x < n; x++) {
      const left = x >= bpp ? row[x - bpp] : 0;
      const up = prev ? prev[x] : 0;
      const upLeft = x >= bpp && prev ? prev[x - bpp] : 0;
      row[x] = (row[x] + paeth(left, up, upLeft)) & 0xff;
    }
  } else {
    throw new Error('unknown filter ' + f);
  }
}

// Decode a bit-depth-8, non-interlaced PNG into { width, height, rgba }.
function decodePng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  for (let i = 0; i < 8; i++) if (bytes[i] !== PNG_SIG[i]) throw new Error('bad PNG signature');
  let pos = 8;
  let width = 0;
  let height = 0;
  let colorType = 0;
  let bitDepth = 0;
  const idat: Uint8Array[] = [];
  let idatLen = 0;
  while (pos + 8 <= bytes.length) {
    const len =
      bytes[pos] * 0x1000000 + bytes[pos + 1] * 0x10000 + bytes[pos + 2] * 0x100 + bytes[pos + 3];
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = data[0] * 0x1000000 + data[1] * 0x10000 + data[2] * 0x100 + data[3];
      height = data[4] * 0x1000000 + data[5] * 0x10000 + data[6] * 0x100 + data[7];
      bitDepth = data[8];
      colorType = data[9];
      if (bitDepth !== 8) throw new Error('unsupported bit depth ' + bitDepth);
      if (data[12] !== 0) throw new Error('interlaced PNG not supported');
    } else if (type === 'IDAT') {
      idat.push(data);
      idatLen += len;
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  const packed = new Uint8Array(idatLen);
  let at = 0;
  for (const d of idat) {
    packed.set(d, at);
    at += d.length;
  }
  const raw = inflateSync(packed);
  const channels = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : 1;
  const stride = width * channels;
  // First pass: unfilter into a channel-sample image.
  const samples = new Uint8Array(width * height * channels);
  let src = 0;
  for (let y = 0; y < height; y++) {
    const f = raw[src++];
    const row = samples.subarray(y * stride, (y + 1) * stride);
    row.set(raw.subarray(src, src + stride));
    src += stride;
    unfilterRow(f, row, y === 0 ? null : samples.subarray((y - 1) * stride, y * stride), channels);
  }
  // Expand to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (colorType === 6) {
    rgba.set(samples);
  } else {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += channels, d += 4) {
      if (colorType === 2) {
        rgba[d] = samples[s];
        rgba[d + 1] = samples[s + 1];
        rgba[d + 2] = samples[s + 2];
        rgba[d + 3] = 255;
      } else if (colorType === 4) {
        rgba[d] = samples[s];
        rgba[d + 1] = samples[s];
        rgba[d + 2] = samples[s];
        rgba[d + 3] = samples[s + 1];
      } else {
        rgba[d] = samples[s];
        rgba[d + 1] = samples[s];
        rgba[d + 2] = samples[s];
        rgba[d + 3] = 255;
      }
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- Filters
// Write filter `f` of row `cur` (channel samples) into `out`, using `prev` row.
function filterRow(f: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (f === 0) {
    out.set(cur);
  } else if (f === 1) {
    for (let x = 0; x < n; x++) out[x] = (cur[x] - (x >= bpp ? cur[x - bpp] : 0)) & 0xff;
  } else if (f === 2) {
    if (!prev) out.set(cur);
    else for (let x = 0; x < n; x++) out[x] = (cur[x] - prev[x]) & 0xff;
  } else if (f === 3) {
    for (let x = 0; x < n; x++) {
      const left = x >= bpp ? cur[x - bpp] : 0;
      const up = prev ? prev[x] : 0;
      out[x] = (cur[x] - ((left + up) >> 1)) & 0xff;
    }
  } else {
    for (let x = 0; x < n; x++) {
      const left = x >= bpp ? cur[x - bpp] : 0;
      const up = prev ? prev[x] : 0;
      const upLeft = x >= bpp && prev ? prev[x - bpp] : 0;
      out[x] = (cur[x] - paeth(left, up, upLeft)) & 0xff;
    }
  }
}

// Sum of absolute values of the bytes read as signed int8 — the classic
// minimum-sum filter heuristic (PNG spec section 12.8).
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------------------------------------------------------------- Analysis
interface Colour {
  r: number;
  g: number;
  b: number;
  a: number;
  count: number;
}

function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size >= 256) many = true;
        else counts.set(key, 1);
      } else {
        counts.set(key, k + 1);
      }
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours: Colour[] = [];
  for (const [key, count] of counts) {
    colours.push({
      r: (key >>> 24) & 0xff,
      g: (key >>> 16) & 0xff,
      b: (key >>> 8) & 0xff,
      a: key & 0xff,
      count,
    });
  }
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every non-opaque pixel is that exact value at
// alpha 0, and no opaque pixel uses the same value. Null when there is none.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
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

// ---------------------------------------------------------------- Forms
interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) {
      out[s] = rgba[d];
    } else if (ct === 4) {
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

// Build a palette form. Transparent entries come first (by alpha), then by
// `order` ('count' = most used first, 'luminance' = darkest first). Returns
// the PLTE bytes, the tRNS bytes (null when every entry is opaque) and the
// per-pixel palette indices.
function paletteForm(rgba: Uint8Array, colours: Colour[], order: 'count' | 'luminance'): Form {
  const lum = (c: Colour) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y);
    return y.count - x.count;
  });
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(((c.r << 24) | (c.g << 16) | (c.b << 8) | c.a) >>> 0, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns =
    transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(key)!;
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    forms.push(paletteForm(rgba, colours, 'count'));
    forms.push(paletteForm(rgba, colours, 'luminance'));
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// ---------------------------------------------------------------- Filtering
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Filter every row of `samples` by `choice`: a fixed filter 0..4, 'minsum'
// (per row, the filter with the smallest signed sum), or 'brute' (per row,
// the filter whose zlib level-4 stream after the previous 32 KiB is smallest).
function filteredData(
  samples: Uint8Array,
  width: number,
  height: number,
  bpp: number,
  choice: number | 'minsum' | 'brute',
): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trials.push(row);
  }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    let best = Infinity;
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') {
        cost = signedSum(trials[t].subarray(1));
      } else {
        cost = deflateSync(trials[t], {
          level: BRUTE_LEVEL,
          memLevel: 9,
          dictionary: before.length === 0 ? undefined : before,
        }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trials[type], at);
  }
  return raw;
}

// The filter choices each form is screened with.
function filterChoices(form: Form): Array<number | 'minsum' | 'brute'> {
  if (form.colourType === 3) return [0, 'minsum', 'brute'];
  return [0, 1, 2, 3, 4, 'minsum', 'brute'];
}

// ---------------------------------------------------------------- PNG encode
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  out[0] = (data.length >>> 24) & 0xff;
  out[1] = (data.length >>> 16) & 0xff;
  out[2] = (data.length >>> 8) & 0xff;
  out[3] = data.length & 0xff;
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  const crc = crc32(out.subarray(4, 8 + data.length));
  out[8 + data.length] = (crc >>> 24) & 0xff;
  out[9 + data.length] = (crc >>> 16) & 0xff;
  out[10 + data.length] = (crc >>> 8) & 0xff;
  out[11 + data.length] = crc & 0xff;
  return out;
}

function pngOf(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const ihdr = new Uint8Array(13);
  ihdr[0] = (width >>> 24) & 0xff;
  ihdr[1] = (width >>> 16) & 0xff;
  ihdr[2] = (width >>> 8) & 0xff;
  ihdr[3] = width & 0xff;
  ihdr[4] = (height >>> 24) & 0xff;
  ihdr[5] = (height >>> 16) & 0xff;
  ihdr[6] = (height >>> 8) & 0xff;
  ihdr[7] = height & 0xff;
  ihdr[8] = 8; // bit depth
  ihdr[9] = form.colourType;
  ihdr[10] = 0; // compression
  ihdr[11] = 0; // filter
  ihdr[12] = 0; // interlace
  const parts: Uint8Array[] = [new Uint8Array(PNG_SIG), chunk('IHDR', ihdr)];
  if (form.plte !== null) parts.push(chunk('PLTE', form.plte));
  if (form.trns !== null) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

// ---------------------------------------------------------------- Squeeze one image
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  let best: { form: Form; data: Uint8Array; bytes: number } | null = null;
  for (const form of formsOf(rgba)) {
    const overhead =
      (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
    for (const choice of filterChoices(form)) {
      const data = filteredData(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + overhead;
      if (best === null || bytes < best.bytes) {
        best = { form, data, bytes };
      }
    }
  }
  if (best === null) throw new Error('no form');
  // Final encode of the winner at level 9; try both the default and the
  // filtered strategy and keep the smaller stream.
  let idat: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(best.data, { level: 9, memLevel: 9, strategy });
    if (idat === null || z.length < idat.length) idat = z;
  }
  return pngOf(width, height, best.form, idat!);
}

// ---------------------------------------------------------------- Main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const out = squeeze(image.rgba, image.width, image.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}
