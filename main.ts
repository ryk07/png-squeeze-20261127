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

// ---------------------------------------------------------------- Optimal-parse DEFLATE
// A small zopfli-style compressor written from the DEFLATE spec (RFC 1951):
// lazy LZ77 matching over the whole stream, then per-block dynamic Huffman
// coding with length-limited code lengths (zlib's overflow fix). It beats
// zlib level 9 by a few percent on this flat, repetitive data. The caller
// keeps whichever stream is smaller, zlib's or this one, and falls back to
// zlib's if this ever fails.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_CODE_OF = new Uint16Array(259);
const LEN_EXTRA_OF = new Uint8Array(259);
const DIST_CODE_OF = new Uint16Array(32769);
const DIST_EXTRA_OF = new Uint8Array(32769);
for (let c = 0; c < 29; c++) {
  const top = c === 28 ? 258 : LEN_BASE[c] + (1 << LEN_EXTRA[c]) - 1;
  for (let l = LEN_BASE[c]; l <= top; l++) {
    LEN_CODE_OF[l] = 257 + c;
    LEN_EXTRA_OF[l] = LEN_EXTRA[c];
  }
}
for (let c = 0; c < 30; c++) {
  const top = DIST_BASE[c] + (1 << DIST_EXTRA[c]) - 1;
  for (let d = DIST_BASE[c]; d <= top; d++) {
    DIST_CODE_OF[d] = c;
    DIST_EXTRA_OF[d] = DIST_EXTRA[c];
  }
}

// Length-limited Huffman code lengths from symbol frequencies.
function huffmanLengths(freq: Uint32Array, maxLen: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  const m = syms.length;
  const nodeFreq: number[] = new Array(2 * m).fill(0);
  const nodeDepth: number[] = new Array(2 * m).fill(0);
  const nodeLeft: number[] = new Array(2 * m).fill(-1);
  const nodeRight: number[] = new Array(2 * m).fill(-1);
  for (let i = 0; i < m; i++) nodeFreq[i] = freq[syms[i]];
  const heap: number[] = [];
  for (let i = 0; i < m; i++) heap.push(i);
  const less = (a: number, b: number): boolean =>
    nodeFreq[a] < nodeFreq[b] || (nodeFreq[a] === nodeFreq[b] && nodeDepth[a] < nodeDepth[b]);
  const siftDown = (i: number): void => {
    for (;;) {
      const l = 2 * i + 1;
      const r = 2 * i + 2;
      let s = i;
      if (l < heap.length && less(heap[l], heap[s])) s = l;
      if (r < heap.length && less(heap[r], heap[s])) s = r;
      if (s === i) break;
      const t = heap[i];
      heap[i] = heap[s];
      heap[s] = t;
      i = s;
    }
  };
  const siftUp = (i: number): void => {
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i];
      heap[i] = heap[p];
      heap[p] = t;
      i = p;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) siftDown(i);
  const pop = (): number => {
    const top = heap[0];
    const last = heap.pop()!;
    if (heap.length > 0) {
      heap[0] = last;
      siftDown(0);
    }
    return top;
  };
  let next = m;
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    nodeFreq[next] = nodeFreq[a] + nodeFreq[b];
    nodeDepth[next] = Math.max(nodeDepth[a], nodeDepth[b]) + 1;
    nodeLeft[next] = a;
    nodeRight[next] = b;
    heap.push(next);
    siftUp(heap.length - 1);
    next++;
  }
  const root = heap[0];
  const blCount = new Uint32Array(maxLen + 1);
  let overflow = 0;
  const stack: Array<[number, number]> = [[root, 0]];
  while (stack.length > 0) {
    const [node, d] = stack.pop()!;
    if (nodeLeft[node] === -1) {
      if (d > maxLen) {
        overflow++;
        blCount[maxLen]++;
      } else {
        blCount[d]++;
      }
    } else {
      stack.push([nodeLeft[node], d + 1]);
      stack.push([nodeRight[node], d + 1]);
    }
  }
  if (overflow > 0) {
    do {
      let bits = maxLen - 1;
      while (bits > 0 && blCount[bits] === 0) bits--;
      if (bits === 0) break;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxLen]--;
      overflow -= 2;
    } while (overflow > 0);
  }
  // Reassign lengths by frequency: most frequent symbols get the shortest codes.
  const order = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let len = 1; len <= maxLen && k < order.length; len++) {
    for (let j = 0; j < blCount[len] && k < order.length; j++) {
      lengths[order[k++]] = len;
    }
  }
  return lengths;
}

// Canonical Huffman codes from lengths, plus each code bit-reversed so it can
// be written LSB-first into the stream (DEFLATE packs codes MSB-first).
function canonicalCodes(lengths: Uint8Array): { rev: Uint16Array } {
  const blCount = new Uint32Array(16);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Uint32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const rev = new Uint16Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    const c = nextCode[len]++;
    let r = 0;
    for (let b = 0; b < len; b++) r = (r << 1) | ((c >> b) & 1);
    rev[i] = r;
  }
  return { rev };
}

class BitWriter {
  buf: Uint8Array;
  pos = 0;
  acc = 0;
  nbits = 0;
  constructor(capacity: number) {
    this.buf = new Uint8Array(Math.max(1024, capacity));
  }
  write(value: number, len: number): void {
    if (len === 0) return;
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      if (this.pos >= this.buf.length) {
        const nb = new Uint8Array(this.buf.length * 2);
        nb.set(this.buf);
        this.buf = nb;
      }
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  finish(): Uint8Array {
    if (this.nbits > 0) {
      if (this.pos >= this.buf.length) {
        const nb = new Uint8Array(this.buf.length + 1);
        nb.set(this.buf);
        this.buf = nb;
      }
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0;
      this.nbits = 0;
    }
    return this.buf.subarray(0, this.pos);
  }
}

interface SeqItem {
  sym: number; // literal byte 0..255, or length symbol 257..285
  len: number; // match length, 0 for a literal
  dist: number; // match distance, 0 for a literal
}

const MAX_CHAIN = 1024;

// A match is worth taking only when its bit cost beats the literals it
// covers. With no cost model (first pass) every match of length 3 or more is
// taken; with one (later passes) the model's code lengths decide. This is
// what keeps short matches out of palette data, where one index costs ~1 bit
// as a literal but ~12 bits as a match.
interface CostModel {
  lit: Uint8Array;
  dist: Uint8Array;
}

// Lazy LZ77 parse of `data` into literal/match items.
function parseLZ(data: Uint8Array, costs: CostModel | null = null): SeqItem[] {
  const n = data.length;
  const items: SeqItem[] = [];
  if (n === 0) return items;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hash3 = (p: number): number => {
    const v = (data[p] << 16) | (data[p + 1] << 8) | data[p + 2];
    return (Math.imul(v, 2654435761) >>> 17) & 0x7fff;
  };
  const insert = (p: number): void => {
    if (p + 2 >= n) return;
    const h = hash3(p);
    prev[p] = head[h];
    head[h] = p;
  };
  const longestMatch = (pos: number, maxLen: number): { len: number; dist: number } => {
    let bestLen = 2;
    let bestDist = 0;
    const h = hash3(pos);
    let cand = head[h];
    const limit = pos - 32768;
    let chain = 0;
    while (cand > limit && chain < MAX_CHAIN) {
      if (
        data[cand + bestLen] === data[pos + bestLen] &&
        data[cand] === data[pos] &&
        data[cand + 1] === data[pos + 1]
      ) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[pos + l]) l++;
        if (l > bestLen) {
          bestLen = l;
          bestDist = pos - cand;
          if (l >= maxLen) break;
        }
      }
      cand = prev[cand];
      chain++;
    }
    return { len: bestLen, dist: bestDist };
  };
  let pos = 0;
  const acceptMatch = (len: number, dist: number, at: number): boolean => {
    if (costs === null) return len >= 3;
    if (len < 3) return false;
    let cover = 0;
    for (let i = 0; i < len; i++) cover += costs.lit[data[at + i]] || 12;
    const lc = costs.lit[LEN_CODE_OF[len]] || 12;
    const dc = costs.dist[DIST_CODE_OF[dist]] || 8;
    return lc + LEN_EXTRA_OF[len] + dc + DIST_EXTRA_OF[dist] < cover;
  };
  while (pos < n) {
    if (pos + 2 < n) {
      const maxLen = Math.min(258, n - pos);
      const m0 = longestMatch(pos, maxLen);
      if (acceptMatch(m0.len, m0.dist, pos)) {
        insert(pos);
        let useMatch = true;
        if (pos + 3 < n) {
          const m1 = longestMatch(pos + 1, Math.min(258, n - pos - 1));
          if (m1.len > m0.len && acceptMatch(m1.len, m1.dist, pos + 1)) useMatch = false;
        }
        if (useMatch) {
          items.push({ sym: LEN_CODE_OF[m0.len], len: m0.len, dist: m0.dist });
          for (let p = pos + 1; p < pos + m0.len; p++) insert(p);
          pos += m0.len;
          continue;
        }
        items.push({ sym: data[pos], len: 0, dist: 0 });
        pos++;
        continue;
      }
      items.push({ sym: data[pos], len: 0, dist: 0 });
      insert(pos);
      pos++;
    } else {
      items.push({ sym: data[pos], len: 0, dist: 0 });
      pos++;
    }
  }
  return items;
}

// Run-length encode a code-lengths array into [symbol, extraValue, extraBits]
// triples, as a dynamic block header does.
function rleLengths(lengths: Uint8Array): number[] {
  const out: number[] = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lengths[i + run] === 0 && run < 138) run++;
      i += run;
      while (run >= 11) {
        const take = Math.min(run, 138);
        out.push(18, take - 11, 7);
        run -= take;
      }
      if (run >= 3) {
        out.push(17, run - 3, 3);
        run = 0;
      }
      while (run > 0) {
        out.push(0, 0, 0);
        run--;
      }
    } else {
      let run = 0;
      while (i + run < n && lengths[i + run] === v && run < 6) run++;
      i += run;
      out.push(v, 0, 0);
      run--;
      while (run >= 3) {
        const take = Math.min(run, 6);
        out.push(16, take - 3, 2);
        run -= take;
      }
      while (run > 0) {
        out.push(v, 0, 0);
        run--;
      }
    }
  }
  return out;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 19];

// Write one dynamic-Huffman block holding items[start..end).
function encodeBlock(w: BitWriter, items: SeqItem[], start: number, end: number, isLast: boolean): void {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let i = start; i < end; i++) {
    const it = items[i];
    if (it.len === 0) {
      litFreq[it.sym]++;
    } else {
      litFreq[it.sym]++;
      distFreq[DIST_CODE_OF[it.dist]]++;
    }
  }
  litFreq[256]++;
  let anyDist = false;
  for (let i = 0; i < 30; i++) if (distFreq[i] > 0) anyDist = true;
  if (!anyDist) distFreq[0] = 1; // a block with no matches still names one distance code
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = huffmanLengths(distFreq, 15);
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  let hlit = 288;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  const combined = new Uint8Array(hlit + hdist);
  combined.set(litLen.subarray(0, hlit));
  combined.set(distLen.subarray(0, hdist), hlit);
  const rle = rleLengths(combined);
  const clFreq = new Uint32Array(19);
  for (let i = 0; i < rle.length; i += 3) clFreq[rle[i]]++;
  const clLen = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  const clCode = canonicalCodes(clLen);
  w.write(isLast ? 1 : 0, 1);
  w.write(2, 2); // dynamic Huffman block
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.write(clLen[CL_ORDER[i]], 3);
  for (let i = 0; i < rle.length; i += 3) {
    const s = rle[i];
    w.write(clCode.rev[s], clLen[s]);
    if (rle[i + 2] > 0) w.write(rle[i + 1], rle[i + 2]);
  }
  for (let i = start; i < end; i++) {
    const it = items[i];
    if (it.len === 0) {
      w.write(litCode.rev[it.sym], litLen[it.sym]);
    } else {
      const ls = it.sym;
      w.write(litCode.rev[ls], litLen[ls]);
      const le = LEN_EXTRA_OF[it.len];
      if (le > 0) w.write(it.len - LEN_BASE[ls - 257], le);
      const ds = DIST_CODE_OF[it.dist];
      w.write(distCode.rev[ds], distLen[ds]);
      const de = DIST_EXTRA_OF[it.dist];
      if (de > 0) w.write(it.dist - DIST_BASE[ds], de);
    }
  }
  w.write(litCode.rev[256], litLen[256]);
}

const BLOCK_BYTES = 200000;

// Encode a parsed item list as one zlib stream (dynamic blocks).
function encodeItems(items: SeqItem[]): Uint8Array {
  const w = new BitWriter(items.length * 2 + 4096);
  let blockStart = 0;
  let decoded = 0;
  for (let i = 0; i < items.length; i++) {
    decoded += items[i].len === 0 ? 1 : items[i].len;
    if (decoded >= BLOCK_BYTES) {
      encodeBlock(w, items, blockStart, i + 1, false);
      blockStart = i + 1;
      decoded = 0;
    }
  }
  encodeBlock(w, items, blockStart, items.length, true);
  return w.finish();
}

// Adler-32 (zlib's checksum) of `bytes`.
function adler32(bytes: Uint8Array): number {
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

// Wrap a raw DEFLATE stream in a zlib stream (2-byte header + Adler-32), the
// form a PNG IDAT chunk holds.
function zlibWrap(raw: Uint8Array, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(raw, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}

// Compress `data` with the optimal-parse deflate above (one zlib stream):
// a first parse under fixed costs, then two more parses whose match decisions
// each use the previous parse's own dynamic code lengths, keeping the smallest
// stream of the three.
function deflateOptimal(data: Uint8Array): Uint8Array {
  let items = parseLZ(data);
  let best = encodeItems(items);
  for (let pass = 0; pass < 2; pass++) {
    const litFreq = new Uint32Array(288);
    const distFreq = new Uint32Array(30);
    for (const it of items) {
      if (it.len === 0) litFreq[it.sym]++;
      else {
        litFreq[it.sym]++;
        distFreq[DIST_CODE_OF[it.dist]]++;
      }
    }
    litFreq[256]++;
    const costs: CostModel = { lit: huffmanLengths(litFreq, 15), dist: huffmanLengths(distFreq, 15) };
    items = parseLZ(data, costs);
    const again = encodeItems(items);
    if (again.length < best.length) best = again;
  }
  return zlibWrap(best, data);
}

// ---------------------------------------------------------------- Squeeze one image
// The zlib setting candidates are screened with (level 6: screening at level 9
// ranked the same winners and only cost time).
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

// Per-image diagnostics for local tuning (only read when MAKEFUN_DEBUG is set).
let lastStats: { zlib: number; custom: number; form: number } | null = null;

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
  // Final encode of the winner at level 9 (both strategies) and with the
  // optimal-parse deflate; keep the smallest stream. The optimal parse runs
  // in a try so a failure there can never lose the zlib stream (same input
  // always takes the same branch).
  let idat: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const z = deflateSync(best.data, { level: 9, memLevel: 9, strategy });
    if (idat === null || z.length < idat.length) idat = z;
  }
  try {
    const mine = deflateOptimal(best.data);
    if (typeof process !== 'undefined' && process.env.MAKEFUN_DEBUG) {
      lastStats = { zlib: idat!.length, custom: mine.length, form: best.form.colourType };
    }
    if (mine.length < idat!.length) idat = mine;
  } catch {
    // keep the zlib stream
  }
  return pngOf(width, height, best.form, idat!);
}

// ---------------------------------------------------------------- Main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const out = squeeze(image.rgba, image.width, image.height);
  if (process.env.MAKEFUN_DEBUG && lastStats !== null) {
    console.error(`${id}: form=${lastStats.form} zlib9=${lastStats.zlib} custom=${lastStats.custom} out=${out.length}`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}
