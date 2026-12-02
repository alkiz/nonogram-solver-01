import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const T = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
function S(l, c, o) {
  const L = l.length, k = c.length;
  const e = new Int32Array(L + 1), f = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) { e[i + 1] = e[i] + (l[i] === 2 ? 1 : 0); f[i + 1] = f[i] + (l[i] === 1 ? 1 : 0); }
  const nE = (a, b) => e[b] - e[a] === 0, nF = (a, b) => f[b] - f[a] === 0;
  const W = L + 1, w = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= L; i++) w[i] = nF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const n = c[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = w[j * W + i - 1] === 1 && l[i - 1] !== 1;
      const s = i - n;
      if (!ok && s >= 0 && nE(s, i)) ok = j === 1 ? w[s] === 1 : s >= 1 && l[s - 1] !== 1 && w[(j - 1) * W + s - 1] === 1;
      w[j * W + i] = ok ? 1 : 0;
    }
  }
  if (w[k * W + L] !== 1) return false;
  const W2 = L + 2, b = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= L; i++) b[k * W2 + i] = nF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const n = c[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = l[i] !== 1 && b[j * W2 + i + 1] === 1;
      const x = i + n;
      if (!ok && x <= L && nE(i, x)) ok = j === k - 1 ? b[k * W2 + x] === 1 : x < L && l[x] !== 1 && b[(j + 1) * W2 + x + 1] === 1;
      b[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const q = new Uint8Array(L);
  for (let x = 0; x < L; x++) {
    if (l[x] === 1) continue;
    for (let j = 0; j <= k; j++) if (w[j * W + x] === 1 && b[j * W2 + x + 1] === 1) { q[x] = 1; break; }
  }
  const m = new Int32Array(L + 1);
  for (let j = 0; j < k; j++) {
    const n = c[j];
    for (let s = 0; s + n <= L; s++) {
      if (!nE(s, s + n)) continue;
      if (!(j === 0 ? w[s] === 1 : s >= 1 && l[s - 1] !== 1 && w[j * W + s - 1] === 1)) continue;
      const x = s + n;
      if (!(j === k - 1 ? b[k * W2 + x] === 1 : x < L && l[x] !== 1 && b[(j + 1) * W2 + x + 1] === 1)) continue;
      m[s]++; m[x]--;
    }
  }
  let r = 0;
  for (let x = 0; x < L; x++) {
    r += m[x];
    const a = r > 0, y = q[x] === 1;
    if (!a && !y) return false;
    o[x] = a && y ? 0 : a ? 1 : 2;
  }
  return true;
}
function C(v) {
  const o = [];
  let r = 0;
  for (const c of v) {
    if (c === 1) r++;
    else if (r > 0) { o.push(r); r = 0; }
  }
  if (r > 0) o.push(r);
  return o;
}
function V(p, g) {
  const s = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < p.h; y++) if (!s(C(g.subarray(y * p.w, (y + 1) * p.w)), p.r[y])) return false;
  for (let x = 0; x < p.w; x++) {
    const q = new Int8Array(p.h);
    for (let y = 0; y < p.h; y++) q[y] = g[y * p.w + x];
    if (!s(C(q), p.c[x])) return false;
  }
  return true;
}
function L(p, g, w, d0, e0) {
  const W = p.w, H = p.h;
  const a = new Int8Array(W), b = new Int8Array(W), c = new Int8Array(H), d = new Int8Array(H);
  const r = d0 ?? new Uint8Array(H).fill(1), e = e0 ?? new Uint8Array(W).fill(1);
  for (let m = true; m;) {
    m = false;
    for (let y = 0; y < H; y++) {
      if (!r[y]) continue;
      r[y] = 0;
      let u = 0;
      for (let x = 0; x < W; x++) { a[x] = g[y * W + x]; if (a[x] === 0) u++; }
      if (!u) continue;
      if (++w.n > w.lim) return 0;
      if (!S(a, p.r[y], b)) return -1;
      for (let x = 0; x < W; x++) if (b[x] !== a[x]) { g[y * W + x] = b[x]; e[x] = 1; m = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!e[x]) continue;
      e[x] = 0;
      let u = 0;
      for (let y = 0; y < H; y++) { c[y] = g[y * W + x]; if (c[y] === 0) u++; }
      if (!u) continue;
      if (++w.n > w.lim) return 0;
      if (!S(c, p.c[x], d)) return -1;
      for (let y = 0; y < H; y++) if (d[y] !== c[y]) { g[y * W + x] = d[y]; r[y] = 1; m = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === 0) return 0;
  return V(p, g) ? 1 : -1;
}
function P(l, c, k, w) {
  const L = l.length, n = c.length, o = [];
  const v = new Int8Array(L).fill(2);
  const f = (j, q) => {
    if (--w.p < 0) return;
    if (o.length > k) return;
    if (j === n) {
      for (let i = q; i < L; i++) if (l[i] === 1) return;
      o.push(v.slice());
      return;
    }
    let m = 0;
    for (let t = j; t < n; t++) m += c[t] + (t > j ? 1 : 0);
    const h = c[j];
    for (let s = q + (j > 0 ? 1 : 0); s + m <= L; s++) {
      let ok = true;
      for (let i = q; i < s; i++) if (l[i] === 1) { ok = false; break; }
      if (ok) for (let i = s; i < s + h; i++) if (l[i] === 2) { ok = false; break; }
      if (!ok) continue;
      for (let i = s; i < s + h; i++) v[i] = 1;
      f(j + 1, s + h);
      for (let i = s; i < s + h; i++) v[i] = 2;
      if (o.length > k || w.p < 0) return;
    }
  };
  f(0, 0);
  return o.length > k ? null : o;
}
function R(p, g, w) {
  let s = L(p, g, w);
  if (s !== 0) return s;
  const W = p.w, H = p.h;
  for (let v = true; v;) {
    v = false;
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== 0) continue;
      if (w.n > w.lim) return 0;
      const y = (i / W) | 0, x = i % W, t = [], u = [];
      let z = null;
      for (const q of [1, 2]) {
        const h = g.slice();
        h[i] = q;
        const r = new Uint8Array(H), e = new Uint8Array(W);
        r[y] = 1; e[x] = 1;
        const j = L(p, h, w, r, e);
        t.push(j); u.push(h);
        if (j === 1) z = h;
      }
      const [a, b] = t;
      if (a === -1 && b === -1) return -1;
      if (z) { g.set(z); return 1; }
      if (a === -1 || b === -1) { g.set(a === -1 ? u[1] : u[0]); v = true; continue; }
      let d = false;
      for (let j = 0; j < g.length; j++) if (g[j] === 0 && u[0][j] !== 0 && u[0][j] === u[1][j]) { g[j] = u[0][j]; d = true; }
      if (d) {
        v = true;
        const j = L(p, g, w);
        if (j !== 0) return j;
      }
    }
  }
  return 0;
}
function D(p, g, w, d) {
  if (++w.d > w.nod) return null;
  if (w.n > w.lim) return null;
  const s = L(p, g, w);
  if (s === 1) return g;
  if (s === -1 || w.n > w.lim) return null;
  if (d <= 1) {
    const q = R(p, g, w);
    if (q === 1) return g;
    if (q === -1 || w.n > w.lim) return null;
  }
  const W = p.w, H = p.h;
  let b = null;
  const t = (r, j, l, c) => {
    let u = 0;
    for (let i = 0; i < l.length; i++) if (l[i] === 0) u++;
    if (!u) return;
    const q = P(l, c, 64, w);
    if (!q || q.length < 2) return;
    if (!b || q.length < b.q.length || (q.length === b.q.length && u > b.u)) b = { r, j, q, u };
  };
  const a = new Int8Array(W), e = new Int8Array(H);
  for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) a[x] = g[y * W + x]; t(true, y, a, p.r[y]); }
  for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) e[y] = g[y * W + x]; t(false, x, e, p.c[x]); }
  if (b) {
    for (const q of b.q) {
      const h = g.slice();
      if (b.r) for (let x = 0; x < W; x++) h[b.j * W + x] = q[x];
      else for (let y = 0; y < H; y++) h[y * W + b.j] = q[y];
      const r = D(p, h, w, d + 1);
      if (r) return r;
      if (w.n > w.lim || w.d > w.nod) return null;
    }
    return null;
  }
  let i = -1, n = Infinity;
  for (let y = 0; y < H; y++) {
    let m = 0, f = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] === 0) { m++; if (f < 0) f = y * W + x; }
    if (m > 0 && m < n) { n = m; i = f; }
  }
  if (i < 0) return null;
  for (const v of [1, 2]) {
    const h = g.slice();
    h[i] = v;
    const r = D(p, h, w, d + 1);
    if (r) return r;
    if (w.n > w.lim || w.d > w.nod) return null;
  }
  return null;
}
function M(l, c, a, o) {
  const L = l.length, k = c.length;
  const b = new Float64Array(L);
  for (let i = 0; i < L; i++) {
    if (l[i] === 1) { a[i] = 1; b[i] = 0; }
    else if (l[i] === 2) { a[i] = 0; b[i] = 1; }
    else b[i] = 1 - a[i];
  }
  const A = new Float64Array(L + 1), Z = new Int32Array(L + 1);
  A[0] = 1;
  for (let i = 0; i < L; i++) { A[i + 1] = a[i] === 0 ? 1 : A[i] * a[i]; Z[i + 1] = Z[i] + (a[i] === 0 ? 1 : 0); }
  const q = (s, e) => (Z[e] - Z[s] > 0 ? 0 : A[e] / A[s]);
  const W = L + 1, w = new Float64Array((k + 1) * W);
  w[0] = 1;
  for (let i = 1; i <= L; i++) w[i] = w[i - 1] * b[i - 1];
  for (let j = 1; j <= k; j++) {
    const n = c[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = w[j * W + i - 1] * b[i - 1];
      const s = i - n;
      if (s >= 0) {
        const h = q(s, i);
        if (h > 0) v += j === 1 ? w[s] * h : s >= 1 ? w[(j - 1) * W + s - 1] * b[s - 1] * h : 0;
      }
      w[j * W + i] = v;
    }
  }
  const t = w[k * W + L];
  if (!(t > 0)) return false;
  const W2 = L + 2, d = new Float64Array((k + 1) * W2);
  d[k * W2 + L] = 1;
  for (let i = L - 1; i >= 0; i--) d[k * W2 + i] = d[k * W2 + i + 1] * b[i];
  for (let j = k - 1; j >= 0; j--) {
    const n = c[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = d[j * W2 + i + 1] * b[i];
      const e = i + n;
      if (e <= L) {
        const h = q(i, e);
        if (h > 0) v += j === k - 1 ? h * d[k * W2 + e] : e < L ? h * b[e] * d[(j + 1) * W2 + e + 1] : 0;
      }
      d[j * W2 + i] = v;
    }
  }
  for (let x = 0; x < L; x++) {
    if (l[x] === 1) { o[x] = 1; continue; }
    if (l[x] === 2) { o[x] = 0; continue; }
    let f = 0;
    for (let j = 0; j < k; j++) {
      const n = c[j];
      for (let s = 0; s + n <= L; s++) {
        if (s > x || s + n <= x) continue;
        const h = q(s, s + n);
        if (h === 0) continue;
        const y = j === 0 ? w[s] : s >= 1 ? w[j * W + s - 1] * b[s - 1] : 0;
        if (!y) continue;
        const e = s + n;
        const z = j === k - 1 ? d[k * W2 + e] : e < L ? b[e] * d[(j + 1) * W2 + e + 1] : 0;
        if (!z) continue;
        f += y * h * z;
      }
    }
    o[x] = f / t;
  }
  return true;
}
function B(p, g, n, s, w) {
  const W = p.w, H = p.h;
  const r = s.r ?? (s.r = new Float64Array(W * H).fill(0.5));
  const e = s.e ?? (s.e = new Float64Array(W * H).fill(0.5));
  const y = new Float64Array(W * H).fill(0.5);
  const a = new Float64Array(70), o = new Float64Array(70), l = new Int8Array(70);
  const h = (v) => (v < 0.001 ? 0.001 : v > 0.999 ? 0.999 : v);
  const v = (m, q) => {
    if (q <= 0.001 || q >= 0.999) return m;
    const t = m * (1 - q), u = (1 - m) * q;
    return t + u > 0 ? h(t / (t + u)) : 0.5;
  };
  for (let it = 0; it < n; it++) {
    if (w.n > w.lim) break;
    let d = 0;
    for (let j = 0; j < H; j++) {
      let u = 0;
      for (let x = 0; x < W; x++) { l[x] = g[j * W + x]; if (l[x] === 0) u++; }
      if (!u) continue;
      for (let x = 0; x < W; x++) a[x] = e[j * W + x];
      w.n += 3;
      if (!M(l.subarray(0, W), p.r[j], a.subarray(0, W), o.subarray(0, W))) continue;
      for (let x = 0; x < W; x++) {
        const f = 0.5 * r[j * W + x] + 0.5 * v(o[x], e[j * W + x]);
        const z = Math.abs(f - r[j * W + x]);
        if (z > d) d = z;
        r[j * W + x] = f;
      }
    }
    for (let x = 0; x < W; x++) {
      let u = 0;
      for (let j = 0; j < H; j++) { l[j] = g[j * W + x]; if (l[j] === 0) u++; }
      if (!u) continue;
      for (let j = 0; j < H; j++) a[j] = r[j * W + x];
      w.n += 3;
      if (!M(l.subarray(0, H), p.c[x], a.subarray(0, H), o.subarray(0, H))) continue;
      for (let j = 0; j < H; j++) {
        const f = 0.5 * e[j * W + x] + 0.5 * v(o[j], r[j * W + x]);
        const z = Math.abs(f - e[j * W + x]);
        if (z > d) d = z;
        e[j * W + x] = f;
      }
    }
    for (let i = 0; i < W * H; i++) {
      const m = r[i], q = e[i], A = m * q, z = (1 - m) * (1 - q);
      const f = A + z > 0 ? A / (A + z) : 0.5;
      const t = Math.abs(f - y[i]);
      if (t > d) d = t;
      y[i] = f;
    }
    if (d < 0.003) break;
  }
  return y;
}
function A(p, t, w, u = true) {
  const g = new Int8Array(p.w * p.h);
  const s = L(p, g, w);
  if (s === 1) return { g, ok: true };
  if (s === -1) return { g, ok: false };
  const z = {};
  let n = 0;
  const tb = (f, y) => {
    for (const i of f) g[i] = y[i] > 0.5 ? 1 : 2;
    const s2 = L(p, g, w);
    if (s2 === 1) return 1;
    if (s2 === -1) return -1;
    return w.n > w.lim ? 2 : 0;
  };
  dec: for (; u && n < 12;) {
    n++;
    if (w.n > w.lim) break;
    const y = B(p, g, 12, z, w);
    if (w.n > w.lim) break;
    let b = -1, d = -1, tt = t;
    const f = [];
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== 0) continue;
      const m = Math.abs(y[i] - 0.5);
      if (m > d) { d = m; b = i; }
      if (y[i] > tt || y[i] < 1 - tt) f.push(i);
    }
    if (!f.length) break;
    const q = g.slice();
    let r = tb(f, y);
    for (let k = 0; k < 5 && r === -1; k++) {
      g.set(q);
      tt = 1 - (1 - tt) * 0.1;
      if (tt > 0.9999999) break;
      const f2 = [];
      for (let i = 0; i < g.length; i++) if (g[i] === 0 && (y[i] > tt || y[i] < 1 - tt)) f2.push(i);
      if (!f2.length) break;
      r = tb(f2, y);
    }
    if (r === 1) return { g, ok: true };
    if (r === 2) { g.set(q); break; }
    if (r === 0) continue;
    g.set(q);
    g[b] = y[b] > 0.5 ? 1 : 2;
    let s2 = L(p, g, w);
    if (s2 === 1) return { g, ok: true };
    if (s2 === 0 && w.n > w.lim) { g.set(q); break; }
    if (s2 === -1) {
      g.set(q);
      g[b] = y[b] > 0.5 ? 2 : 1;
      s2 = L(p, g, w);
      if (s2 === 1) return { g, ok: true };
      if (s2 === 0 && w.n > w.lim) { g.set(q); break; }
      if (s2 === -1) return { g, ok: false, ex: true };
    }
    z.r = null; z.e = null;
  }
  const r = D(p, g, w, 0);
  if (r) return { g: r, ok: true };
  return { g, ok: false, ex: w.n < w.lim && w.d < w.nod };
}
function O(p, w, gl) {
  const z = p.w * p.h;
  const cap = z <= 700 ? 30000 : z <= 2500 ? 80000 : 100000;
  const set = (c) => { w.lim = Math.min(w.n + c, gl); w.d = 0; w.p = 1000000; };
  set(cap);
  const a = A(p, 0.999, w);
  if (a.ok) return a.g;
  if (w.n >= gl) return a.g;
  if (a.ex) {
    set(cap);
    const b = A(p, 0.99999, w);
    return b.ok ? b.g : a.g;
  }
  set(Math.min(cap, 30000));
  const b = A(p, 0.999, w, false);
  return b.ok ? b.g : a.g;
}
function P2(t) {
  const l = t.trim().split('\n');
  const [w, h] = l[0].split(' ').map(Number);
  const c = (x) => (x.trim() === '0' ? [] : x.trim().split(' ').map(Number));
  return { w, h, r: l.slice(1, 1 + h).map(c), c: l.slice(1 + h, 1 + h + w).map(c) };
}
const W = { n: 0, d: 0, lim: 0, nod: 1000, p: 0 };
const GL = 420000;
for (const id of readdirSync(I).sort()) {
  const p = P2(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = O(p, W, GL);
  const r = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += g[y * p.w + x] === 1 ? '#' : '.';
    r.push(s);
  }
  mkdirSync(join(T, id), { recursive: true });
  writeFileSync(join(T, id, 'solution.txt'), r.join('\n') + '\n');
}
