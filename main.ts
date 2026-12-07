import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const FACES = 'URFDLB';
const MCP = [
  [3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],
  [0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const MCO = [
  [0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],
  [0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const MEP = [
  [3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],
  [0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const MEO = [
  [0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];
const CF = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EC = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
function parseCube(s) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    const a = s[CF[i][o]], b = s[CF[i][(o + 1) % 3]], c = s[CF[i][(o + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CC[k][0] === a && CC[k][1] === b && CC[k][2] === c) j = k;
    cp[i] = j; co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) {
      if (EC[k][0] === a && EC[k][1] === b) { j = k; o = 0; }
      if (EC[k][0] === b && EC[k][1] === a) { j = k; o = 1; }
    }
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}
function invertCube(c) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
const DIRV = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]]; // U R F D L B
const CPOS = [[1,1,1],[-1,1,1],[-1,1,-1],[1,1,-1],[1,-1,1],[-1,-1,1],[-1,-1,-1],[1,-1,-1]];
const CNORM = [[0,1,2],[0,2,4],[0,4,5],[0,5,1],[3,2,1],[3,4,2],[3,5,4],[3,1,5]];
const EPOS = [[1,1,0],[0,1,1],[-1,1,0],[0,1,-1],[1,-1,0],[0,-1,1],[-1,-1,0],[0,-1,-1],[1,0,1],[-1,0,1],[-1,0,-1],[1,0,-1]];
const ENORM = [[0,1],[0,2],[0,4],[0,5],[3,1],[3,2],[3,4],[3,5],[2,1],[2,4],[5,4],[5,1]];
const FPOS = new Int8Array(54 * 3), FNORM = new Int8Array(54 * 3);
{
  const key2idx = new Map();
  const put = (idx, p, nf) => {
    FPOS[idx * 3] = p[0]; FPOS[idx * 3 + 1] = p[1]; FPOS[idx * 3 + 2] = p[2];
    FNORM[idx * 3] = DIRV[nf][0]; FNORM[idx * 3 + 1] = DIRV[nf][1]; FNORM[idx * 3 + 2] = DIRV[nf][2];
    key2idx.set(p.join(',') + '|' + DIRV[nf].join(','), idx);
  };
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) put(CF[i][n], CPOS[i], CNORM[i][n]);
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) put(EF[i][n], EPOS[i], ENORM[i][n]);
  for (let f = 0; f < 6; f++) put(9 * f + 4, DIRV[f], f);
  var faceletIndex = (p, n) => key2idx.get(p.join(',') + '|' + n.join(','));
}
function makeRotation(fn) {
  const P = new Int8Array(54), L = new Int8Array(6), Linv = new Int8Array(6);
  for (let i = 0; i < 54; i++) {
    const p = fn([FPOS[i * 3], FPOS[i * 3 + 1], FPOS[i * 3 + 2]]);
    const n = fn([FNORM[i * 3], FNORM[i * 3 + 1], FNORM[i * 3 + 2]]);
    P[i] = faceletIndex(p, n);
  }
  for (let f = 0; f < 6; f++) {
    const d = fn(DIRV[f]);
    for (let g = 0; g < 6; g++) if (DIRV[g][0] === d[0] && DIRV[g][1] === d[1] && DIRV[g][2] === d[2]) L[f] = g;
    Linv[L[f]] = f;
  }
  return { P, L, Linv };
}
const ROT = [
  { P: Int8Array.from({ length: 54 }, (_, i) => i), L: [0,1,2,3,4,5], Linv: [0,1,2,3,4,5] },
  makeRotation(([x, y, z]) => [-y, x, z]),   // RL axis -> UD
  makeRotation(([x, y, z]) => [x, -z, y]),   // FB axis -> UD
];
function rotateFacelets(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.P[i]] = FACES[rot.L[FACES.indexOf(s[i])]];
  return out.join('');
}
const CNK = [];
for (let n = 0; n < 13; n++) { CNK.push(new Int32Array(13)); for (let k = 0; k < 13; k++) CNK[n][k] = (k > n) ? 0 : (k === 0 || k === n) ? 1 : CNK[n-1][k-1] + CNK[n-1][k]; }
const FACT = [1,1,2,6,24,120,720,5040,40320];
function combIdx(p) { return CNK[p[0]][1] + CNK[p[1]][2] + CNK[p[2]][3] + CNK[p[3]][4]; }
function combDec(idx, out) {
  let s = idx;
  for (let k = 4; k >= 1; k--) {
    let q = k - 1;
    while (CNK[q + 1][k] <= s) q++;
    out[k - 1] = q; s -= CNK[q][k];
  }
}
function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r += c * FACT[n - 1 - i]; }
  return r;
}
function permDec(rank, n, out) {
  const used = new Int8Array(12);
  for (let i = 0; i < n; i++) {
    let c = (rank / FACT[n - 1 - i]) | 0; rank -= c * FACT[n - 1 - i];
    let v = -1;
    while (c >= 0) { v++; if (!used[v]) c--; }
    out[i] = v; used[v] = 1;
  }
}
const twistGet = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipGet = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };
function sliceEdgesGet(ep, base) {
  const pos = []; const val = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= base && ep[i] < base + 4) { pos.push(i); val.push(ep[i] - base); }
  return combIdx(pos) * 24 + permRank(val, 4);
}
function sliceEdgesSet(ep, v, base) {
  const pos = [0,0,0,0]; combDec((v / 24) | 0, pos);
  const val = [0,0,0,0]; permDec(v % 24, 4, val);
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let i = 0; i < 4; i++) ep[pos[i]] = base + val[i];
}
function frtobrGet(ep) {
  const pos = []; const val = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { pos.push(i); val.push(ep[i] - 8); }
  const q = [11 - pos[3], 11 - pos[2], 11 - pos[1], 11 - pos[0]];
  return combIdx(q) * 24 + permRank(val, 4);
}
function frtobrSet(ep, v) {
  const q = [0,0,0,0]; combDec((v / 24) | 0, q);
  const pos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  const val = [0,0,0,0]; permDec(v % 24, 4, val);
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let i = 0; i < 4; i++) ep[pos[i]] = 8 + val[i];
}
const ePos = new Int32Array(11880), eVal = new Int32Array(11880);
function buildEdgeDecodes() {
  const pos = [0,0,0,0], val = [0,0,0,0];
  for (let v = 0; v < 11880; v++) {
    combDec((v / 24) | 0, pos); permDec(v % 24, 4, val);
    ePos[v] = pos[0] | (pos[1] << 4) | (pos[2] << 8) | (pos[3] << 12);
    eVal[v] = val[0] | (val[1] << 2) | (val[2] << 4) | (val[3] << 6);
  }
}
const ep8buf = new Int8Array(8);
function mergeUD(eA, eB) {
  let pp = ePos[eA], vv = eVal[eA];
  for (let i = 0; i < 4; i++) ep8buf[(pp >> (4 * i)) & 15] = (vv >> (2 * i)) & 3;
  pp = ePos[eB]; vv = eVal[eB];
  for (let i = 0; i < 4; i++) ep8buf[(pp >> (4 * i)) & 15] = 4 + ((vv >> (2 * i)) & 3);
  return permRank(ep8buf, 8);
}
const _tcp = new Int8Array(8), _tco = new Int8Array(8), _tep = new Int8Array(12), _teo = new Int8Array(12);
function applyCorner(cp, co, f) {
  for (let t = 0; t < 8; t++) { const fr = MCP[f][t]; _tcp[t] = cp[fr]; _tco[t] = (co[fr] + MCO[f][t]) % 3; }
  cp.set(_tcp); co.set(_tco);
}
function applyEdge(ep, eo, f) {
  for (let t = 0; t < 12; t++) { const fr = MEP[f][t]; _tep[t] = ep[fr]; _teo[t] = (eo[fr] + MEO[f][t]) % 2; }
  ep.set(_tep); eo.set(_teo);
}
function moveTable(size, setFn, getFn, corner) {
  const tab = new Int32Array(size * 18);
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < size; i++) {
    setFn(cp, co, ep, eo, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) {
        if (corner) applyCorner(cp, co, f); else applyEdge(ep, eo, f);
        tab[i * 18 + f * 3 + k] = getFn(cp, co, ep, eo);
      }
      if (corner) applyCorner(cp, co, f); else applyEdge(ep, eo, f);
    }
  }
  return tab;
}
function permMoveTable(phase2Only, edge) {
  const tab = new Int32Array(40320 * 18);
  const p = new Int8Array(12), np = new Int8Array(12);
  for (let v = 0; v < 40320; v++) {
    permDec(v, 8, p);
    for (let i = 8; i < 12; i++) p[i] = i;
    for (let f = 0; f < 6; f++) {
      const base = p.slice();
      for (let k = 0; k < 3; k++) {
        if (edge) { for (let t = 0; t < 12; t++) np[t] = base[MEP[f][t]]; }
        else { for (let t = 0; t < 8; t++) np[t] = base[MCP[f][t]]; }
        base.set(np);
        if (!phase2Only || IS2[f * 3 + k]) tab[v * 18 + f * 3 + k] = permRank(base, 8);
      }
    }
  }
  return tab;
}
let twistM, flipM, frtobrM, cornerM, udM, eAM, eBM, sliceM, stMove, sfMove;
let sliceTwistP, sliceFlipP, cornerSliceP, edgeSliceP, twistFlipP, cornerDistP, cornerDist2P, csDistP, minCd2P, minCsP, minEdAP, minEdBP;
let b1off, b1fl, b1d; // phase 1 ball radius 7, blocks by tw*495+sl, entries sorted by fl
const b1CacheK = new Uint32Array(1 << 19), b1CacheD = new Int8Array(1 << 19);
let b2off, b2e, b2d; // phase 2 ball radius 8, blocks by c*24+sp, entries sorted by e
function ball1Lookup(tw, fl, sl) {
  const key = tw * 1013760 + fl * 495 + sl;
  const h = (Math.imul(key, 2654435761) >>> 0) & 524287;
  if (b1CacheK[h] === key + 1) return b1CacheD[h];
  const b = tw * 495 + sl;
  let lo = b1off[b], hi = b1off[b + 1] - 1;
  let res = -1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const ff = b1fl[mid];
    if (ff === fl) { res = b1d[mid]; break; }
    if (ff < fl) lo = mid + 1; else hi = mid - 1;
  }
  b1CacheK[h] = key + 1; b1CacheD[h] = res;
  return res;
}
function ball2Lookup(c, e, sp) {
  const b = c * 24 + sp;
  let i = b2off[b];
  const end = b2off[b + 1];
  while (i < end) {
    const ee = b2e[i];
    if (ee === e) return b2d[i];
    if (ee > e) break;
    i++;
  }
  return -1;
}
function buildBalls() {
  const S1 = 1 << 25;
  const seen1 = new Uint32Array(S1);
  const ins1 = (key) => {
    let h = (Math.imul(key, 2654435761) >>> 0) & (S1 - 1);
    while (seen1[h] !== 0) { if (seen1[h] === key + 1) return false; h = (h + 1) & (S1 - 1); }
    seen1[h] = key + 1; return true;
  };
  const CAP1 = 14000000;
  const b1tw = new Uint16Array(CAP1), b1flA = new Uint16Array(CAP1), b1sl = new Uint16Array(CAP1), b1dd = new Uint8Array(CAP1);
  let b1n = 1;
  ins1(0);
  let fTw = new Uint16Array(13000000), fFl = new Uint16Array(13000000), fSl = new Uint16Array(13000000);
  let nTw = new Uint16Array(13000000), nFl = new Uint16Array(13000000), nSl = new Uint16Array(13000000);
  let fLen1 = 1;
  const seenKeys = new Uint32Array(1200000);
  seenKeys[0] = 0;
  for (let d = 1; d <= 6; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen1; i++) {
      const tw = fTw[i], fl = fFl[i], sl = fSl[i];
      const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ntw = twistM[tw18 + m], nfl = flipM[fl18 + m], nsl = sliceM[sl18 + m];
        const nk = ntw * 1013760 + nfl * 495 + nsl;
        if (ins1(nk)) { nTw[nLen] = ntw; nFl[nLen] = nfl; nSl[nLen] = nsl; nLen++; seenKeys[b1n] = nk; b1tw[b1n] = ntw; b1flA[b1n] = nfl; b1sl[b1n] = nsl; b1dd[b1n] = d; b1n++; }
      }
    }
    const t1 = fTw; fTw = nTw; nTw = t1;
    const t2 = fFl; fFl = nFl; nFl = t2;
    const t3 = fSl; fSl = nSl; nSl = t3;
    fLen1 = nLen;
  }
  {
    const seenSorted = seenKeys.subarray(0, b1n).slice().sort();
    const cand = new Uint32Array(fLen1 * 18);
    let cn = 0;
    for (let i = 0; i < fLen1; i++) {
      const tw = fTw[i], fl = fFl[i], sl = fSl[i];
      const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18;
      for (let m = 0; m < 18; m++) {
        cand[cn++] = twistM[tw18 + m] * 1013760 + flipM[fl18 + m] * 495 + sliceM[sl18 + m];
      }
    }
    const tmp = new Uint32Array(cn);
    const cnt = new Int32Array(65536);
    for (let i = 0; i < cn; i++) cnt[cand[i] & 65535]++;
    let sum = 0;
    for (let i = 0; i < 65536; i++) { const t = cnt[i]; cnt[i] = sum; sum += t; }
    for (let i = 0; i < cn; i++) tmp[cnt[cand[i] & 65535]++] = cand[i];
    cnt.fill(0);
    for (let i = 0; i < cn; i++) cnt[(tmp[i] >>> 16) & 65535]++;
    sum = 0;
    for (let i = 0; i < 65536; i++) { const t = cnt[i]; cnt[i] = sum; sum += t; }
    for (let i = 0; i < cn; i++) cand[cnt[(tmp[i] >>> 16) & 65535]++] = tmp[i];
    let si = 0;
    const sn = seenSorted.length;
    for (let i = 0; i < cn; i++) {
      const k = cand[i];
      if (i > 0 && k === cand[i - 1]) continue;
      while (si < sn && seenSorted[si] < k) si++;
      if (si < sn && seenSorted[si] === k) continue;
      const ntw = (k / 1013760) | 0, nfl = ((k % 1013760) / 495) | 0, nsl = k % 495;
      b1tw[b1n] = ntw; b1flA[b1n] = nfl; b1sl[b1n] = nsl; b1dd[b1n] = 7; b1n++;
    }
  }
  const NB1 = 2187 * 495;
  b1off = new Int32Array(NB1 + 1);
  for (let i = 0; i < b1n; i++) b1off[b1tw[i] * 495 + b1sl[i] + 1]++;
  for (let b = 0; b < NB1; b++) b1off[b + 1] += b1off[b];
  b1fl = new Uint16Array(b1n); b1d = new Uint8Array(b1n);
  const fill1 = Int32Array.from(b1off);
  for (let i = 0; i < b1n; i++) {
    const at = fill1[b1tw[i] * 495 + b1sl[i]]++;
    b1fl[at] = b1flA[i]; b1d[at] = b1dd[i];
  }
  for (let b = 0; b < NB1; b++) {
    for (let i = b1off[b] + 1; i < b1off[b + 1]; i++) {
      const fv = b1fl[i], dv = b1d[i];
      let j = i - 1;
      while (j >= b1off[b] && b1fl[j] > fv) { b1fl[j + 1] = b1fl[j]; b1d[j + 1] = b1d[j]; j--; }
      b1fl[j + 1] = fv; b1d[j + 1] = dv;
    }
  }
  const S2 = 1 << 21;
  const seen = new Float64Array(S2).fill(-1);
  const ins2 = (key) => {
    let h = ((Math.imul(key % 4294967296, 2654435761) ^ Math.imul((key / 4294967296) | 0, 2246822519)) >>> 0) & (S2 - 1);
    while (seen[h] !== -1) { if (seen[h] === key) return false; h = (h + 1) & (S2 - 1); }
    seen[h] = key; return true;
  };
  const CAP2 = 5200000;
  const bc = new Int32Array(CAP2), be = new Uint16Array(CAP2), bs = new Uint8Array(CAP2), bd = new Uint8Array(CAP2);
  let bn = 1;
  ins2(0);
  let fc = new Int32Array(4200000), fe = new Int32Array(4200000), fs = new Uint8Array(4200000);
  let nc = new Int32Array(4200000), ne = new Int32Array(4200000), ns = new Uint8Array(4200000);
  let fLen = 1;
  for (let d = 1; d <= 7; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const c = fc[i], e = fe[i], sp = fs[i];
      for (const m of MOVES2) {
        const c2 = cornerM[c * 18 + m], e2 = udM[e * 18 + m], s2 = frtobrM[sp * 18 + m];
        if (ins2(c2 * 967680 + e2 * 24 + s2)) { nc[nLen] = c2; ne[nLen] = e2; ns[nLen] = s2; nLen++; bc[bn] = c2; be[bn] = e2; bs[bn] = s2; bd[bn] = d; bn++; }
      }
    }
    const tc = fc; fc = nc; nc = tc;
    const te = fe; fe = ne; ne = te;
    const ts = fs; fs = ns; ns = ts;
    fLen = nLen;
  }
  const NB = 40320 * 24;
  b2off = new Int32Array(NB + 1);
  for (let i = 0; i < bn; i++) b2off[bc[i] * 24 + bs[i] + 1]++;
  for (let b = 0; b < NB; b++) b2off[b + 1] += b2off[b];
  b2e = new Uint16Array(bn); b2d = new Uint8Array(bn);
  const fillAt = Int32Array.from(b2off);
  for (let i = 0; i < bn; i++) {
    const at = fillAt[bc[i] * 24 + bs[i]]++;
    b2e[at] = be[i]; b2d[at] = bd[i];
  }
  for (let b = 0; b < NB; b++) {
    for (let i = b2off[b] + 1; i < b2off[b + 1]; i++) {
      const ev = b2e[i], dv = b2d[i];
      let j = i - 1;
      while (j >= b2off[b] && b2e[j] > ev) { b2e[j + 1] = b2e[j]; b2d[j + 1] = b2d[j]; j--; }
      b2e[j + 1] = ev; b2d[j + 1] = dv;
    }
  }
}
const MOVES2 = [0,1,2,4,7,9,10,11,13,16];
const IS2 = new Uint8Array(18); for (const m of MOVES2) IS2[m] = 1;
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [], b = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) { a.push(m); if (IS2[m]) b.push(m); }
  }
  NEXT1.push(Int8Array.from(a)); NEXT2.push(Int8Array.from(b));
}
function bfs(size, moves, nextFn, start = 0) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[start] = 0; q[0] = start;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    for (let i = 0; i < moves.length; i++) {
      const t = nextFn(s, moves[i]);
      if (dist[t] === 255) { dist[t] = d; q[tail++] = t; }
    }
  }
  return dist;
}
function productBfs(sizeA, tabA, sizeB, tabB, moves, start = 0) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const tabAS = new Int32Array(sizeA * 18);
  for (let i = 0; i < sizeA * 18; i++) tabAS[i] = tabA[i] * sizeB;
  let frontier = new Int32Array(size);
  let next = new Int32Array(size);
  dist[start] = 0; frontier[0] = start;
  let fLen = 1;
  for (let d = 1; fLen > 0; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const st = frontier[i];
      const a = (st / sizeB) | 0, b = st - a * sizeB;
      const a18 = a * 18, b18 = b * 18;
      for (let j = 0; j < moves.length; j++) {
        const m = moves[j];
        const ns = tabAS[a18 + m] + tabB[b18 + m];
        if (dist[ns] === 255) { dist[ns] = d; next[nLen++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fLen = nLen;
  }
  return dist;
}
function buildCornerSlicePdb() {
  const size = 40320 * 495;
  const dist = new Uint8Array(size).fill(255);
  let frontier = new Int32Array(size), next = new Int32Array(size);
  dist[0] = 0; frontier[0] = 0;
  let fLen = 1;
  for (let d = 1; d <= 6 && fLen > 0; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const st = frontier[i];
      const c = (st / 495) | 0, sl = st - c * 495;
      const cb = c * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = cornerM[cb + m] * 495 + sliceM[sb + m];
        if (dist[ns] === 255) { dist[ns] = d; next[nLen++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fLen = nLen;
  }
  for (let d = 7; d <= 8; d++) {
    for (let st = 0; st < size; st++) {
      if (dist[st] !== 255) continue;
      const c = (st / 495) | 0, sl = st - c * 495;
      const cb = c * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        if (dist[cornerM[cb + m] * 495 + sliceM[sb + m]] === d - 1) { dist[st] = d; break; }
      }
    }
  }
  for (let st = 0; st < size; st++) if (dist[st] === 255) dist[st] = 9;
  const packed = new Uint8Array(size >> 1);
  for (let st = 0; st < size; st += 2) packed[st >> 1] = dist[st] | (dist[st + 1] << 4);
  return packed;
}
function initTables() {
  buildEdgeDecodes();
  twistM = moveTable(2187,
    (cp, co, ep, eo, i) => { let t = i, par = 0; for (let k = 6; k >= 0; k--) { co[k] = t % 3; par += co[k]; t = (t / 3) | 0; } co[7] = (3 - (par % 3)) % 3; },
    (cp, co) => twistGet(co), true);
  flipM = moveTable(2048,
    (cp, co, ep, eo, i) => { let t = i, par = 0; for (let k = 10; k >= 0; k--) { eo[k] = t % 2; par += eo[k]; t = (t / 2) | 0; } eo[11] = (2 - (par % 2)) % 2; },
    (cp, co, ep, eo) => flipGet(eo), false);
  frtobrM = moveTable(11880, (cp, co, ep, eo, i) => frtobrSet(ep, i), (cp, co, ep) => frtobrGet(ep), false);
  cornerM = permMoveTable(false, false);
  udM = permMoveTable(true, true);
  eAM = moveTable(11880, (cp, co, ep, eo, i) => sliceEdgesSet(ep, i, 0), (cp, co, ep) => sliceEdgesGet(ep, 0), false);
  eBM = moveTable(11880, (cp, co, ep, eo, i) => sliceEdgesSet(ep, i, 4), (cp, co, ep) => sliceEdgesGet(ep, 4), false);
  const all = []; for (let m = 0; m < 18; m++) all.push(m);
  sliceM = new Int32Array(495 * 18);
  for (let s = 0; s < 495; s++) for (let m = 0; m < 18; m++) sliceM[s * 18 + m] = (frtobrM[s * 24 * 18 + m] / 24) | 0;
  sliceTwistP = productBfs(2187, twistM, 495, sliceM, all);
  sliceFlipP = productBfs(2048, flipM, 495, sliceM, all);
  twistFlipP = productBfs(2187, twistM, 2048, flipM, all);
  cornerSliceP = productBfs(40320, cornerM, 24, frtobrM, MOVES2);
  edgeSliceP = productBfs(40320, udM, 24, frtobrM, MOVES2);
  cornerDistP = bfs(40320, all, (s, m) => cornerM[s * 18 + m]);
  cornerDist2P = bfs(40320, MOVES2, (s, m) => cornerM[s * 18 + m]);
  minCd2P = cornerDist2P;
  minCsP = new Uint8Array(9 * 40320);
  for (let c = 0; c < 40320; c++) {
    let best = 255;
    for (let sp = 0; sp < 24; sp++) { const v = cornerSliceP[c * 24 + sp]; if (v < best) best = v; }
    minCsP[c] = best;
  }
  for (let r = 1; r <= 8; r++) {
    const prev = (r - 1) * 40320, cur = r * 40320;
    for (let c = 0; c < 40320; c++) {
      let best = minCsP[prev + c];
      const cb = c * 18;
      for (let m = 0; m < 18; m++) { const v = minCsP[prev + cornerM[cb + m]]; if (v < best) best = v; }
      minCsP[cur + c] = best;
    }
  }
  const buildMinEd = (eM) => {
    const G = new Uint8Array(11880).fill(255);
    for (let x = 0; x < 11880; x++) {
      const pp = ePos[x];
      const pos = [(pp) & 15, (pp >> 4) & 15, (pp >> 8) & 15, (pp >> 12) & 15];
      if (pos[3] >= 8) continue;
      const comp = [];
      for (let i = 0; i < 8; i++) if (!pos.includes(i)) comp.push(i);
      const cIdx = combIdx(comp);
      let best = 255;
      for (let p = 0; p < 24; p++) {
        const other = cIdx * 24 + p;
        const e = eM === eAM ? mergeUD(x, other) : mergeUD(other, x);
        for (let sp = 0; sp < 24; sp++) { const v = edgeSliceP[e * 24 + sp]; if (v < best) best = v; }
      }
      G[x] = best;
    }
    const out = new Uint8Array(9 * 11880);
    for (let i = 0; i < 11880; i++) out[i] = G[i];
    for (let r = 1; r <= 8; r++) {
      const prev = (r - 1) * 11880, cur = r * 11880;
      for (let x = 0; x < 11880; x++) {
        let best = out[prev + x];
        const xb = x * 18;
        for (let m = 0; m < 18; m++) { const v = out[prev + eM[xb + m]]; if (v < best) best = v; }
        out[cur + x] = best;
      }
    }
    return out;
  };
  minEdAP = buildMinEd(eAM);
  minEdBP = buildMinEd(eBM);
  csDistP = buildCornerSlicePdb();
  buildBalls();
}
function simplify(moves) {
  const a = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < a.length; i++) {
      const f1 = (a[i] / 3) | 0, f2 = (a[i + 1] / 3) | 0;
      if (f1 === f2) {
        const p = (a[i] % 3 + 1 + a[i + 1] % 3 + 1) % 4;
        if (p === 0) a.splice(i, 2); else { a[i] = f1 * 3 + p - 1; a.splice(i + 1, 1); }
        changed = true; break;
      }
      if (i + 2 < a.length) {
        const f3 = (a[i + 2] / 3) | 0;
        if (f3 === f1 && Math.abs(f2 - f1) === 3) {
          const p = (a[i] % 3 + 1 + a[i + 2] % 3 + 1) % 4;
          const mid = a[i + 1];
          a.splice(i, 3);
          if (p !== 0) a.splice(i, 0, f1 * 3 + p - 1);
          a.splice(i, 0, mid);
          changed = true; break;
        }
      }
    }
  }
  return a;
}
const bM = new Int32Array(40 * 18), bD = new Int32Array(40 * 18);
const bTw = new Int32Array(40 * 18), bFl = new Int32Array(40 * 18), bFr = new Int32Array(40 * 18);
const bC = new Int32Array(40 * 18), bEA = new Int32Array(40 * 18), bEB = new Int32Array(40 * 18);
const bE = new Int32Array(40 * 18), bSp = new Int32Array(40 * 18), bOrd = new Int32Array(40 * 18);
const LEAF_CAP = 8192;
const leafC = new Int32Array(LEAF_CAP), leafE = new Int32Array(LEAF_CAP);
const leafSp = new Int32Array(LEAF_CAP), leafD2 = new Int32Array(LEAF_CAP);
const leafPath = new Int8Array(LEAF_CAP * 24);
const leafOrd = new Int32Array(LEAF_CAP);
function runVariant(cube, budget, state, mapBack, firstOnly, d1From, d1To) {
  const twM = twistM, flM = flipM, frM = frtobrM, cM = cornerM, uM = udM, eaM = eAM, ebM = eBM, slM = sliceM;
  const stP = sliceTwistP, sfP = sliceFlipP, tfP = twistFlipP, csP = cornerSliceP, esP = edgeSliceP, cd2P = cornerDist2P;
  const tw0 = twistGet(cube.co), fl0 = flipGet(cube.eo), fr0 = frtobrGet(cube.ep);
  const sl0 = (fr0 / 24) | 0;
  const cp0 = permRank(cube.cp, 8);
  const eA0 = sliceEdgesGet(cube.ep, 0), eB0 = sliceEdgesGet(cube.ep, 4);
  const path = new Int8Array(64);
  let nodes = 0, stop = false, leafCnt = 0, curD1 = 0, leafLimit = Infinity, leafStop = false, minLeafTot = 99, leavesAll = 0, lastLow20 = 0, lastLeaves = 0;
  function h2(c, e, sp) {
    const a = csP[c * 24 + sp], b = esP[e * 24 + sp];
    const d = a > b ? a : b;
    if (d > 9) return d;
    const bd = ball2Lookup(c, e, sp);
    return bd >= 0 ? bd : 8;
  }
  function phase2(depth, rem, c, e, sp, lastFace) {
    if (++nodes > budget) { stop = true; return false; }
    if (nodes > leafLimit) { leafStop = true; return false; }
    const d = h2(c, e, sp);
    if (d > rem) return false;
    if (rem === 0) return d === 0;
    const nx = NEXT2[lastFace];
    const off = depth * 18;
    let cnt = 0;
    for (let i = 0; i < nx.length; i++) {
      const m = nx[i];
      const nc = cM[c * 18 + m], nsp = frM[sp * 18 + m];
      let nd = csP[nc * 24 + nsp];
      if (nd > rem - 1) continue;
      const ne = uM[e * 18 + m];
      const nb = esP[ne * 24 + nsp];
      if (nb > rem - 1) continue;
      if (nb > nd) nd = nb;
      if (nd <= 9) {
        const bd = ball2Lookup(nc, ne, nsp);
        nd = bd >= 0 ? bd : 8;
        if (nd > rem - 1) continue;
      }
      let j = cnt++;
      while (j > 0 && bD[off + j - 1] > nd) {
        bM[off + j] = bM[off + j - 1]; bD[off + j] = bD[off + j - 1];
        bC[off + j] = bC[off + j - 1]; bE[off + j] = bE[off + j - 1]; bSp[off + j] = bSp[off + j - 1];
        j--;
      }
      bM[off + j] = m; bD[off + j] = nd; bC[off + j] = nc; bE[off + j] = ne; bSp[off + j] = nsp;
    }
    for (let i = 0; i < cnt; i++) {
      path[depth] = bM[off + i];
      if (phase2(depth + 1, rem - 1, bC[off + i], bE[off + i], bSp[off + i], (bM[off + i] / 3) | 0)) return true;
      if (stop || leafStop) return false;
    }
    return false;
  }
  function processLeaves() {
    if (leafCnt === 0) return;
    const cntB = new Int32Array(25);
    for (let i = 0; i < leafCnt; i++) cntB[leafD2[i]]++;
    let sum = 0;
    for (let d = 0; d < 25; d++) { const t = cntB[d]; cntB[d] = sum; sum += t; }
    for (let i = 0; i < leafCnt; i++) leafOrd[cntB[leafD2[i]]++] = i;
    for (let oi = 0; oi < leafCnt && !stop; oi++) {
      const li = leafOrd[oi];
      const d2min = leafD2[li];
      if (curD1 + d2min >= state.bestLen) break;
      for (let k = 0; k < curD1; k++) path[k] = leafPath[li * 24 + k];
      leafLimit = nodes + (curD1 + d2min <= state.bestLen - 3 ? 1200000 : 250000); leafStop = false;
      for (let d2 = d2min; curD1 + d2 < state.bestLen && !stop && !leafStop; d2++) {
        if (phase2(curD1, d2, leafC[li], leafE[li], leafSp[li], 6)) {
          const sol = mapBack(simplify(Array.from(path.subarray(0, curD1 + d2))));
          if (sol.length < state.bestLen) {
            state.bestLen = sol.length;
            state.bestMoves = sol;
            if (firstOnly) stop = true;
          }
          break;
        }
      }
    }
    leafCnt = 0;
  }
  function addLeaf(c, fr, eA, eB) {
    if (eA < 0) {
      eA = eA0; eB = eB0;
      for (let k = 0; k < curD1; k++) { const m = path[k]; eA = eaM[eA * 18 + m]; eB = ebM[eB * 18 + m]; }
    }
    const sp = fr % 24;
    const e = mergeUD(eA, eB);
    const d2min = h2(c, e, sp);
    leavesAll++;
    if (curD1 + d2min < minLeafTot) minLeafTot = curD1 + d2min;
    if (curD1 + d2min <= 20) lastLow20++;
    if (curD1 + d2min >= state.bestLen) return;
    const li = leafCnt++;
    leafC[li] = c; leafE[li] = e; leafSp[li] = sp; leafD2[li] = d2min;
    for (let k = 0; k < curD1; k++) leafPath[li * 24 + k] = path[k];
    if (leafCnt >= LEAF_CAP) processLeaves();
  }
  function phase1(depth, rem, tw, fl, fr, c, eA, eB, lastFace) {
    if (++nodes > budget) { stop = true; return; }
    if (rem === 0) {
      if (tw === 0 && fl === 0 && fr < 24 && (depth === 0 || !IS2[path[depth - 1]])) addLeaf(c, fr, eA, eB);
      return;
    }
    const sl = (fr / 24) | 0;
    const d = (tw === 0 && fl === 0 && sl === 0) ? 0 : 1;
    const nx = NEXT1[lastFace];
    const bl = state.bestLen;
    const off = depth * 18;
    let cnt = 0;
    for (let i = 0; i < nx.length; i++) {
      const m = nx[i];
      if (d === 0 && IS2[m]) continue;
      const ntw = twM[tw * 18 + m], nfl = flM[fl * 18 + m], nsl = slM[sl * 18 + m];
      let nd = stP[ntw * 495 + nsl];
      if (nd > rem - 1) continue;
      const nd2 = sfP[nfl * 495 + nsl];
      if (nd2 > rem - 1) continue;
      if (nd2 > nd) nd = nd2;
      if (depth + 1 + nd >= bl) continue;
      const nd3 = tfP[ntw * 2048 + nfl];
      if (nd3 > rem - 1) continue;
      if (nd3 > nd) nd = nd3;
      if (nd <= 7 && nd >= rem - 2 && rem <= 8) {
        const bd = ball1Lookup(ntw, nfl, nsl);
        nd = bd >= 0 ? bd : 8;
        if (nd > rem - 1) continue;
      }
      if (depth + 1 + nd >= bl) continue;
      const nc = cM[c * 18 + m];
      const csIdx = nc * 495 + nsl;
      const csb = (csDistP[csIdx >> 1] >> ((csIdx & 1) * 4)) & 15;
      const tb = csb > nd ? csb : nd;
      if (depth + 1 + tb >= bl) continue;
      const remC = rem - 1;
      let estTot = depth + 1 + tb;
      const neA = eaM[eA * 18 + m], neB = ebM[eB * 18 + m];
      if (remC <= 8) {
        let lb2 = minCsP[remC * 40320 + nc];
        let et = depth + 1 + remC + lb2;
        if (et >= bl) continue;
        const ea = minEdAP[remC * 11880 + neA];
        if (ea < 255 && ea > lb2) { lb2 = ea; et = depth + 1 + remC + lb2; if (et >= bl) continue; }
        const eb = minEdBP[remC * 11880 + neB];
        if (eb < 255 && eb > lb2) { lb2 = eb; et = depth + 1 + remC + lb2; if (et >= bl) continue; }
        if (et > estTot) estTot = et;
      }
      const proxy = estTot * 4 + tb;
      const j = cnt++;
      bM[off + j] = m; bD[off + j] = proxy; bTw[off + j] = ntw; bFl[off + j] = nfl;
      bFr[off + j] = frM[fr * 18 + m]; bC[off + j] = nc; bEA[off + j] = neA; bEB[off + j] = neB;
      bOrd[off + j] = j;
    }
    for (let i = 1; i < cnt; i++) {
      const oi = bOrd[off + i], pv = bD[off + oi];
      let j = i - 1;
      while (j >= 0 && bD[off + bOrd[off + j]] > pv) { bOrd[off + j + 1] = bOrd[off + j]; j--; }
      bOrd[off + j + 1] = oi;
    }
    for (let i = 0; i < cnt; i++) {
      const oi = off + bOrd[off + i];
      path[depth] = bM[oi];
      phase1(depth + 1, rem - 1, bTw[oi], bFl[oi], bFr[oi], bC[oi], bEA[oi], bEB[oi], (bM[oi] / 3) | 0);
      if (stop) return;
    }
  }
  let lb1 = stP[tw0 * 495 + sl0];
  const l2 = sfP[fl0 * 495 + sl0]; if (l2 > lb1) lb1 = l2;
  const l3 = tfP[tw0 * 2048 + fl0]; if (l3 > lb1) lb1 = l3;
  const lbd = ball1Lookup(tw0, fl0, sl0); lb1 = lbd >= 0 ? Math.max(lb1, lbd) : Math.max(lb1, 8);
  const dStart = Math.max(lb1, d1From), dEnd = Math.min(d1To, lb1 + 9);
  for (let d1 = dStart; d1 <= dEnd && !stop; d1++) {
    if (d1 > state.bestLen - 6 && !firstOnly) break;
    curD1 = d1;
    lastLow20 = 0;
    const leavesAtStart = leavesAll;
    phase1(0, d1, tw0, fl0, fr0, cp0, eA0, eB0, 6);
    processLeaves();
    lastLeaves = leavesAll - leavesAtStart;
  }
  return { nodes, minLeafTot, leavesAll, lastLow20, lastLeaves };
}
function variantLb1(cube) {
  const tw = twistGet(cube.co), fl = flipGet(cube.eo), sl = (frtobrGet(cube.ep) / 24) | 0;
  let d = sliceTwistP[tw * 495 + sl];
  const d2 = sliceFlipP[fl * 495 + sl]; if (d2 > d) d = d2;
  const bd = ball1Lookup(tw, fl, sl); if (bd > d) d = bd;
  const cp = permRank(cube.cp, 8);
  const d4 = cornerDistP[cp]; if (d4 > d) d = d4;
  return d;
}
function variantD1lb(cube) {
  const tw = twistGet(cube.co), fl = flipGet(cube.eo), sl = (frtobrGet(cube.ep) / 24) | 0;
  let d = sliceTwistP[tw * 495 + sl];
  const d2 = sliceFlipP[fl * 495 + sl]; if (d2 > d) d = d2;
  const d3 = twistFlipP[tw * 2048 + fl]; if (d3 > d) d = d3;
  const bd = ball1Lookup(tw, fl, sl); if (bd > d) d = bd;
  return d;
}
function buildVariants(cube) {
  const facelets = toFacelets(cube);
  const invFacelets = toFacelets(invertCube(cube));
  const variants = [];
  for (let axis = 0; axis < 3; axis++) {
    for (let inv = 0; inv < 2; inv++) {
      const rot = ROT[axis];
      const vc = parseCube(rotateFacelets(inv ? invFacelets : facelets, rot));
      const mapBack = (moves) => {
        let out = moves.map((m) => rot.Linv[(m / 3) | 0] * 3 + (m % 3));
        if (inv) out = out.reverse().map((m) => ((m / 3) | 0) * 3 + (2 - (m % 3)));
        return simplify(out);
      };
      variants.push({ cube: vc, mapBack, lb1: variantLb1(vc), d1lb: variantD1lb(vc), axis, inv });
    }
  }
  variants.sort((a, b) => a.lb1 - b.lb1 || a.axis - b.axis || a.inv - b.inv);
  return variants;
}
const TOTAL_BUDGET = 9540000; // nodes across all cubes (calibrated in stage 3)
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
const ids = readdirSync(I).sort();
const jobs = ids.map((id) => {
  const cube = parseCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const variants = buildVariants(cube);
  const lbTotal = Math.max(...variants.map((v) => v.lb1));
  return { id, variants, lbTotal, state: { bestLen: 99, bestMoves: [] } };
});
for (const job of jobs) job.vStats = job.variants.map(() => ({ improved: 0, nodes: 0, minLeafTot: 99 }));
let spent = 0;
for (const job of jobs) {
  const v = job.variants[0];
  const initRes = runVariant(v.cube, 600000, job.state, v.mapBack, false, v.d1lb, Math.min(v.d1lb + 4, 12));
  spent += initRes.nodes;
  if (initRes.nodes < 600000) {
    const st0 = job.vStats[0];
    if (!st0.doneD1) st0.doneD1 = {};
    for (let dd = v.d1lb; dd <= Math.min(v.d1lb + 4, 12); dd++) st0.doneD1[dd] = 1;
    st0.leavesAll = initRes.lastLeaves;
    st0.lastMinLeafTot = initRes.minLeafTot;
    st0.lastD1 = Math.min(v.d1lb + 4, 12);
    st0.lastNodes = initRes.nodes;
  }
  if (job.state.bestLen === 99) spent += runVariant(v.cube, 10000000, job.state, v.mapBack, true, v.d1lb, v.d1lb + 9).nodes;
}
const gainW = (job) => {
  const m = job.state.bestLen, gap = m - job.lbTotal;
  return gap <= 0 ? 0 : gap * (10000 / (m * m));
};
const variantW = (job, vi) => {
  const vs = job.variants;
  let w = Math.max(1, vs[vs.length - 1].lb1 + 3 - vs[vi].lb1);
  w *= job.vStats[vi].improved > 0 ? 2.5 : (job.vStats[vi].nodes > 0 ? 0.4 : 1);
  return w;
};
let pool = TOTAL_BUDGET - spent;
const slotScore = (job, vi) => {
  const st = job.vStats[vi];
  const lm = st.lastMinLeafTot !== undefined ? st.lastMinLeafTot : 99;
  let s = gainW(job) * (1 + Math.min(3, (st.leavesAll || 0) / 600));
  if (lm <= job.state.bestLen - 2) s *= 2;
  else if (lm <= job.state.bestLen - 1) s *= 1.4;
  if (st.improved > 0) s *= 1.5;
  return s;
};
const slotScore13 = (job, vi) => {
  const st = job.vStats[vi];
  const m = job.state.bestLen;
  const rate = m >= 21 ? 1.2 : m === 20 ? 0.6 : m === 19 ? 0.15 : m === 18 ? 0.04 : 0.01;
  const leavesNorm = (st.leavesAll || 0) * Math.pow(7, Math.max(0, 12 - (st.lastD1 || 12)));
  let s = leavesNorm * rate;
  const lm = st.lastMinLeafTot !== undefined ? st.lastMinLeafTot : 99;
  if (lm <= m - 1) s *= 1.3;
  if (st.improved > 0) s *= 2.0;
  return s;
};
const slotScore13Norm = (job, vi) => {
  const st = job.vStats[vi];
  const estM = Math.max(0.9, (st.lastNodes || 60000) * 20 / 1e6);
  return slotScore13(job, vi) / estM;
};
function runSlot(job, vi, d1, chunkCap) {
  const v = job.variants[vi];
  const st = job.vStats[vi];
  const last = st.lastNodes || 0;
  const gap = Math.max(1, d1 - (st.lastD1 || d1 - 1));
  const est = Math.max(d1 >= 13 ? 900000 : 60000, last * Math.pow(20, gap));
  const chunk = Math.min(pool, chunkCap, Math.max(est * 1.3, 60000));
  if (chunk < 40000) return false;
  const before = job.state.bestLen;
  const res = runVariant(v.cube, chunk, job.state, v.mapBack, false, d1, d1);
  const used = res.nodes;
  st.improved += Math.max(0, before - job.state.bestLen);
  st.nodes += used;
  st.lastNodes = used;
  st.lastD1 = d1;
  st.lastCut = used >= chunk;
  st.leavesAll = res.leavesAll;
  st.lastLow20 = res.lastLow20;
  st.lastMinLeafTot = res.minLeafTot;
  if (res.minLeafTot < st.minLeafTot) st.minLeafTot = res.minLeafTot;
  if (!st.doneD1) st.doneD1 = {};
  if (used < chunk) st.doneD1[d1] = 1;
  pool -= used;
  return used < chunk;
}
function runLevel(d1v, reserve) {
  let slots = [];
  for (const job of jobs) {
    if (job.state.bestLen <= job.lbTotal) continue;
    job.variants.forEach((v, vi) => {
      if (d1v < v.d1lb || d1v > job.state.bestLen - 6) return;
      if (job.vStats[vi].doneD1 && job.vStats[vi].doneD1[d1v]) return;
      slots.push({ job, vi, s: d1v >= 13 ? slotScore13(job, vi) : slotScore(job, vi) });
    });
  }
  slots.sort((a, b) => b.s - a.s);
  if (d1v === 12) {
    const rankOf = new Map();
    for (const s of slots) {
      const c = rankOf.get(s.job) || 0;
      s.rank = c;
      rankOf.set(s.job, c + 1);
    }
    slots.sort((a, b) => (a.rank - b.rank) || (b.s - a.s));
  } else if (d1v >= 13) {
    const bestByJob = new Map();
    for (const s of slots) {
      const st = s.job.vStats[s.vi];
      s.leavesNorm = (st.leavesAll || 0) * Math.pow(7, Math.max(0, 12 - (st.lastD1 || 12)));
      const cur = bestByJob.get(s.job);
      if (!cur || s.leavesNorm > cur.leavesNorm) bestByJob.set(s.job, s);
    }
    const headSet = new Set(bestByJob.values());
    const head = [], tail = [];
    for (const s of slots) {
      if (headSet.has(s)) head.push(s); else tail.push(s);
    }
    for (const s of head) s.s = slotScore13Norm(s.job, s.vi);
    head.sort((a, b) => b.s - a.s);
    slots = head.concat(tail);
  }
  const retry = [];
  for (const s of slots) {
    if (pool <= reserve) break;
    if (d1v >= 13 && pool - reserve < 400000) break;
    if (d1v >= 13) {
      const st = s.job.vStats[s.vi];
      const gap = Math.max(1, d1v - (st.lastD1 || d1v - 1));
      const est = Math.max(900000, (st.lastNodes || 0) * Math.pow(14, gap));
      if (pool - reserve < est * 0.75) continue;
    }
    const done = runSlot(s.job, s.vi, d1v, pool - reserve);
    if (!done && pool > reserve + 100000) retry.push(s);
  }
  for (const s of retry) {
    if (pool <= reserve) break;
    runSlot(s.job, s.vi, d1v, pool - reserve);
  }
}
for (let d1v = 7; d1v <= 11 && pool > 0; d1v++) runLevel(d1v, 0);
runLevel(12, 5890000);
runLevel(13, 0);
runLevel(12, 0);
if (pool > 300000) {
  let bestSlot = null;
  for (const job of jobs) {
    job.variants.forEach((v, vi) => {
      if (13 > job.state.bestLen - 6) return;
      if (job.vStats[vi].doneD1 && job.vStats[vi].doneD1[13]) return;
      const s = slotScore(job, vi);
      if (!bestSlot || s > bestSlot.s) bestSlot = { job, vi, s };
    });
  }
  if (bestSlot) runSlot(bestSlot.job, bestSlot.vi, 13, pool);
}
for (const job of jobs) {
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), job.state.bestMoves.map(moveName).join(' ') + '\n');
}
