// Two-phase Rubik's cube solver (Kociemba's algorithm), written from scratch.
// Stage 2: allocation-free search, six variants (3 axes x inverse), fallback-first
// scheduling under one deterministic node budget. No clock, no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Cubie move definitions (faces U R F D L B): corner/edge permutations + orientation deltas.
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
// Facelet tables (Kociemba order U,R,F,D,L,B).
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

// ---- whole-cube rotations (axis variants) via facelet geometry ----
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

// ---- coordinate helpers ----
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

// ---- tables ----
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
let sliceTwistP, sliceFlipP, cornerSliceP, edgeSliceP, twistFlipP, cornerDistP, cornerDist2P;
// Meet-in-the-middle balls: exact distances near the goals, in hash tables.
let ball1Keys, ball1Dist, ball1Mask; // phase 1: key = tw*1013760 + fl*495 + sl
let ball2Keys, ball2Dist, ball2Mask; // phase 2: key = c*967680 + e*24 + sp
function ball1Lookup(key) {
  let h = (Math.imul(key, 2654435761) >>> 0) & ball1Mask;
  while (true) {
    const k = ball1Keys[h];
    if (k === -1) return -1;
    if (k === key) return ball1Dist[h];
    h = (h + 1) & ball1Mask;
  }
}
function ball2Lookup(key) {
  let h = ((Math.imul(key % 4294967296, 2654435761) ^ Math.imul((key / 4294967296) | 0, 2246822519)) >>> 0) & ball2Mask;
  while (true) {
    const k = ball2Keys[h];
    if (k === -1) return -1;
    if (k === key) return ball2Dist[h];
    h = (h + 1) & ball2Mask;
  }
}
function buildBalls() {
  // Phase-1 ball to depth 6 around (tw,fl,sl) = (0,0,0)
  const S1 = 1 << 22;
  ball1Keys = new Int32Array(S1).fill(-1); ball1Dist = new Uint8Array(S1); ball1Mask = S1 - 1;
  const ins1 = (key, d) => {
    let h = (Math.imul(key, 2654435761) >>> 0) & ball1Mask;
    while (ball1Keys[h] !== -1) { if (ball1Keys[h] === key) return false; h = (h + 1) & ball1Mask; }
    ball1Keys[h] = key; ball1Dist[h] = d; return true;
  };
  let frontier = [0]; ins1(0, 0);
  for (let d = 1; d <= 6; d++) {
    const next = [];
    for (const key of frontier) {
      const tw = (key / 1013760) | 0, fl = ((key % 1013760) / 495) | 0, sl = key % 495;
      for (let m = 0; m < 18; m++) {
        const nk = twistM[tw * 18 + m] * 1013760 + flipM[fl * 18 + m] * 495 + sliceM[sl * 18 + m];
        if (ins1(nk, d)) next.push(nk);
      }
    }
    frontier = next;
  }
  // Phase-2 ball to depth 8 around (c,e,sp) = (0,0,0)
  const S2 = 1 << 23;
  ball2Keys = new Float64Array(S2).fill(-1); ball2Dist = new Uint8Array(S2); ball2Mask = S2 - 1;
  const ins2 = (key, d) => {
    let h = ((Math.imul(key % 4294967296, 2654435761) ^ Math.imul((key / 4294967296) | 0, 2246822519)) >>> 0) & ball2Mask;
    while (ball2Keys[h] !== -1) { if (ball2Keys[h] === key) return false; h = (h + 1) & ball2Mask; }
    ball2Keys[h] = key; ball2Dist[h] = d; return true;
  };
  let fc = [0], fe = [0], fs = [0]; ins2(0, 0);
  for (let d = 1; d <= 6; d++) {
    const nc = [], ne = [], ns = [];
    for (let i = 0; i < fc.length; i++) {
      const c = fc[i], e = fe[i], sp = fs[i];
      for (const m of MOVES2) {
        const c2 = cornerM[c * 18 + m], e2 = udM[e * 18 + m], s2 = frtobrM[sp * 18 + m];
        if (ins2(c2 * 967680 + e2 * 24 + s2, d)) { nc.push(c2); ne.push(e2); ns.push(s2); }
      }
    }
    fc = nc; fe = ne; fs = ns;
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
// BFS over a product of two coordinates (state = a*sizeB + b), inline loops.
function productBfs(sizeA, tabA, sizeB, tabB, moves, start = 0) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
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
        const ns = tabA[a18 + m] * sizeB + tabB[b18 + m];
        if (dist[ns] === 255) { dist[ns] = d; next[nLen++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fLen = nLen;
  }
  return dist;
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
  stMove = new Uint8Array(2187 * 495 * 18);
  for (let tw = 0; tw < 2187; tw++) for (let sl = 0; sl < 495; sl++) {
    const base = (tw * 495 + sl) * 18;
    for (let m = 0; m < 18; m++) stMove[base + m] = sliceTwistP[twistM[tw * 18 + m] * 495 + sliceM[sl * 18 + m]];
  }
  sfMove = new Uint8Array(2048 * 495 * 18);
  for (let fl = 0; fl < 2048; fl++) for (let sl = 0; sl < 495; sl++) {
    const base = (fl * 495 + sl) * 18;
    for (let m = 0; m < 18; m++) sfMove[base + m] = sliceFlipP[flipM[fl * 18 + m] * 495 + sliceM[sl * 18 + m]];
  }
  cornerSliceP = productBfs(40320, cornerM, 24, frtobrM, MOVES2);
  edgeSliceP = productBfs(40320, udM, 24, frtobrM, MOVES2);
  cornerDistP = bfs(40320, all, (s, m) => cornerM[s * 18 + m]);
  cornerDist2P = bfs(40320, MOVES2, (s, m) => cornerM[s * 18 + m]);
  buildBalls();
}

// merge adjacent same-face moves (and opposite-face commute cancellations)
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

// ---- search core (allocation-free) ----
// child buffers per depth (depth < 40, children <= 18)
const bM = new Int32Array(40 * 18), bD = new Int32Array(40 * 18);
const bTw = new Int32Array(40 * 18), bFl = new Int32Array(40 * 18), bFr = new Int32Array(40 * 18);
const bC = new Int32Array(40 * 18), bEA = new Int32Array(40 * 18), bEB = new Int32Array(40 * 18);
const bE = new Int32Array(40 * 18), bSp = new Int32Array(40 * 18);

// Runs one variant. state: {bestLen, bestMoves} in the ORIGINAL cube frame;
// mapBack(movesInVariantFrame) -> moves in original frame. Returns nodes used.
// Phase-1 leaves are buffered and their phase-2 searches run in order of the
// phase-2 lower bound, so the budget reaches the most promising leaves first.
const LEAF_CAP = 8192;
const leafC = new Int32Array(LEAF_CAP), leafE = new Int32Array(LEAF_CAP);
const leafSp = new Int32Array(LEAF_CAP), leafD2 = new Int32Array(LEAF_CAP);
const leafPath = new Int8Array(LEAF_CAP * 24);
const leafOrd = new Int32Array(LEAF_CAP);
function runVariant(cube, budget, state, mapBack, firstOnly, d1From, d1To) {
  const twM = twistM, flM = flipM, frM = frtobrM, cM = cornerM, uM = udM, eaM = eAM, ebM = eBM, slM = sliceM;
  const stP = sliceTwistP, sfP = sliceFlipP, tfP = twistFlipP, csP = cornerSliceP, esP = edgeSliceP, cd2P = cornerDist2P, stMv = stMove, sfMv = sfMove;
  const tw0 = twistGet(cube.co), fl0 = flipGet(cube.eo), fr0 = frtobrGet(cube.ep);
  const sl0 = (fr0 / 24) | 0;
  const cp0 = permRank(cube.cp, 8);
  const eA0 = sliceEdgesGet(cube.ep, 0), eB0 = sliceEdgesGet(cube.ep, 4);
  const path = new Int8Array(64);
  let nodes = 0, stop = false, leafCnt = 0, curD1 = 0, leafLimit = Infinity, leafStop = false, minLeafTot = 99;

  function h2(c, e, sp) {
    const a = csP[c * 24 + sp], b = esP[e * 24 + sp];
    const d = a > b ? a : b;
    if (d > 8) return d;
    const bd = ball2Lookup(c * 967680 + e * 24 + sp);
    return bd > d ? bd : d;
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
      if (nd <= 8) {
        const bd = ball2Lookup(nc * 967680 + ne * 24 + nsp);
        if (bd > nd) nd = bd;
        if (nd > rem - 1) continue;
      }
      // insertion into sorted position by nd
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
    // counting sort leaf indices by d2min (0..24)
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
      leafLimit = nodes + 250000; leafStop = false;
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
    if (curD1 + d2min < minLeafTot) minLeafTot = curD1 + d2min;
    if (curD1 + d2min >= state.bestLen) return;
    const li = leafCnt++;
    leafC[li] = c; leafE[li] = e; leafSp[li] = sp; leafD2[li] = d2min;
    for (let k = 0; k < curD1; k++) leafPath[li * 24 + k] = path[k];
    if (leafCnt >= LEAF_CAP) processLeaves();
  }

  function phase1(depth, rem, tw, fl, fr, c, eA, eB, lastFace) {
    if (++nodes > budget) { stop = true; return; }
    if (depth === 8 && eA < 0) {
      eA = eA0; eB = eB0;
      for (let k = 0; k < 8; k++) { const m = path[k]; eA = eaM[eA * 18 + m]; eB = ebM[eB * 18 + m]; }
    }
    if (rem === 0) {
      if (tw === 0 && fl === 0 && fr < 24 && (depth === 0 || !IS2[path[depth - 1]])) addLeaf(c, fr, eA, eB);
      return;
    }
    const sl = (fr / 24) | 0;
    const d = (tw === 0 && fl === 0 && sl === 0) ? 0 : 1;
    const nx = NEXT1[lastFace];
    const bl = state.bestLen;
    const stBase = (tw * 495 + sl) * 18, sfBase = (fl * 495 + sl) * 18;
    const off = depth * 18;
    let cnt = 0;
    for (let i = 0; i < nx.length; i++) {
      const m = nx[i];
      if (d === 0 && IS2[m]) continue;
      let nd = stMv[stBase + m];
      if (nd > rem - 1) continue;
      const nd2 = sfMv[sfBase + m];
      if (nd2 > rem - 1) continue;
      if (nd2 > nd) nd = nd2;
      if (depth + 1 + nd >= bl) continue;
      const ntw = twM[tw * 18 + m], nfl = flM[fl * 18 + m], nsl = slM[sl * 18 + m];
      const nd3 = tfP[ntw * 2048 + nfl];
      if (nd3 > rem - 1) continue;
      if (nd3 > nd) nd = nd3;
      if (nd <= 6 && (rem <= 7 || depth + 7 >= bl)) {
        const bd = ball1Lookup(ntw * 1013760 + nfl * 495 + nsl);
        if (bd > nd) nd = bd;
        if (nd > rem - 1) continue;
      }
      if (depth + 1 + nd >= bl) continue;
      const nc = cM[c * 18 + m];
      let neA = -1, neB = -1;
      if (depth >= 8) { neA = eaM[eA * 18 + m]; neB = ebM[eB * 18 + m]; }
      const proxy = cd2P[nc] * 2 + nd;
      let j = cnt++;
      while (j > 0 && bD[off + j - 1] > proxy) {
        bM[off + j] = bM[off + j - 1]; bD[off + j] = bD[off + j - 1];
        bTw[off + j] = bTw[off + j - 1]; bFl[off + j] = bFl[off + j - 1]; bFr[off + j] = bFr[off + j - 1];
        bC[off + j] = bC[off + j - 1]; bEA[off + j] = bEA[off + j - 1]; bEB[off + j] = bEB[off + j - 1];
        j--;
      }
      bM[off + j] = m; bD[off + j] = proxy; bTw[off + j] = ntw; bFl[off + j] = nfl;
      bFr[off + j] = frM[fr * 18 + m]; bC[off + j] = nc; bEA[off + j] = neA; bEB[off + j] = neB;
    }
    for (let i = 0; i < cnt; i++) {
      path[depth] = bM[off + i];
      phase1(depth + 1, rem - 1, bTw[off + i], bFl[off + i], bFr[off + i], bC[off + i], bEA[off + i], bEB[off + i], (bM[off + i] / 3) | 0);
      if (stop) return;
    }
  }

  let lb1 = stP[tw0 * 495 + sl0];
  const l2 = sfP[fl0 * 495 + sl0]; if (l2 > lb1) lb1 = l2;
  const l3 = tfP[tw0 * 2048 + fl0]; if (l3 > lb1) lb1 = l3;
  const lbd = ball1Lookup(tw0 * 1013760 + fl0 * 495 + sl0); if (lbd > lb1) lb1 = lbd;
  const dStart = Math.max(lb1, d1From), dEnd = Math.min(d1To, lb1 + 9);
  for (let d1 = dStart; d1 <= dEnd && !stop; d1++) {
    if (d1 > state.bestLen - 6 && !firstOnly) break;
    curD1 = d1;
    phase1(0, d1, tw0, fl0, fr0, cp0, eA0, eB0, 6);
    processLeaves();
  }
  return { nodes, minLeafTot };
}

function variantLb1(cube) {
  const tw = twistGet(cube.co), fl = flipGet(cube.eo), sl = (frtobrGet(cube.ep) / 24) | 0;
  let d = sliceTwistP[tw * 495 + sl];
  const d2 = sliceFlipP[fl * 495 + sl]; if (d2 > d) d = d2;
  const bd = ball1Lookup(tw * 1013760 + fl * 495 + sl); if (bd > d) d = bd;
  const cp = permRank(cube.cp, 8);
  const d4 = cornerDistP[cp]; if (d4 > d) d = d4;
  return d;
}

function variantD1lb(cube) {
  const tw = twistGet(cube.co), fl = flipGet(cube.eo), sl = (frtobrGet(cube.ep) / 24) | 0;
  let d = sliceTwistP[tw * 495 + sl];
  const d2 = sliceFlipP[fl * 495 + sl]; if (d2 > d) d = d2;
  const d3 = twistFlipP[tw * 2048 + fl]; if (d3 > d) d = d3;
  const bd = ball1Lookup(tw * 1013760 + fl * 495 + sl); if (bd > d) d = bd;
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

const TOTAL_BUDGET = 19000000; // nodes across all cubes (calibrated in stage 3)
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
// Fallback: a valid solution for every cube before any optimisation.
let spent = 0;
for (const job of jobs) {
  const v = job.variants[0];
  spent += runVariant(v.cube, 600000, job.state, v.mapBack, false, v.d1lb, v.d1lb + 4).nodes;
  if (job.state.bestLen === 99) spent += runVariant(v.cube, 10000000, job.state, v.mapBack, true, v.d1lb, v.d1lb + 9).nodes;
}
// Optimisation in rounds by phase-1 depth offset: shallow levels of every
// variant run before deep levels of any, so the budget is not stranded in
// one variant's deep enumeration. Unused slot budget returns to the pool.
for (const job of jobs) job.vStats = job.variants.map(() => ({ improved: 0, nodes: 0, minLeafTot: 99 }));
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
const wOff = [10, 9, 8, 6, 4, 3, 2, 1, 1];
for (let offset = 0; offset < wOff.length && pool > 0; offset++) {
  const slots = [];
  for (const job of jobs) {
    if (job.state.bestLen <= job.lbTotal) continue;
    job.variants.forEach((v, vi) => {
      const d1 = v.d1lb + offset;
      if (d1 > job.state.bestLen - 6) return;
      if (offset >= 5) {
        const st = job.vStats[vi];
        if (!(st.minLeafTot <= job.state.bestLen - 1 || st.improved > 0)) return;
      }
      slots.push({ job, v, vi, d1, w: gainW(job) * variantW(job, vi) });
    });
  }
  if (slots.length === 0) continue;
  slots.sort((a, b) => b.w - a.w);
  const wRest = wOff.slice(offset).reduce((a, b) => a + b, 0);
  let roundLeft = Math.floor(pool * wOff[offset] / wRest);
  for (const s of slots) {
    if (roundLeft <= 0) break;
    const last = s.job.vStats[s.vi].lastNodes || 0;
    const est = Math.max(120000, last * 9);
    const chunk = Math.min(roundLeft, Math.max(est, Math.floor(roundLeft / 3)));
    const before = s.job.state.bestLen;
    const res = runVariant(s.v.cube, chunk, s.job.state, s.v.mapBack, false, s.d1, s.d1);
    const used = res.nodes;
    s.job.vStats[s.vi].improved += Math.max(0, before - s.job.state.bestLen);
    s.job.vStats[s.vi].nodes += used;
    s.job.vStats[s.vi].lastNodes = used;
    if (res.minLeafTot < s.job.vStats[s.vi].minLeafTot) s.job.vStats[s.vi].minLeafTot = res.minLeafTot;
    roundLeft -= used; pool -= used;
  }
}
for (const job of jobs) {
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), job.state.bestMoves.map(moveName).join(' ') + '\n');
}
