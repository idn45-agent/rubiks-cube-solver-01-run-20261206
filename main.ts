// Two-phase Rubik's cube solver (Kociemba's algorithm), written from scratch.
// Stage 1: single-axis search. Coordinates: twist, flip, slice (phase 1);
// cornerPerm, UDEdgePerm, slicePerm (phase 2). Deterministic: node budgets only.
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

// ---- coordinate helpers ----
const CNK = [];
for (let n = 0; n < 13; n++) { CNK.push(new Int32Array(13)); for (let k = 0; k < 13; k++) CNK[n][k] = (k > n) ? 0 : (k === 0 || k === n) ? 1 : CNK[n-1][k-1] + CNK[n-1][k]; }
const FACT = [1,1,2,6,24,120,720,5040,40320];
function combIdx(p) { // p sorted positions of 4 items among 12 -> 0..494 (0 at {0,1,2,3})
  return CNK[p[0]][1] + CNK[p[1]][2] + CNK[p[2]][3] + CNK[p[3]][4];
}
function combDec(idx, out) {
  let s = idx;
  for (let k = 4; k >= 1; k--) {
    let q = k - 1;
    while (CNK[q + 1][k] <= s) q++;
    out[k - 1] = q; s -= CNK[q][k];
  }
}
function permRank(p, n) { // Lehmer rank of permutation p[0..n-1] of 0..n-1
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
function sliceEdgesGet(ep, base) { // positions+perm of edges base..base+3 -> comb*24+perm (0..11879)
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
// FRtoBR coordinate: slice edges (8..11) with slice==0 when they occupy positions 8..11.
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
const cornerPermGet = (cp) => permRank(cp, 8);
function cornerPermSet(cp, v) { permDec(v, 8, cp); }
const udEdgeGet = (ep) => permRank(ep, 8); // ep[0..7] holds 0..7 in phase 2
function udEdgeSet(ep, v) { permDec(v, 8, ep); for (let i = 8; i < 12; i++) ep[i] = i; }

// packed decodes for merging eA/eB into UDEdgePerm at phase-2 entry
const eAPos = new Int32Array(11880), eAVal = new Int32Array(11880);
const eBPos = new Int32Array(11880), eBVal = new Int32Array(11880);
function buildEdgeDecodes() {
  const pos = [0,0,0,0], val = [0,0,0,0];
  for (let v = 0; v < 11880; v++) {
    combDec((v / 24) | 0, pos); permDec(v % 24, 4, val);
    const pp = pos[0] | (pos[1] << 4) | (pos[2] << 8) | (pos[3] << 12);
    const vv = val[0] | (val[1] << 2) | (val[2] << 4) | (val[3] << 6);
    eAPos[v] = pp; eAVal[v] = vv; eBPos[v] = pp; eBVal[v] = vv;
  }
}
const ep8buf = new Int8Array(8);
function mergeUD(eA, eB) {
  let pp = eAPos[eA], vv = eAVal[eA];
  for (let i = 0; i < 4; i++) ep8buf[(pp >> (4 * i)) & 15] = (vv >> (2 * i)) & 3;
  pp = eBPos[eB]; vv = eBVal[eB];
  for (let i = 0; i < 4; i++) ep8buf[(pp >> (4 * i)) & 15] = 4 + ((vv >> (2 * i)) & 3);
  return permRank(ep8buf, 8);
}

// ---- move tables ----
function applyCorner(cp, co, f) {
  const ncp = new Int8Array(8), nco = new Int8Array(8);
  for (let t = 0; t < 8; t++) { const fr = MCP[f][t]; ncp[t] = cp[fr]; nco[t] = (co[fr] + MCO[f][t]) % 3; }
  cp.set(ncp); co.set(nco);
}
function applyEdge(ep, eo, f) {
  const nep = new Int8Array(12), neo = new Int8Array(12);
  for (let t = 0; t < 12; t++) { const fr = MEP[f][t]; nep[t] = ep[fr]; neo[t] = (eo[fr] + MEO[f][t]) % 2; }
  ep.set(nep); eo.set(neo);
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
let twistM, flipM, frtobrM, cornerM, udM, eAM, eBM;
let sliceTwistP, sliceFlipP, cornerSliceP, edgeSliceP;
const MOVES2 = [0,1,2,4,7,9,10,11,13,16];
const IS2 = new Uint8Array(18); for (const m of MOVES2) IS2[m] = 1;
function bfs(size, moves, nextFn) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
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
function initTables() {
  buildEdgeDecodes();
  twistM = moveTable(2187,
    (cp, co, ep, eo, i) => { let t = i, par = 0; for (let k = 6; k >= 0; k--) { co[k] = t % 3; par += co[k]; t = (t / 3) | 0; } co[7] = (3 - (par % 3)) % 3; },
    (cp, co) => twistGet(co), true);
  flipM = moveTable(2048,
    (cp, co, ep, eo, i) => { let t = i, par = 0; for (let k = 10; k >= 0; k--) { eo[k] = t % 2; par += eo[k]; t = (t / 2) | 0; } eo[11] = (2 - (par % 2)) % 2; },
    (cp, co, ep, eo) => flipGet(eo), false);
  frtobrM = moveTable(11880, (cp, co, ep, eo, i) => frtobrSet(ep, i), (cp, co, ep) => frtobrGet(ep), false);
  cornerM = moveTable(40320, (cp, co, ep, eo, i) => cornerPermSet(cp, i), (cp) => cornerPermGet(cp), true);
  udM = moveTable(40320, (cp, co, ep, eo, i) => udEdgeSet(ep, i), (cp, co, ep) => udEdgeGet(ep), false);
  eAM = moveTable(11880, (cp, co, ep, eo, i) => sliceEdgesSet(ep, i, 0), (cp, co, ep) => sliceEdgesGet(ep, 0), false);
  eBM = moveTable(11880, (cp, co, ep, eo, i) => sliceEdgesSet(ep, i, 4), (cp, co, ep) => sliceEdgesGet(ep, 4), false);
  const all = []; for (let m = 0; m < 18; m++) all.push(m);
  sliceTwistP = bfs(2187 * 495, all, (s, m) => {
    const tw = (s / 495) | 0, sl = s % 495;
    return twistM[tw * 18 + m] * 495 + ((frtobrM[sl * 24 * 18 + m] / 24) | 0);
  });
  sliceFlipP = bfs(2048 * 495, all, (s, m) => {
    const fl = (s / 495) | 0, sl = s % 495;
    return flipM[fl * 18 + m] * 495 + ((frtobrM[sl * 24 * 18 + m] / 24) | 0);
  });
  cornerSliceP = bfs(40320 * 24, MOVES2, (s, m) => {
    const c = (s / 24) | 0, sp = s % 24;
    return cornerM[c * 18 + m] * 24 + frtobrM[sp * 18 + m];
  });
  edgeSliceP = bfs(40320 * 24, MOVES2, (s, m) => {
    const e = (s / 24) | 0, sp = s % 24;
    return udM[e * 18 + m] * 24 + frtobrM[sp * 18 + m];
  });
}
const dist1 = (tw, fl, sl) => Math.max(sliceTwistP[tw * 495 + sl], sliceFlipP[fl * 495 + sl]);
const dist2 = (c, e, sp) => Math.max(cornerSliceP[c * 24 + sp], edgeSliceP[e * 24 + sp]);

// allowed moves after lastFace (6 = none): no same face twice; opposite faces only in U<D, R<L, F<B order
function allowed(lastFace, m) {
  if (lastFace === 6) return true;
  const f = (m / 3) | 0;
  return f !== lastFace && f !== lastFace - 3;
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
        if (p === 0) a.splice(i, 2); else a[i] = f1 * 3 + p - 1, a.splice(i + 1, 1);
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

// ---- search (single axis) ----
function solveCube(cube, nodeBudget) {
  const tw0 = twistGet(cube.co), fl0 = flipGet(cube.eo), fr0 = frtobrGet(cube.ep);
  const sl0 = (fr0 / 24) | 0;
  const cp0 = cornerPermGet(cube.cp);
  const eA0 = sliceEdgesGet(cube.ep, 0), eB0 = sliceEdgesGet(cube.ep, 4);
  const path = new Int8Array(64);
  let best = null, bestLen = 99, nodes = 0, stop = false;

  function phase2(depth, rem, c, e, sp, lastFace) {
    if (++nodes > nodeBudget) { stop = true; return false; }
    const d = dist2(c, e, sp);
    if (d > rem) return false;
    if (rem === 0) return d === 0;
    // collect children ordered by dist2
    const ch = [];
    for (let i = 0; i < 10; i++) {
      const m = MOVES2[i];
      if (!allowed(lastFace, m)) continue;
      const nc = cornerM[c * 18 + m], ne = udM[e * 18 + m], nsp = frtobrM[sp * 18 + m];
      const nd = dist2(nc, ne, nsp);
      if (nd > rem - 1) continue;
      ch.push([nd, m, nc, ne, nsp]);
    }
    ch.sort((x, y) => x[0] - y[0] || x[1] - y[1]);
    for (const [, m, nc, ne, nsp] of ch) {
      path[depth] = m;
      if (phase2(depth + 1, rem - 1, nc, ne, nsp, (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1, c, fr, eA, eB) {
    const sp = fr % 24;
    const e = mergeUD(eA, eB);
    const d2min = dist2(c, e, sp);
    for (let d2 = d2min; d1 + d2 < bestLen && !stop; d2++) {
      if (phase2(d1, d2, c, e, sp, 6)) {
        const sol = simplify(Array.from(path.subarray(0, d1 + d2)));
        if (sol.length < bestLen) { best = sol; bestLen = sol.length; }
        return;
      }
    }
  }

  function phase1(depth, rem, tw, fl, sl, fr, c, eA, eB, lastFace) {
    if (++nodes > nodeBudget) { stop = true; return; }
    const d = dist1(tw, fl, sl);
    if (d > rem) return;
    if (rem === 0) {
      if (d === 0 && (depth === 0 || !IS2[path[depth - 1]])) startPhase2(depth, c, fr, eA, eB);
      return;
    }
    const ch = [];
    for (let m = 0; m < 18; m++) {
      if (!allowed(lastFace, m)) continue;
      if (d === 0 && IS2[m]) continue;
      const ntw = twistM[tw * 18 + m], nfl = flipM[fl * 18 + m];
      const nfr = frtobrM[fr * 18 + m], nsl = (nfr / 24) | 0;
      const nd = dist1(ntw, nfl, nsl);
      if (nd > rem - 1) continue;
      ch.push([nd, m, ntw, nfl, nsl, nfr, cornerM[c * 18 + m], eAM[eA * 18 + m], eBM[eB * 18 + m]]);
    }
    ch.sort((x, y) => x[0] - y[0] || x[1] - y[1]);
    for (const [, m, ntw, nfl, nsl, nfr, nc, neA, neB] of ch) {
      path[depth] = m;
      phase1(depth + 1, rem - 1, ntw, nfl, nsl, nfr, nc, neA, neB, (m / 3) | 0);
      if (stop) return;
    }
  }

  const lb1 = dist1(tw0, fl0, sl0);
  for (let d1 = lb1; d1 < bestLen && !stop; d1++) phase1(0, d1, tw0, fl0, sl0, fr0, cp0, eA0, eB0, 6);
  return { moves: best ?? [], nodes };
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const cube = parseCube(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const { moves } = solveCube(cube, 4000000);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
