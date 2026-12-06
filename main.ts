// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver,
// 6 December 2026" bounty: Herbert Kociemba's two-phase algorithm, written
// from scratch for this entry.
//
// The cube model and the six face turns follow the competition's own spec
// (generator/subject/cube.mjs in the kit, a port of cubejs 1.3.2): Kociemba
// facelet order, faces U R F D L B, moves as face*3+power in the half-turn
// metric. Everything else is my own build:
//
//   * the 18 moves are composed once from the six face turns, and every
//     search step multiplies the cubie state by one composed move;
//   * the phase coordinates (twist, flip, slice, corner/edge permutations)
//     get their move tables from decoded representatives, and the pruning
//     tables are breadth-first searches over pairs of coordinates;
//   * phase 1 is an IDA* search with a resumable explicit stack, so a view
//     can be paused on a node budget and picked up exactly where it left
//     off; phase 2 is a bounded depth-first search inside G1;
//   * six views (three phase-1 axes, each on the cube and on its inverse)
//     are searched round-robin under one deterministic node budget, so the
//     two graded executions always write the same bytes. No clock is read.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, chmodSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Spec data: faces, facelet layout, the six basic face turns (the kit's
// cube.mjs, BASIC). cp/ep: the cubie now at a position came from the cubie
// named; co/eo: the orientation added at that position.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six face turns, faces U R F D L B (kit's BASIC, in the same order).
const TURN = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose two cubie moves: apply `a`, then `b` (the kit's multiply order).
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    cp[to] = a.cp[b.cp[to]];
    co[to] = (a.co[b.cp[to]] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    ep[to] = a.ep[b.ep[to]];
    eo[to] = (a.eo[b.ep[to]] + b.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}
const IDENTITY = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};
// All 18 moves (face*3+power): a face turn applied power+1 times.
const MOVE18 = [];
for (let face = 0; face < 6; face++) {
  for (let power = 0; power < 3; power++) {
    let m = IDENTITY;
    for (let k = 0; k <= power; k++) m = composeMove(m, TURN[face]);
    MOVE18.push(m);
  }
}

// ---------------------------------------------------------------------------
// Cubie cube: cp/co (8 corners), ep/eo (12 edges). A move is face*3+power.
// ---------------------------------------------------------------------------
function solvedState() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneState(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}
function stateSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}
// Apply move m to the state, in place (the kit's multiply order).
function applyMove(s, m) {
  const mv = MOVE18[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    cp[to] = s.cp[mv.cp[to]];
    co[to] = (s.co[mv.cp[to]] + mv.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    ep[to] = s.ep[mv.ep[to]];
    eo[to] = (s.eo[mv.ep[to]] + mv.eo[to]) % 2;
  }
  s.cp = cp; s.co = co; s.ep = ep; s.eo = eo;
}
function applyMoves(s, moves) {
  for (const m of moves) applyMove(s, m);
}
function invertState(s) {
  const r = solvedState();
  for (let i = 0; i < 8; i++) {
    r.cp[s.cp[i]] = i;
    r.co[s.cp[i]] = (3 - s.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    r.ep[s.ep[i]] = i;
    r.eo[s.ep[i]] = s.eo[i];
  }
  return r;
}
function invertMoveList(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    const face = (m / 3) | 0, power = m % 3;
    out[i] = face * 3 + (power === 0 ? 2 : power === 2 ? 0 : 1);
  }
  return out;
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function stateToFacelets(s) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + s.co[i]) % 3]] = CORNER_COLOR[s.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + s.eo[i]) % 2]] = EDGE_COLOR[s.ep[i]][n];
  return out.join('');
}
function stateFromFacelets(text) {
  if (typeof text !== 'string' || !/^[URFDLB]{54}$/.test(text)) return null;
  for (let i = 0; i < 6; i++) if (text[9 * i + 4] !== FACES[i]) return null;
  const s = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && text[CORNER_FACELET[i][ori]] !== 'U' && text[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = text[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = text[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === text[CORNER_FACELET[i][ori]] && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    s.cp[i] = j;
    s.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = text[EDGE_FACELET[i][0]];
    const b = text[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    s.ep[i] = j;
    s.eo[i] = o;
  }
  if (stateToFacelets(s) !== text) return null;
  return s;
}

// ---------------------------------------------------------------------------
// Coordinates. twist = corner orientation (3^7 = 2187), flip = edge
// orientation (2^11 = 2048), slice = positions of the 4 UD-slice edges
// (C(12,4) = 495), corner permutation (8!), UD-edge permutation (8!) and
// slice-edge permutation (4!) — the two-phase algorithm's coordinates.
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 4; k++) {
    CNK[n][k] = k === 0 ? 1 : k > n ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}
function twistCode(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function flipCode(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function sliceCode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return CNK[pos[0]][1] + CNK[pos[1]][2] + CNK[pos[2]][3] + CNK[pos[3]][4];
}
function slicePositions(code) {
  // Unrank: the 4 sorted positions whose combination index is `code`.
  const pos = [0, 0, 0, 0];
  let rem = code;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= rem) p++;
    pos[k - 1] = p;
    rem -= CNK[p][k];
  }
  return pos;
}
function permCode(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}
function permFromCode(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  let rem = idx;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (rem / f) | 0;
    rem -= q * f;
    p[i] = avail[q];
    avail.splice(q, 1);
  }
  return p;
}
const cornerPermCode = (cp) => permCode(cp, 8);
const udEdgePermCode = (ep) => permCode(ep.slice(0, 8), 8);
const slicePermCode = (ep) => permCode([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);

// ---------------------------------------------------------------------------
// Move tables for the coordinates. Each is built from a representative
// state decoded from the coordinate: twist/flip/slice use the 18 moves,
// the phase-2 tables use the 10 G1 moves (U U2 U' D D2 D' R2 L2 F2 B2).
// ---------------------------------------------------------------------------
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
let TWIST_MOVE, FLIP_MOVE, SLICE_MOVE;
let CPERM_MOVE, EPERM_MOVE, SPERM_MOVE;

function buildMoveTables() {
  TWIST_MOVE = new Uint16Array(2187 * 18);
  FLIP_MOVE = new Uint16Array(2048 * 18);
  SLICE_MOVE = new Uint16Array(495 * 18);
  CPERM_MOVE = new Uint16Array(40320 * 10);
  EPERM_MOVE = new Uint16Array(40320 * 10);
  SPERM_MOVE = new Uint8Array(24 * 10);
  const s = solvedState();
  // Corner orientation: decode base-3, the last corner from the sum rule.
  for (let t = 0; t < 2187; t++) {
    let rem = t, sum = 0;
    for (let i = 0; i < 7; i++) { s.co[i] = rem % 3; sum += s.co[i]; rem = (rem / 3) | 0; }
    s.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const d = cloneState(s);
      applyMove(d, m);
      TWIST_MOVE[t * 18 + m] = twistCode(d.co);
    }
  }
  // Edge orientation: decode base-2, the last edge from the parity rule.
  for (let f = 0; f < 2048; f++) {
    let rem = f, sum = 0;
    for (let i = 0; i < 11; i++) { s.eo[i] = rem % 2; sum += s.eo[i]; rem = (rem / 2) | 0; }
    s.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const d = cloneState(s);
      applyMove(d, m);
      FLIP_MOVE[f * 18 + m] = flipCode(d.eo);
    }
  }
  // Slice: the four slice edges sit at the decoded positions.
  for (let code = 0; code < 495; code++) {
    const pos = slicePositions(code);
    const inSlice = new Set(pos);
    let ud = 0, sl = 8;
    for (let i = 0; i < 12; i++) s.ep[i] = inSlice.has(i) ? sl++ : ud++;
    for (let m = 0; m < 18; m++) {
      const d = cloneState(s);
      applyMove(d, m);
      SLICE_MOVE[code * 18 + m] = sliceCode(d.ep);
    }
  }
  // Phase 2: corner permutation, UD-edge permutation, slice permutation.
  for (let p = 0; p < 40320; p++) {
    s.cp = permFromCode(p, 8);
    s.co = [0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k < 10; k++) {
      const d = cloneState(s);
      applyMove(d, G1_MOVES[k]);
      CPERM_MOVE[p * 10 + k] = cornerPermCode(d.cp);
    }
  }
  for (let p = 0; p < 40320; p++) {
    const perm = permFromCode(p, 8);
    for (let i = 0; i < 8; i++) s.ep[i] = perm[i];
    for (let i = 0; i < 4; i++) s.ep[8 + i] = 8 + i;
    for (let k = 0; k < 10; k++) {
      const d = cloneState(s);
      applyMove(d, G1_MOVES[k]);
      EPERM_MOVE[p * 10 + k] = udEdgePermCode(d.ep);
    }
  }
  for (let p = 0; p < 24; p++) {
    const perm = permFromCode(p, 4);
    for (let i = 0; i < 4; i++) s.ep[8 + i] = 8 + perm[i];
    for (let k = 0; k < 10; k++) {
      const d = cloneState(s);
      applyMove(d, G1_MOVES[k]);
      SPERM_MOVE[p * 10 + k] = slicePermCode(d.ep);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables, built by breadth-first search over pairs of coordinates.
// Each entry is an admissible lower bound on the moves still needed:
//   PRUNE_FS[(flip, slice)] and PRUNE_TS[(twist, slice)]: phase 1.
//   PRUNE_FT[(flip, twist)]: a third phase-1 bound; the max of the three
//   prunes much harder than either pair alone.
//   PRUNE_CP[(corner perm, slice perm)] and PRUNE_EP[(edge perm, slice
//   perm)]: phase 2.
// ---------------------------------------------------------------------------
let PRUNE_FS, PRUNE_TS, PRUNE_FT, PRUNE_CP, PRUNE_EP;

function bfsPair(nA, nB, nMoves, moveA, moveB, startA, startB) {
  const total = nA * nB;
  const dist = new Int16Array(total);
  dist.fill(-1);
  const queue = new Int32Array(total);
  dist[startA * nB + startB] = 0;
  queue[0] = startA * nB + startB;
  let head = 0, tail = 1;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / nB) | 0, b = cur % nB;
    const d = dist[cur] + 1;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const idx = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[idx] < 0) { dist[idx] = d; queue[tail++] = idx; }
    }
  }
  return dist;
}
function buildPruneTables() {
  // Solved slice index is 494 (all four slice edges home); solved twist and
  // flip are both 0.
  PRUNE_FS = bfsPair(2048, 495, 18, FLIP_MOVE, SLICE_MOVE, 0, 494);
  PRUNE_TS = bfsPair(2187, 495, 18, TWIST_MOVE, SLICE_MOVE, 0, 494);
  PRUNE_FT = bfsPair(2048, 2187, 18, FLIP_MOVE, TWIST_MOVE, 0, 0);
  PRUNE_CP = bfsPair(40320, 24, 10, CPERM_MOVE, SPERM_MOVE, 0, 0);
  PRUNE_EP = bfsPair(40320, 24, 10, EPERM_MOVE, SPERM_MOVE, 0, 0);
}

// ---------------------------------------------------------------------------
// Search. One call's working state is a SearchCtx; a view's phase-1 search
// is resumable across calls (its stack and next depth limit live in the
// ViewSearch), so a node budget can pause it mid-iteration and the next
// call picks up exactly where it stopped.
// ---------------------------------------------------------------------------
const MAX_P1 = 12; // no cube needs more than 12 moves to reach G1
const P2_NODE_CAP = 5000; // most nodes one G1 state may spend on its finish

function phase1Bound(flip, twist, slice) {
  const a = PRUNE_FS[flip * 495 + slice];
  const b = PRUNE_TS[twist * 495 + slice];
  const c = PRUNE_FT[flip * 2187 + twist];
  let h = a > b ? a : b;
  if (c > h) h = c;
  return h;
}

// Depth-first finish inside G1. Returns 'solved', 'abort' (node cap hit) or
// 'fail'. ctx.p2found holds the depth of the finish when solved.
function dfs2(cp, ep, s2, depth, limit, prevFace, ctx) {
  if (ctx.stop) return 'abort';
  if (++ctx.nodes >= ctx.budget) { ctx.stop = true; return 'abort'; }
  if (ctx.nodes - ctx.p2start >= P2_NODE_CAP) { ctx.p2abort = true; return 'abort'; }
  const a = PRUNE_CP[cp * 24 + s2], b = PRUNE_EP[ep * 24 + s2];
  const h = a > b ? a : b;
  if (h === 0) { ctx.p2found = depth; return 'solved'; }
  if (depth >= limit) return 'fail';
  if (depth + h > limit) return 'fail';
  for (let k = 0; k < 10; k++) {
    const m = G1_MOVES[k];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face === (prevFace + 3) % 6 && face < prevFace) continue;
    ctx.p2path[depth] = m;
    const r = dfs2(CPERM_MOVE[cp * 10 + k], EPERM_MOVE[ep * 10 + k],
      SPERM_MOVE[s2 * 10 + k], depth + 1, limit, face, ctx);
    if (r === 'solved') return 'solved';
    if (ctx.stop || ctx.p2abort) return 'abort';
  }
  return 'fail';
}

function recordSolution(ctx, d1, d2) {
  const total = d1 + d2;
  if (total >= ctx.bestLen) return;
  const sol = new Array(total);
  for (let i = 0; i < d1; i++) sol[i] = ctx.path1[i];
  for (let i = 0; i < d2; i++) sol[d1 + i] = ctx.p2path[i];
  ctx.best = sol;
  ctx.bestLen = total;
  ctx.maxLen = total - 1;
}

// A G1 state was reached after d1 phase-1 moves: try to finish it.
function tryFinish(ctx, viewCube, d1) {
  const c = cloneState(viewCube);
  for (let i = 0; i < d1; i++) applyMove(c, ctx.path1[i]);
  const cp = cornerPermCode(c.cp), ep = udEdgePermCode(c.ep), s2 = slicePermCode(c.ep);
  const a = PRUNE_CP[cp * 24 + s2], b = PRUNE_EP[ep * 24 + s2];
  const h2 = a > b ? a : b;
  const maxL2 = ctx.maxLen - d1;
  if (h2 > maxL2) return;
  ctx.p2start = ctx.nodes;
  ctx.p2abort = false;
  // Deepen a couple of levels past the lower bound first: the shortest
  // finish usually sits close to it. Then one attempt at the full limit.
  const deepEnd = Math.min(maxL2, h2 + 2);
  for (let L = h2; L <= deepEnd; L++) {
    ctx.p2found = -1;
    if (dfs2(cp, ep, s2, 0, L, -1, ctx) === 'solved') {
      recordSolution(ctx, d1, ctx.p2found);
      return;
    }
    if (ctx.stop || ctx.p2abort) return;
  }
  if (deepEnd < maxL2) {
    ctx.p2found = -1;
    if (dfs2(cp, ep, s2, 0, maxL2, -1, ctx) === 'solved') {
      recordSolution(ctx, d1, ctx.p2found);
    }
  }
}

// One resumable phase-1 search. A frame holds the coordinates at a node,
// the face of the move that reached it, the next move to try, and whether
// the node has been entered (counted and pruned) yet.
function advanceView(view, ctx) {
  const stack = view.frames;
  while (!ctx.stop) {
    if (stack.length === 0) {
      if (view.limit >= 0) view.nextDepth = view.limit + 1;
      if (view.nextDepth < view.floor) view.nextDepth = view.floor;
      if (view.nextDepth > MAX_P1) { view.done = true; return; }
      view.limit = view.nextDepth;
      stack.push({
        flip: view.flip0, twist: view.twist0, slice: view.slice0,
        prev: -1, next: 0, depth: 0, entered: false, move: -1,
      });
    }
    const f = stack[stack.length - 1];
    if (!f.entered) {
      f.entered = true;
      if (++ctx.nodes >= ctx.budget) { ctx.stop = true; return; }
      const h = phase1Bound(f.flip, f.twist, f.slice);
      if (h === 0) {
        for (let i = 0; i < f.depth; i++) ctx.path1[i] = stack[i + 1].move;
        tryFinish(ctx, view.cube, f.depth);
        if (ctx.stop) return;
      }
      if (f.depth >= view.limit || f.depth + h > view.limit || f.depth + h > ctx.maxLen) {
        stack.pop();
        continue;
      }
    }
    let pushed = false;
    while (f.next < 18) {
      const m = f.next++;
      const face = (m / 3) | 0;
      if (face === f.prev) continue;
      if (f.prev >= 0 && face === (f.prev + 3) % 6 && face < f.prev) continue;
      stack.push({
        flip: FLIP_MOVE[f.flip * 18 + m], twist: TWIST_MOVE[f.twist * 18 + m],
        slice: SLICE_MOVE[f.slice * 18 + m], prev: face, next: 0,
        depth: f.depth + 1, entered: false, move: m,
      });
      pushed = true;
      break;
    }
    if (!pushed) stack.pop();
  }
}

// ---------------------------------------------------------------------------
// Views: relabel the cube so another axis becomes the phase-1 (UD) axis,
// optionally on the inverse cube. A whole-cube rotation moves every sticker
// by (position, normal) -> (R(position), R(normal)) and renames its colour
// by the face its normal rotates to.
// ---------------------------------------------------------------------------
const NORMAL_OF_FACE = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceOfNormal(n) {
  for (let f = 0; f < 6; f++) {
    const v = NORMAL_OF_FACE[f];
    if (v[0] === n[0] && v[1] === n[1] && v[2] === n[2]) return f;
  }
  return -1;
}
function faceletPosition(face, row, col) {
  if (face === 0) return [col - 1, 1, row - 1];
  if (face === 1) return [1, 1 - row, 1 - col];
  if (face === 2) return [col - 1, 1 - row, 1];
  if (face === 3) return [col - 1, -1, 1 - row];
  if (face === 4) return [-1, 1 - row, col - 1];
  return [1 - col, 1 - row, -1];
}
function faceletIndexAt(p, n) {
  const f = faceOfNormal(n);
  let row, col;
  const x = p[0], y = p[1], z = p[2];
  if (f === 0) { row = z + 1; col = x + 1; }
  else if (f === 1) { row = 1 - y; col = 1 - z; }
  else if (f === 2) { row = 1 - y; col = x + 1; }
  else if (f === 3) { row = 1 - z; col = x + 1; }
  else if (f === 4) { row = 1 - y; col = z + 1; }
  else { row = 1 - y; col = 1 - x; }
  return f * 9 + row * 3 + col;
}
// Rotations: Rz(+90) makes old R the new U; Rx(-90) makes old F the new U.
const ROTATE = [
  (v) => [v[0], v[1], v[2]],
  (v) => [-v[1], v[0], v[2]],
  (v) => [v[0], v[2], -v[1]],
];
const ROTATE_BACK = [
  (v) => [v[0], v[1], v[2]],
  (v) => [v[1], -v[0], v[2]],
  (v) => [v[0], -v[2], v[1]],
];
function relabelFacelets(text, rot) {
  const rename = new Array(6);
  for (let f = 0; f < 6; f++) rename[f] = faceOfNormal(rot(NORMAL_OF_FACE[f]));
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const face = (i / 9) | 0, rc = i % 9, row = (rc / 3) | 0, col = rc % 3;
    const p = faceletPosition(face, row, col);
    const n = NORMAL_OF_FACE[face];
    out[faceletIndexAt(rot(p), rot(n))] = FACES[rename[FACES.indexOf(text[i])]];
  }
  return out.join('');
}
// Map a move list from relabelled coordinates back to the original cube:
// a move about relabelled face f' is a move about the original face whose
// normal rotates to f', same power.
function unmapMoveList(moves, invRot) {
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) faceMap[f] = faceOfNormal(invRot(NORMAL_OF_FACE[f]));
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}

// ---------------------------------------------------------------------------
// Driver: one cube across its six views, as a resumable job. Stage 1 gives
// every view a first slice; stage 2 spends the pool on the worst cubes,
// one focused chunk per live view at a time, always hunting for a solution
// shorter than the best so far. All budgets are node counts, never the
// clock, so both graded executions write identical files.
// ---------------------------------------------------------------------------
const FIRST_SLICE = 250000;
const POOL_NODES = 100000000;
const CHUNK_NODES = 4000000;
// Calibrated 2026-12-06 on the practice set: the 65M pool scored 698,131
// in 11.2 s per execution (19% of the 60 s wall), with every view still
// live when the pool ran out, so the pool grows to 100M — about 15 s here,
// still inside a third of the wall, with room for a harder final set and
// a slower sandbox.

function makeJob(cube) {
  const views = [];
  for (let axis = 0; axis < 3; axis++) {
    for (const inv of [false, true]) {
      const base = inv ? invertState(cube) : cube;
      const text = relabelFacelets(stateToFacelets(base), ROTATE[axis]);
      const relabelled = stateFromFacelets(text);
      if (relabelled === null) {
        views.push({ broken: true, done: true, frames: [], nextDepth: 0, limit: -1 });
        continue;
      }
      const flip0 = flipCode(relabelled.eo), twist0 = twistCode(relabelled.co), slice0 = sliceCode(relabelled.ep);
      views.push({
        cube: relabelled, inv, axis, flip0, twist0, slice0,
        floor: phase1Bound(flip0, twist0, slice0),
        nextDepth: 0, limit: -1, frames: [], done: false,
      });
    }
  }
  return {
    cube, views,
    viewBest: [null, null, null, null, null, null],
    best: null, spent: 0, nextView: 0,
  };
}

// Run one advance call on a view and fold the result into the job.
function runView(job, i, maxLen, budget) {
  const view = job.views[i];
  if (view.done || view.broken) return;
  const ctx = {
    nodes: 0, budget, stop: false,
    bestLen: 99, best: null, maxLen,
    path1: new Array(32), p2path: new Array(32),
    p2found: -1, p2abort: false, p2start: 0,
  };
  advanceView(view, ctx);
  job.spent += ctx.nodes;
  if (ctx.best !== null) {
    let mapped = unmapMoveList(ctx.best, ROTATE_BACK[view.axis]);
    if (view.inv) mapped = invertMoveList(mapped);
    // Verify before trusting it: replay on the original cube.
    const check = cloneState(job.cube);
    applyMoves(check, mapped);
    if (!stateSolved(check)) {
      console.error('view solution does not solve the cube, discarding');
      return;
    }
    job.viewBest[i] = mapped;
    if (job.best === null || mapped.length < job.best.length) job.best = mapped;
  }
}
function liveViews(job) {
  const out = [];
  for (let i = 0; i < 6; i++) {
    const v = job.views[i];
    if (!v.done && !v.broken) out.push(i);
  }
  return out;
}

function solveAll(cubes) {
  const jobs = cubes.map((cube) => makeJob(cube));
  // Stage 1: a first slice for every view of every cube.
  for (const job of jobs) {
    for (let i = 0; i < 6; i++) runView(job, i, 22, FIRST_SLICE);
  }
  let spent = jobs.reduce((s, j) => s + j.spent, 0);
  const total = spent + POOL_NODES;
  // Stage 2: aim the pool at the longest solutions, one focused chunk
  // per live view, round-robin within each cube.
  while (spent < total) {
    const order = jobs
      .filter((j) => liveViews(j).length > 0)
      .sort((a, b) => (b.best === null ? 99 : b.best.length) - (a.best === null ? 99 : a.best.length));
    if (order.length === 0) break;
    let progressed = false;
    for (const job of order) {
      if (spent >= total) break;
      const live = liveViews(job);
      if (live.length === 0) continue;
      const i = live[job.nextView % live.length];
      job.nextView++;
      const before = job.spent;
      runView(job, i, job.best === null ? 22 : job.best.length - 1, Math.min(CHUNK_NODES, total - spent));
      spent += job.spent - before;
      progressed = true;
    }
    if (!progressed) break;
  }
  // Fallback: a cube with no solution at all gets a wider bound.
  for (const job of jobs) {
    if (job.best !== null) continue;
    for (const v of job.views) { v.nextDepth = 0; v.limit = -1; v.frames = []; v.done = false; }
    for (const maxLen of [26, 30]) {
      for (let i = 0; i < 6 && job.best === null; i++) {
        runView(job, i, maxLen, 400000);
      }
      if (job.best !== null) break;
    }
  }
  return jobs;
}

// ---------------------------------------------------------------------------
// Main: read /input (or $MAKEFUN_INPUT_DIR), write /output (or
// $MAKEFUN_OUTPUT_DIR). The whole set shares one deterministic node budget.
// ---------------------------------------------------------------------------
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildMoveTables();
  buildPruneTables();
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (const id of ids) {
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = stateFromFacelets(text);
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    cubes.push({ id, cube });
  }
  const jobs = solveAll(cubes.map((c) => c.cube));
  for (let k = 0; k < cubes.length; k++) {
    const { id, cube } = cubes[k];
    const moves = jobs[k].best;
    if (moves === null) throw new Error(`no solution found for ${id}`);
    const check = cloneState(cube);
    applyMoves(check, moves);
    if (!stateSolved(check)) throw new Error(`solution for ${id} does not solve the cube`);
    mkdirSync(join(O, id), { recursive: true });
    const path = join(O, id, 'solution.txt');
    writeFileSync(path, moves.map(moveName).join(' ') + '\n');
    chmodSync(path, 0o644);
  }
}
main();
