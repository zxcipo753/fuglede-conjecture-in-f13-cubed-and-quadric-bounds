// Independent exhaustive verification of the two-direction quotient grid (p=13, k=3). Run with: node verify_f13_quotient_grid.js.
'use strict';
const assert = require('assert').strict;
const field = Array.from({length: 13}, (_, i) => i);
const powers = field.map(x => Array.from({length: 8}, (_, j) => x ** j % 13));
const mod = x => (x % 13 + 13) % 13;
const bitCount = mask => mask ? (mask & 1) + bitCount(mask >>> 1) : 0;
const maskOf = xs => xs.reduce((mask, x) => mask | (1 << x), 0);
const indices = (mask, n) => field.slice(0, n).filter(x => mask & (1 << x));

function affineRepresentatives(h) {
  const seen = new Set();
  const reps = [];
  for (let mask = 0; mask < (1 << 13); ++mask) {
    if (bitCount(mask) !== h || seen.has(mask)) continue;
    const points = indices(mask, 13);
    reps.push(points);
    for (let scale = 1; scale <= 12; ++scale) {
      for (const shift of field) {
        seen.add(maskOf(points.map(x => (scale * x + shift) % 13)));
      }
    }
  }
  return reps;
}

// Store every graph or bijection consecutively, with one byte per row. A graph
// row contains a mask of three column indices. A bijection row contains one index.
function records(h, graph, expectedCount) {
  const n = graph ? h : 13-h;
  const target = graph ? 3 : 1;
  const output = new Uint8Array(expectedCount * n);
  const rows = new Uint8Array(n);
  const columnCounts = new Uint8Array(n);
  const choices = graph
    ? Array.from({length: 1 << n}, (_, m) => m).filter(m => bitCount(m) === 3)
    : field.slice(0, n);
  const columnsByChoice = choices.map(c => graph ? indices(c, n) : [c]);
  let offset = 0;

  function visit(row) {
    if (row === n) {
      output.set(rows, offset);
      offset += n;
      return;
    }
    for (let i = 0; i < choices.length; ++i) {
      const columns = columnsByChoice[i];
      if (columns.some(c => columnCounts[c] >= target)) continue;
      for (const c of columns) ++columnCounts[c];
      rows[row] = choices[i];
      const rowsLeft = n-row-1;
      if (!graph || columnCounts.every(count => count + rowsLeft >= target)) visit(row+1);
      for (const c of columns) --columnCounts[c];
    }
  }
  visit(0);
  assert.equal(offset, output.length);
  return output;
}

const joinMoments = [[1,1], [2,1], [1,2], [3,1], [2,2]];
function rowContributions(rows, cols, graph) {
  const stride = graph ? 1 << cols.length : cols.length;
  const lo = new Int32Array(rows.length * stride);
  const hi = new Int32Array(rows.length * stride);
  const signedWeight = graph ? 1 : -3;
  for (let i = 0; i < rows.length; ++i) {
    for (let choice = 0; choice < stride; ++choice) {
      const values = graph ? indices(choice, cols.length).map(j => cols[j]) : [cols[choice]];
      const moments = joinMoments.map(([a, b]) => {
        const columnSum = values.reduce((sum, z) => sum + powers[z][b], 0);
        return mod(signedWeight * powers[rows[i]][a] * columnSum);
      });
      const index = i * stride + choice;
      lo[index] = moments[0] + 128 * moments[1] + 16384 * moments[2];
      hi[index] = moments[3] + 128 * moments[4];
    }
  }
  return {lo, hi, stride, n: rows.length};
}

function lookupKey(data, offset, table) {
  let lo = 0, hi = 0;
  for (let i = 0; i < table.n; ++i) {
    const index = i * table.stride + data[offset+i];
    lo += table.lo[index];
    hi += table.hi[index];
  }
  // Each base-128 digit sums at most ten residues, hence cannot carry. Reduce
  // the five digits mod 13 and use their base-13 representation as the join key.
  return ((lo & 127) % 13) + 13 * (((lo >> 7) & 127) % 13) + 169 * ((lo >> 14) % 13)
    + 2197 * ((hi & 127) % 13) + 28561 * ((hi >> 7) % 13);
}

function rank(rows) {
  const matrix = rows.map(row => row.map(mod));
  let pivot = 0;
  for (let col = 0; col < matrix[0].length && pivot < matrix.length; ++col) {
    const found = matrix.findIndex((row, i) => i >= pivot && row[col] !== 0);
    if (found < 0) continue;
    [matrix[found], matrix[pivot]] = [matrix[pivot], matrix[found]];
    const inv = field.find(x => x * matrix[pivot][col] % 13 === 1);
    for (let i = pivot+1; i < matrix.length; ++i) {
      const factor = matrix[i][col] * inv % 13;
      for (let j = col; j < matrix[i].length; ++j) {
        matrix[i][j] = mod(matrix[i][j] - factor * matrix[pivot][j]);
      }
    }
    ++pivot;
  }
  return pivot;
}

function check(R, C, heavyRows, heavyCols, graph, perm, totals) {
  const cells = [];
  for (let i = 0; i < R.length; ++i) {
    for (const j of indices(graph[i], C.length)) cells.push([R[i], C[j], 1]);
  }
  for (let i = 0; i < heavyRows.length; ++i) cells.push([heavyRows[i], heavyCols[perm[i]], 3]);

  function vanishes(grade) {
    for (let i = 0; i <= grade; ++i) {
      const sum = cells.reduce((s, [t,z,m]) => s + m * powers[t][i] * powers[z][grade-i], 0);
      if (sum % 13 !== 0) return false;
    }
    return true;
  }
  for (let d = 0; d < 6; ++d) if (!vanishes(d)) return;
  ++totals.d6;
  if (vanishes(6)) ++totals.d7;

  for (let slope = 1; slope <= 12; ++slope) {
    const counts = Array(13).fill(0);
    for (const [t,z,m] of cells) counts[(t + slope*z) % 13] += m;
    if (Math.max(...counts) > 13) return;
  }
  ++totals.capped;

  // The heavy unknown already SUMS the three heights, so its coefficient is
  // counted once. Each light cell contributes separately to its row's height.
  const equations = [field.map(t => Number(t === R[0]))];
  for (let i = 0; i <= 4; ++i) {
    for (let j = 0; i+j <= 4; ++j) {
      const row = Array(13).fill(0);
      for (const [t,z] of cells) row[t] += powers[t][i] * powers[z][j];
      equations.push(row);
    }
  }
  const shear = field.map(t => mod((R.includes(t) ? 1 : 3) * (t-R[0])));
  assert(shear.some(x => x !== 0));
  assert(equations.every(row => row.reduce((sum, x, i) => sum + x*shear[i], 0) % 13 === 0));
  const nullity = 13-rank(equations);
  totals.nullities[nullity] = (totals.nullities[nullity] || 0)+1;
}

let totalRecords = 0;
const sizes = [[3,1,3628800], [4,24,362880], [5,2040,40320], [6,297200,5040]];
for (const [h, graphCount, permCount] of sizes) {
  const reps = affineRepresentatives(h);
  const graphs = records(h, true, graphCount);
  const permutations = records(h, false, permCount);
  const totals = {d6: 0, d7: 0, capped: 0, nullities: {}};
  for (const R of reps) {
    for (const C of reps) {
      const heavyRows = field.filter(t => !R.includes(t));
      const heavyCols = field.filter(z => !C.includes(z));
      const graphList = {data: graphs, table: rowContributions(R, C, true)};
      const permList = {data: permutations, table: rowContributions(heavyRows, heavyCols, false)};
      const storeGraphs = graphCount <= permCount;
      const [small, large] = storeGraphs ? [graphList, permList] : [permList, graphList];
      const lookup = new Map();
      for (let i = 0; i < small.data.length; i += small.table.n) {
        const key = lookupKey(small.data, i, small.table);
        if (!lookup.has(key)) lookup.set(key, []);
        lookup.get(key).push(i);
      }
      for (let j = 0; j < large.data.length; j += large.table.n) {
        const hits = lookup.get(lookupKey(large.data, j, large.table));
        if (!hits) continue;
        for (const i of hits) {
          const graphIndex = storeGraphs ? i : j;
          const permIndex = storeGraphs ? j : i;
          const graph = graphs.subarray(graphIndex, graphIndex+h);
          const perm = permutations.subarray(permIndex, permIndex+13-h);
          check(R, C, heavyRows, heavyCols, graph, perm, totals);
        }
      }
    }
  }
  totalRecords += reps.length**2 * (graphCount + permCount);
  console.log({h, reps: reps.length, graphCount, permCount, ...totals});
  assert.equal(totals.d7, 0);
  assert.equal(totals.d6, h === 6 ? 202 : 0);
  assert.equal(totals.capped, h === 6 ? 41 : 0);
  if (h === 6) assert.deepEqual(totals.nullities, {1: 41});
}
console.log({totalRecords});
assert.equal(totalRecords, 113916545);
