"use strict";

// Minimum integer sum of the least residues of a polynomial of exact degree d.
// Input translation removes degree d-1. Input dilation normalizes the leading
// coefficient modulo dth powers. The constant coefficient is varied separately.
function minimumRangeSum(p, d) {
  function power(x, j) {
    let value = 1;
    for (let i = 0; i < j; i++) value = value * x % p;
    return value;
  }

  const powers = Array.from({length: d + 1}, (_, j) =>
    Uint16Array.from({length: p}, (_, x) => power(x, j)));
  const covered = new Set();
  const histogram = new Uint16Array(p);
  let best = p * p;
  let cases = 0;

  function search(values, j) {
    if (j <= 0) {
      histogram.fill(0);
      let sum = 0;
      for (let x = 0; x < p; x++) {
        histogram[values[x]]++;
        sum += values[x];
      }
      for (let c = 0; c < p; c++) {
        if (sum < best) best = sum;
        sum += p * (1 - histogram[p - 1 - c]);
      }
      cases++;
      return;
    }
    const step = powers[j];
    for (let a = 0; a < p; a++) {
      search(values, j - 1);
      for (let x = 0; x < p; x++) {
        const next = values[x] + step[x];
        values[x] = next >= p ? next - p : next;
      }
    }
    // After p increments the caller's input is restored.
  }

  for (let lead = 1; lead < p; lead++) {
    if (covered.has(lead)) continue;
    for (let b = 1; b < p; b++) covered.add(lead * powers[d][b] % p);
    search(Uint16Array.from(powers[d], value => lead * value % p), d - 2);
  }
  return {p, degree: d, representatives: cases, minimum: best};
}

const expected = {
  19: [null, 171, 133, 95],
  23: [null, 253, 184, 161, 115],
  29: [null, 406, 319, 290, 232, 203, 174],
  31: [null, 465, 372, 310, 279, 186, 186, 186],
};

for (const [p, maxDegree] of [[19, 3], [23, 4], [29, 6], [31, 7]]) {
  for (let degree = 1; degree <= maxDegree; degree++) {
    const res = minimumRangeSum(p, degree);
    process.stdout.write(JSON.stringify(res) + "\n");
    if (res.minimum !== expected[p][degree] || res.minimum <= 4 * p) {
      throw new Error(`Mismatch at p=${p}, d=${degree}: got ${res.minimum}`);
    }
  }
}
