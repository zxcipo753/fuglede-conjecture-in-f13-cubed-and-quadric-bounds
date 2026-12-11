# Fuglede's Conjecture in $\mathbb{F}_{13}^3$, Square-Root Bounds on Affine Quadrics, and Moment Degrees over Prime Fields

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`) and Peiwei Wu  
**DOI:** [10.5281/zenodo.25087464](https://doi.org/10.5281/zenodo.25087464)  
**Date:** December 11, 2026

## Overview

This repository contains the manuscript and complete standalone verification programs for four main theorems on Fuglede's spectral-set conjecture over prime fields:

1. **Theorem 1 (Complete self-contained resolution of Fuglede's conjecture in $\mathbb{F}_{13}^3$):** A nonempty subset of $\mathbb{F}_{13}^3$ tiles by translation if and only if it is spectral. Equivalently, no spectral pair of size $13k$ ($2 \le k \le 12$) exists in $\mathbb{F}_{13}^3$. Every boundary case and every intermediate cardinality $k \in \{2, \dots, 12\}$ is proved in full inside the manuscript with zero external unrefereed dependencies.
2. **Theorem 2 (Universal all-prime moment-degree lower bound $d_X, d_Y \ge 2k$ for $k \in \{2, 3, 4\}$):** Over every odd prime field $\mathbb{F}_p$ with $k < p$, every nonzero homogeneous ternary form vanishing on the chord directions of either member of a spectral pair of size $kp$ has degree at least $2k$. In particular, at $p = 17$ (to our knowledge as of December 2026, the smallest remaining open prime in $\mathbb{F}_p^3$), odd multipliers $3, 5, 7, 11$ are excluded by quadratic nonresiduosity and size $68$ satisfies $d_X, d_Y \ge 8$ analytically.
3. **Theorem 3 (All-prime square-root bound on all affine quadrics):** For every odd prime $p$, every intermediate-size spectral subset $S$ contained in an affine quadric $\mathcal{Q} \subset \mathbb{F}_p^3$ satisfies $|S| < 20 p^{3/2}$ (so $|S|/p^2 \to 0$). On the secant-at-infinity smooth elliptic quadric $z^2 - xy = \delta$, the proof combines an $\mathbb{F}_{p^2}$ product identity, a character-sum operator-norm edge bound, a $\mathrm{PGL}_2(\mathbb{F}_p)$ involution-pair reflection estimate, weighted plane-section interpolation, and a separate half-density endpoint exclusion for $p \ge 173$, alongside exact small-prime Laguerre clique certificates at $p = 11$ and $p = 13$.
4. **Theorem 4 (Smith–apolarity Hilbert inequality, lifting-kernel duality, and group-algebra characterization):** In arbitrary dimension $d \ge 1$ and for every odd prime $p$, we relate the $\pi$-adic Smith filtration of the character matrix to affine Hilbert functions ($\dim I_t(X) + \dim I_t(Y) \ge \binom{t+3}{3} - \lfloor kp/2 \rfloor$ in $\mathbb{F}_p^3$ for $0 \le t \le (p-3)/2$), establish exact same-side duality $C_t^X = K_{e-t}^X = (K_{t+1}^X)^\perp$ and canonical cross-side graded quotient isomorphisms $K_i^X / K_{i+1}^X \simeq K_{e-i}^Y / K_{e-i+1}^Y$, prove the modulo-$p$ group-algebra equivalence $MM^* = k(T-1)^{p-1}(\mathbf{J} - I)$, and provide explicit coordinatewise lower-set and four-dimensional obstructions.

## Repository Contents

- `fuglede_f13_and_quadric_bounds.pdf` — Compiled 36-page preprint.
- `manuscript/fuglede_f13_and_quadric_bounds.tex` — Complete LaTeX source (builds cleanly with `tectonic`).
- `verify_f13_complete.py` — Master pure standard-library Python 3.8+ exact verifier (10 check groups covering all $k \in \{2,\dots,12\}$ at $p=13$, Laguerre certificates at $p=11,13$, all-prime numerical/group checks, $p=7$ four-dimensional Smith calculation, and AST hygiene check; zero `assert` statements, zero `float` literals/calls).
- `verify_allprime_k4_profiles.c` — Independent C verifier (falling-factorial basis and threshold shift) certifying all 20 finite univariate residue-sum minima at $p \in \{19, 23, 29, 31\}$ for Theorem 2.
- `verify_allprime_k4_profiles.js` — Independent Node.js verifier (monomial basis and positive-shift histogram recurrence) reproducing the same 20 minima.
- `verify_f13_quotient_grid.c` — Independent C verifier (lossless 64-bit base-13 packing over unordered representative pairs with $h=3$ meet-in-the-middle split) reproducing the exact quotient-grid totals (`202` degree-6 matches, `0` degree-7 matches).
- `verify_f13_quotient_grid.js` — Independent Node.js verifier over all $113{,}916{,}545$ ordered input records ($302{,}270{,}734{,}080$ candidate pairs), independently verifying `202` degree-6 matches, `0` degree-7 matches, `41` plane-cap-valid projections, and exact height-lift nullity `1` (rank `12`) in all `41` cases.
- `CITATION.cff`, `.zenodo.json`, `SHA256SUMS.txt` — Citation and release integrity metadata.

## Reproducibility

All five standalone verification programs self-verify their target outputs and exit with status `0` only upon complete agreement:

```bash
# 1. Master pure-stdlib Python verifier (dual-mode byte-identical check)
python3 -W error -I -B verify_f13_complete.py > out1.txt
python3 -O -W error -I -B verify_f13_complete.py > out2.txt
diff -u out1.txt out2.txt

# 2. Independent C & Node.js verifiers for the 20 finite k=4 univariate minima (p = 19, 23, 29, 31)
clang -O3 -Wall -Wextra -Werror verify_allprime_k4_profiles.c -o verify_allprime_k4_profiles && ./verify_allprime_k4_profiles
node verify_allprime_k4_profiles.js

# 3. Independent C & Node.js verifiers for the k=3 two-direction quotient grid (h = 3, 4, 5, 6)
clang -O3 -Wall -Wextra -Werror verify_f13_quotient_grid.c -o verify_f13_quotient_grid && ./verify_f13_quotient_grid
node verify_f13_quotient_grid.js

# 4. Rebuild PDF from LaTeX source
tectonic --outdir . manuscript/fuglede_f13_and_quadric_bounds.tex
```

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

This work is licensed under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/).
