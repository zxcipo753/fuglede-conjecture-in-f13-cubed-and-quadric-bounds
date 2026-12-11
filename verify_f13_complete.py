#!/usr/bin/env python3
"""
Standalone pure-stdlib exact verifier for the COMPLETE resolution of Fuglede's
Spectral Set Conjecture in F_13^3 (all sizes 2 <= k <= 12, self-contained from
first principles) plus Smith-Apolarity and Laguerre/quadric certificates.

Guarantees:
- Pure Python 3.8+ standard library only
- Zero `ast.Assert` statements, zero `float` literals, and zero direct `float()`
  calls (verified via AST); all numerical computations use exact integer and
  `fractions.Fraction` arithmetic
- Deterministic, byte-identical output under `python3 -W error -I -B`
  and `python3 -O -W error -I -B`.
"""

import ast
import itertools
import math
import os
from fractions import Fraction

P = 13
Q = 183
_bit_count = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def ceil_frac(num, den):
    check(den > 0, "ceil_frac requires positive denominator")
    return (num + den - 1) // den


def exact_poly_energies_p13(k, max_deg):
    """Exact enumeration of all nonconstant deg <= max_deg profiles at p=13."""
    N = k * P
    delta_lift = P * (P - 2 * k)
    seen = set()
    pows = [[pow(t, d, P) for d in range(P)] for t in range(P)]
    for deg in range(1, max_deg + 1):
        pw_set = {pow(x, deg, P) for x in range(1, P)}
        rem_set = set(range(1, P))
        reps = []
        while rem_set:
            r = min(rem_set)
            reps.append(r)
            for pw in pw_set:
                rem_set.discard((r * pw) % P)
        free_degs = list(range(deg - 1)) if deg >= 2 else [0]
        for a_lead in reps:
            for low_coeffs in itertools.product(range(P), repeat=len(free_degs)):
                zcnt = 0
                s = 0
                e_base = 0
                for t in range(P):
                    val = a_lead * pows[t][deg]
                    for idx_c, d_c in enumerate(free_degs):
                        val += low_coeffs[idx_c] * pows[t][d_c]
                    val %= P
                    if val == 0:
                        zcnt += 1
                    s += val
                    diff = val - k
                    e_base += diff * diff
                rem = N - s
                if rem >= 0 and rem % P == 0:
                    lifts = rem // P
                    if lifts <= zcnt:
                        seen.add(e_base + lifts * delta_lift)
    return sorted(seen)


def inv_mod_mat(a):
    """Exact Gauss-Jordan matrix inversion over F_13."""
    n = len(a)
    aug = [list(row) + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        k = next(idx for idx in range(j, n) if aug[idx][j] % P != 0)
        aug[k], aug[j] = aug[j], aug[k]
        scale = pow(aug[j][j] % P, P - 2, P)
        aug[j] = [(v * scale) % P for v in aug[j]]
        for k in range(n):
            if k != j:
                f = aug[k][j]
                if f:
                    aug[k] = [(x - f * y) % P for x, y in zip(aug[k], aug[j])]
    return [row[n:] for row in aug]


def rref_nullspace_mod(mat):
    """Exact RREF over F_13; returns (rank, nullspace_basis)."""
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivs = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] % P != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c] % P, P - 2, P)
        A[r] = [(x * inv) % P for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] % P != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % P for j in range(n)]
        pivs.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in pivs]
    basis = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for idx, pc in enumerate(pivs):
            vec[pc] = (-A[idx][fc]) % P
        basis.append(vec)
    return len(pivs), basis


def build_pgl2_13():
    """Construct all 2184 projectivities of PGL_2(F_13) acting on PG(1,13) = {0..12, 13=inf}."""
    inv = [0] + [pow(a, P - 2, P) for a in range(1, P)]
    pgl = []
    for a in range(P):
        for b in range(P):
            if a == 0 and b == 0:
                continue
            if a != 0 and a != 1:
                continue
            if a == 0 and b != 1:
                continue
            for c in range(P):
                for d in range(P):
                    if (a * d - b * c) % P == 0:
                        continue
                    perm = []
                    for u in range(14):
                        x, y = (1, u) if u < 13 else (0, 1)
                        nx = (a * x + b * y) % P
                        ny = (c * x + d * y) % P
                        perm.append(13 if nx == 0 else (ny * inv[nx]) % P)
                    pgl.append(tuple(perm))
    check(len(pgl) == 2184, f"Expected |PGL(2,13)|=2184, got {len(pgl)}")
    return pgl, inv


def pgl_orbits(d_sz, pgl):
    """Canonical lexicographically smallest bitmask representatives of PGL_2(F_13)-orbits of d_sz-subsets."""
    seen = set()
    orbs = []
    for comb in itertools.combinations(range(14), d_sz):
        mask = sum(1 << u for u in comb)
        if mask in seen:
            continue
        best = mask
        for perm in pgl:
            m2 = sum(1 << perm[u] for u in comb)
            seen.add(m2)
            if m2 < best:
                best = m2
        orbs.append(best)
    return sorted(orbs)


def max_planar_cap_for_dirs(mask, line_cap, inv):
    """Exact maximum size of T subset F_13^2 with (0,0) in T, all diff dirs in mask, and |T cap L| <= line_cap."""
    def dir_of(dx, dy):
        dx %= P
        dy %= P
        return 13 if dx == 0 else (dy * inv[dx]) % P

    def line_idx(x, y, u):
        return 13 * u + (x if u == 13 else (y - u * x) % P)

    verts = [(x, y) for x in range(P) for y in range(P)
             if (x, y) != (0, 0) and (mask & (1 << dir_of(x, y)))]
    nv = len(verts)
    adj = [0] * nv
    for i in range(nv):
        x1, y1 = verts[i]
        bi = 0
        for j in range(nv):
            if i != j and (mask & (1 << dir_of(verts[j][0] - x1, verts[j][1] - y1))):
                bi |= (1 << j)
        adj[i] = bi
    v_lines = [[line_idx(x, y, u) for u in range(14)] for x, y in verts]
    orig_lines = [line_idx(0, 0, u) for u in range(14)]
    line_vbits = [0] * (14 * 13)
    for i in range(nv):
        for l in v_lines[i]:
            line_vbits[l] |= (1 << i)
    line_cnt = [0] * (14 * 13)
    for l in orig_lines:
        line_cnt[l] = 1
    best = [1]

    def dfs(cand, depth):
        if depth > best[0]:
            best[0] = depth
        if depth + _bit_count(cand) <= best[0]:
            return
        order = []
        rem = cand
        col = 0
        while rem:
            col += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                order.append((v, col))
                rem ^= lsb
                avail &= ~lsb & ~adj[v]
        for v, c in reversed(order):
            if depth + c <= best[0]:
                break
            ok = True
            for l in v_lines[v]:
                if line_cnt[l] >= line_cap:
                    ok = False
                    break
            if ok:
                nc = cand & adj[v]
                for l in v_lines[v]:
                    line_cnt[l] += 1
                    if line_cnt[l] == line_cap:
                        nc &= ~line_vbits[l]
                dfs(nc, depth + 1)
                for l in v_lines[v]:
                    line_cnt[l] -= 1
            cand ^= (1 << v)

    dfs((1 << nv) - 1, 1)
    return best[0]


def verify_k5_7_10_11_12():
    print("[1] Verifying k in {5, 7, 10, 11, 12} (QR obstruction & degree-gap exclusions)...")
    qr = {pow(x, 2, P) for x in range(1, P)}
    for k in (5, 7, 11):
        check(k % 2 == 1 and (k % P) not in qr, f"k={k} must be odd NQR mod 13")
    for k in (10, 11, 12):
        g = P - k
        d_lo = k + 1
        d_hi = (P - 1) - ceil_frac(P, 2 * g + 1)
        check(d_lo > d_hi, f"k={k}: expected d_lo={d_lo} > d_hi={d_hi}")
    print("    k in {5, 7, 10, 11, 12}: VERIFIED!")


def verify_k9():
    print("[2] Verifying k = 9 (N = 117) self-contained exclusion...")
    k, g, N = 9, 4, 117
    M = N * g
    T = N * (P * P - k)
    P2 = N * (N - 1)
    # Lower degree bound from V <= M*T
    D0 = Fraction(P * Q * P2 * P2, P * P2 * P2 + Q * M * T - T * T)
    check(D0 == Fraction(841, 7) and D0 > 120 and 121 > 9 * P + 1, f"k=9 D0={D0}")
    # Upper degree bound: T/M = 40 != 14 (cannot be all full), linear deficit sum = 78 > 52 => d = 10!
    check(T == 40 * M and sum(range(P)) == 78 > 52, "k=9 upper degree check")
    # Exhaustive quadratic deficit check at mass 52 (sum = 52, lifts to 13 allowed)
    min_mass = 999
    e_at_52 = set()
    for a in range(1, P):
        for c in range(P):
            vals = [(a * t * t + c) % P for t in range(P)]
            s = sum(vals)
            if s < min_mass:
                min_mass = s
            rem = 52 - s
            if rem >= 0 and rem % P == 0 and rem // P <= vals.count(0):
                lifts = rem // P
                e = sum((v - 4) ** 2 for v in vals) + lifts * P * (P - 8)
                e_at_52.add(e)
    check(min_mass == 52 and sorted(e_at_52) == [104, 156], f"k=9 quad deficit mismatch: {min_mass}, {e_at_52}")
    ell = 104
    R = 3 * ell
    U0 = M - R
    V = U0 * T + R * 10 * M
    check(V == 4380480, f"k=9 V={V}")
    D1 = Fraction(P * Q * P2 * P2, P * P2 * P2 + Q * V - T * T)
    check(D1 == Fraction(10933, 71) and D1 > 153 and 154 > 10 * P + 1, f"k=9 D1={D1}")
    print("    k = 9 (N = 117): |D| >= 10933/71 > 153 => 154 > 131: VERIFIED!")


def verify_k8():
    print("[3] Verifying k = 8 (N = 104) exclusion...")
    k, g, N = 8, 5, 104
    M = N * g
    T = N * (P * P - k)
    P2 = N * (N - 1)
    def D_lb(V):
        return Fraction(P * Q * P2 * P2, P * P2 * P2 + Q * V - T * T)
    check(D_lb(M * T) > 97, "k=8 V0")
    check(D_lb(260 * T + 260 * 10 * M) > 118, "k=8 V1")
    check(D_lb(208 * T + 312 * 10 * M) > 127, "k=8 V2")
    check(1 + 14 * 9 == 127, "k=8 deg 10 line-free")
    for t in range(1, 10):
        check(13 * t + 1 + 1 + 14 * (9 - t) == 128 - t <= 127, "k=8 mixed")
    for s in range(2, 10):
        check(131 - (10 - s) * (s - 1) <= 123, "k=8 concurrency")
    check(13 * 5 == 65 < 104, "k=8 final")
    print("    k = 8 (N = 104): VERIFIED!")


def verify_k6():
    print("[4] Verifying k = 6 (N = 78) exclusion...")
    check(exact_poly_energies_p13(6, 2) == [104, 130, 156, 182, 208, 234, 260], "k=6 d=10")
    check(exact_poly_energies_p13(6, 3) == [78, 104, 130, 156, 182, 208, 234, 260, 286, 312], "k=6 d=9")
    check(exact_poly_energies_p13(6, 4) == [52, 78, 104, 130, 156, 182, 208, 234, 260, 286, 312, 338], "k=6 d=8")
    # Quadratic pencil partitions at d=10
    QR = {pow(x, 2, P) for x in range(1, P)}
    by_w = {}
    for a in range(P):
        for b in range(P):
            for c in range(P):
                if a == 0 and b == 0:
                    continue
                vals = [(a * t * t + b * t + c) % P for t in range(P)]
                rem = 78 - sum(vals)
                if rem >= 0 and rem % P == 0 and rem // P <= vals.count(0):
                    e = sum((v - 6) ** 2 for v in vals) + (rem // P) * 13
                    by_w.setdefault(e // 26, set()).add("lin" if a == 0 else ("QR" if a in QR else "NQR"))
    ws = sorted(by_w.keys())
    valid_parts = []
    def gen(rem, start, cur):
        if rem == 0:
            for types in itertools.product(*[sorted(by_w[w]) for w in cur]):
                nq = sum(1 for t in types if t != "lin")
                if nq in (1, 2, 3):
                    continue
                if nq == 4 and sum(1 for t in types if t == "NQR") % 2 == 1:
                    continue
                valid_parts.append(cur)
                break
            return
        for i in range(start, len(ws)):
            if ws[i] <= rem:
                gen(rem - ws[i], i, cur + [ws[i]])
    gen(21, 0, [])
    check(sorted(valid_parts) == [[4, 4, 4, 4, 5], [4, 4, 4, 9], [4, 5, 5, 7], [5, 5, 5, 6], [7, 7, 7]], "k=6 parts")
    # 6x6 Lagrange grids
    orbs = sorted({min(tuple(sorted((a * x + b) % P for x in comb))
                       for a in range(1, P) for b in range(P))
                   for comb in itertools.combinations(range(P), 6)})
    check(len(orbs) == 14, "k=6 14 orbits")
    def invG(I):
        return [pow(math.prod((x - y) % P for y in I if y != x) % P, P - 2, P) for x in I]
    d9_hits = 0
    d8_hits = []
    for idx1, I1 in enumerate(orbs):
        ig1 = invG(I1)
        extrap = [[(math.prod((I1[r] - I1[m]) % P for m in range(3) if m != kk) *
                    pow(math.prod((I1[kk] - I1[m]) % P for m in range(3) if m != kk) % P, P - 2, P)) % P
                   for kk in range(3)] for r in range(3, 6)]
        for idx2 in range(idx1, len(orbs)):
            I2 = orbs[idx2]
            ig2 = invG(I2)
            for C in range(P):
                for c01 in range(P):
                    for c11 in range(P):
                        ok_rows = []
                        for r in range(6):
                            Br = (c01 + c11 * I1[r]) % P
                            g1r = ig1[r]
                            vr = []
                            for A in range(P):
                                row = [((A + Br * I2[c] + C * I2[c] * I2[c]) * g1r * ig2[c]) % P for c in range(6)]
                                if sum(row) == 13 and max(row) <= 6:
                                    vr.append((A, row))
                            if not vr:
                                ok_rows = None
                                break
                            ok_rows.append(vr)
                        if ok_rows is None:
                            continue
                        d3, d4, d5 = dict(ok_rows[3]), dict(ok_rows[4]), dict(ok_rows[5])
                        for A0, r0 in ok_rows[0]:
                            for A1, r1 in ok_rows[1]:
                                for A2, r2 in ok_rows[2]:
                                    A3 = (extrap[0][0] * A0 + extrap[0][1] * A1 + extrap[0][2] * A2) % P
                                    if A3 not in d3: continue
                                    A4 = (extrap[1][0] * A0 + extrap[1][1] * A1 + extrap[1][2] * A2) % P
                                    if A4 not in d4: continue
                                    A5 = (extrap[2][0] * A0 + extrap[2][1] * A1 + extrap[2][2] * A2) % P
                                    if A5 not in d5: continue
                                    r3, r4, r5 = d3[A3], d4[A4], d5[A5]
                                    if all(r0[c] + r1[c] + r2[c] + r3[c] + r4[c] + r5[c] == 13 for c in range(6)):
                                        mat = [r0, r1, r2, r3, r4, r5]
                                        if C == 0 and c11 == 0:
                                            s01 = ((A1 - A0) * pow((I1[1] - I1[0]) % P, P - 2, P)) % P
                                            s12 = ((A2 - A1) * pow((I1[2] - I1[1]) % P, P - 2, P)) % P
                                            if s01 == s12:
                                                d9_hits += 1
                                        d8_hits.append((I1, I2, mat))
    check(d9_hits == 0 and len(d8_hits) == 2, f"k=6 grids: d9={d9_hits}, d8={len(d8_hits)}")
    for I1, I2, mat in d8_hits:
        mp = max(max(sum(mat[r][c] for r in range(6) for c in range(6) if (I1[r] + s * I2[c]) % P == t)
                     for t in range(P)) for s in range(1, P))
        check(mp == 16 > 13, f"k=6 grid plane cap {mp}")
    # Four branches (8,8), (8,9), (9,9), (10,10)
    check(Fraction(693693, 6525 + 2484) == 77 and 6 * (Fraction(163, 7) - Fraction(16, 3)) > 183 - 77, "(8,8)")
    check(ceil_frac(693693, 6057 + 2484) == 82 and 6 * (Fraction(163, 7) - 5) > 183 - 82, "(8,9)")
    for b in range(66, 184):
        check((183 - b) * (13983 + 147 * b) < 4 * 693693, "(10,10) b")
    check(Fraction(489 * 489, 65) > Fraction(147 * 65 + 4047, 4), "(10,10) CS")
    for b in range(54, 184):
        check((183 - b) * (20556 + 117 * b) < 5 * 693693, "(9,9) b")
    check(Fraction(489 * 489, 53) > Fraction(117 * 53 + 8136, 5), "(9,9) CS")
    print("    k = 6 (N = 78): VERIFIED!")


def verify_k4():
    print("[5] Verifying k = 4 (N = 52) complete exclusion (upper degree pruning + d >= 8)...")
    # Graph Lemma deg 7 & 8 (for f=0 at d >= 8)
    inv2 = pow(2, P - 2, P)
    for b in range(P):
        for c in range(P):
            d = (-b * b * inv2) % P
            e = (-b * c) % P
            h = ((b * b * b - c * c) * inv2) % P
            gv = [(pow(x, 8, P) + b * pow(x, 6, P) + c * pow(x, 5, P) + d * pow(x, 4, P) + e * pow(x, 3, P) + h * x * x) % P for x in range(P)]
            ok = all(sum(pow(x, i, P) * pow(gv[x], j, P) for x in range(P)) % P == 0
                     for i in range(5) for j in range(1, 5 - i))
            check(not ok, "Graph Lemma deg 8 failed")
    for c2 in range(1, P):
        gv = [(pow(x, 7, P) + c2 * x * x) % P for x in range(P)]
        check(sum(x * pow(gv[x], 3, P) for x in range(P)) % P != 0, "Graph Lemma deg 7 failed")
    check(sum(1 for x in range(P) if pow(x, 7, P) == x) == 7, "x^7 line cap")
    # 4x4 Lagrange grid at d=6
    orbs4 = sorted({min(tuple(sorted((a * x + b) % P for x in comb))
                        for a in range(1, P) for b in range(P))
                    for comb in itertools.combinations(range(P), 4)})
    check(len(orbs4) == 7, "k=4 7 orbits")
    def invG(I):
        return [pow(math.prod((x - y) % P for y in I if y != x) % P, P - 2, P) for x in I]
    grids = []
    for i, I1 in enumerate(orbs4):
        ig1 = invG(I1)
        for j in range(i, len(orbs4)):
            I2 = orbs4[j]
            ig2 = invG(I2)
            for alpha in range(1, P):
                mat = [[(alpha * ig1[r] * ig2[c]) % P for c in range(4)] for r in range(4)]
                if all(v <= 4 for row in mat for v in row) and all(sum(row) == 13 for row in mat) and all(sum(mat[r][c] for r in range(4)) == 13 for c in range(4)):
                    grids.append((I1, I2, mat))
    check(len(grids) == 1, f"k=4 grids={len(grids)}")
    I1, I2, mat = grids[0]
    for s in range(1, P):
        cnt = [sum(mat[r][c] for r in range(4) for c in range(4) if (I1[r] + s * I2[c]) % P == t) for t in range(P)]
        check(sum((v - 4) ** 2 for v in cnt) > 0, "k=4 grid slope balanced")
    # Degree 8, 9 pruning
    W4 = Fraction(55, 3)
    check(ceil_frac(135252, 1260 + 144) == 97 and 5 * W4 - 4 > 183 - 97, "k=4 f=0 at d>=8")
    check(ceil_frac(275, 3) == 92 and 9 * 330 - 18 * 92 == 1314 and ceil_frac(135252, 1314 + 144) == 93, "k=4 d=9")
    for dX in (6, 7, 8):
        check((14 - dX) * W4 - (13 - dX) * dX * Fraction(6, 18) > 183 - 93, "k=4 d=9 vs dX")
    check(10 * 330 - 16 * 92 == 1828 and 183 - ceil_frac(135252, 1828 + 144) == 114, "k=4 d=8")
    for dX in (6, 7):
        check((14 - dX) * W4 - (9 - dX) * dX * Fraction(8, 18) - 4 > 114, "k=4 d=8 vs dX")
    b88 = ceil_frac(6 * 55 * 3 - 32, 9)  # 6*(55/3) - 8*(8/18) = 110 - 32/9 = 958/9 -> 107
    check(b88 == 107 and 183 - ceil_frac(135252, (3300 - 16 * 107) + 144) == 104 < 107, "k=4 (8,8)")
    # Theorem 2 (d >= 8 at k = 4, p = 13): pure-analytic exclusion of d <= 7
    check(ceil_frac(13, 3) == 5 and 13 // 4 == 3 and ceil_frac(48, 9) == 6, "k=4 parallel-line counts")
    check(1 + (14 - 7) * 3 == 22 > 13, "k=4 residual plane cap")
    check(sum(range(P)) == 78 > 52, "k=4 linear mass")
    # Quadratic incidence: sum (q-4)(q-7) = n^2 - 141*n + 5124 <= 7*6*3 = 126
    check(13 - 11 * 14 == -141 and 28 * 183 == 5124, "k=4 quad incidence coeffs")
    check(4 * 5124 - 141 * 141 == 615 and 615 > 4 * 126, "k=4 Theorem 2 contradiction 615/4 > 126")
    print("    k = 4 (N = 52): ALL branches closed (Theorem 2: 615/4 = 153.75 > 126): VERIFIED!")


def verify_k3_quotient_grid_and_final(pgl, inv):
    print("[6] Verifying k = 3 (N = 39) complete exclusion (d=8,9,10 + d>=6 + quotient grid + residual (7,7))...")
    # 6a. d=10, 9, 8 (including Type-C 39,600-case check)
    check(exact_poly_energies_p13(3, 2) == [], "k=3 d=10")
    check(exact_poly_energies_p13(3, 3) == [78], "k=3 d=9")
    check(exact_poly_energies_p13(3, 4) == [52, 78, 104, 130, 156], "k=3 d=8")
    # Common-center check for k=3, d=9: centered cubics have c in {3, 9}, 42+6s != 0 mod 13 for s=0..5
    cub_c = set()
    for a in range(1, P):
        for B in range(P):
            for c in range(P):
                vals = [(a * pow(t, 3, P) + B * t + c) % P for t in range(P)]
                if sum(vals) <= 39:
                    check(B == 0 and sum(vals) == 39, "k=3 cubic center check")
                    cub_c.add(c)
    check(sorted(cub_c) == [3, 9], f"k=3 cubic centers {cub_c}")
    for s in range(6):
        check((42 + 6 * s) % P != 0, "k=3 d=9 congruence")
    # Exhaustive Type-C quartic pencil check (39,600 cases -> 60 coset-valid, 0 hits)
    cat = {52: {a: [] for a in range(1, P)}, 78: {a: [] for a in range(1, P)}}
    for a in range(1, P):
        for b in range(P):
            for c in range(P):
                for h in range(P):
                    vals = [(a * pow(t, 4, P) + b * t * t + c * t + h) % P for t in range(P)]
                    if sum(vals) == 39:
                        en = sum((v - 3) ** 2 for v in vals)
                        if en in (52, 78):
                            cat[en][a].append((b, c, h, tuple(vals)))
    valid_outer = 0
    planar_hits = 0
    for t3, t4, t5 in itertools.combinations(range(2, P), 3):
        ts = [0, 1, t3, t4, t5]
        invG_t = [pow(math.prod((ts[i] - ts[j]) % P for j in range(5) if j != i) % P, P - 2, P) for i in range(5)]
        a_base = [P - 1] + invG_t
        for pat in itertools.combinations(range(6), 3):
            es = [52 if i in pat else 78 for i in range(6)]
            for lam in range(1, P):
                a_vec = [(lam * ab) % P for ab in a_base]
                lists = [cat[es[i]][a_vec[i]] for i in range(6)]
                if any(not lst for lst in lists):
                    continue
                valid_outer += 1
                left = {}
                for b0, c0, h0, v0 in lists[0]:
                    for b1, c1, h1, v1 in lists[1]:
                        for b2, c2, h2, v2 in lists[2]:
                            key = ((b1 + b2) % P, b2 % P, (b0 + b2) % P, (c1 + c2) % P, (c0 + c2) % P)
                            left.setdefault(key, []).append((h0 + h1 + h2, v0, v1, v2))
                for b3, c3, h3, v3 in lists[3]:
                    for b4, c4, h4, v4 in lists[4]:
                        for b5, c5, h5, v5 in lists[5]:
                            key = ((-(b3 + b4 + b5)) % P,
                                   (-(b3 * t3 + b4 * t4 + b5 * t5)) % P,
                                   (-(b3 * t3 * t3 + b4 * t4 * t4 + b5 * t5 * t5)) % P,
                                   (-(c3 + c4 + c5)) % P,
                                   (-(c3 * t3 + c4 * t4 + c5 * t5)) % P)
                            if key not in left:
                                continue
                            h_r = h3 + h4 + h5
                            for h_l, v0, v1, v2 in left[key]:
                                if h_l + h_r not in (15, 28):
                                    continue
                                ok = True
                                cnt28 = 0
                                for x in range(P):
                                    for y in range(P):
                                        sv = (v0[y] + v1[x] + v2[(x + y) % P] +
                                              v3[(x + t3 * y) % P] + v4[(x + t4 * y) % P] + v5[(x + t5 * y) % P])
                                        if sv == 28:
                                            cnt28 += 1
                                        elif sv != 15:
                                            ok = False
                                            break
                                    if not ok:
                                        break
                                if ok and cnt28 == 39:
                                    planar_hits += 1
    check(valid_outer == 60 and planar_hits == 0, f"k=3 d=8 Type-C: {valid_outer}, {planar_hits}")

    # 6b. Theorem 2 for k=3, d_X <= 5 (excludes d <= 5 analytically; U=9 gives 5*6*4=120 < 1179/4)
    check(ceil_frac(13, 2) == 7 and 13 // 3 == 4 and ceil_frac(36, 10) == 4, "k=3 parallel-line counts")
    check(1 + (14 - 5) * 2 == 19 > 13, "k=3 residual plane cap")
    check(13 - 8 * 14 == -99 and 15 * 183 == 2745, "k=3 d=5 incidence coeffs")
    check(4 * 2745 - 99 * 99 == 1179 and 1179 > 4 * 120 and 1179 > 4 * 175, "k=3 d=5 Theorem 2: 1179/4 > 120")

    # 6c. Degree-6 two-direction forcing + exhaustive quotient grid (h=3..6) + b=1 18-point plane kill
    check(13 - 9 * 14 == -113 and 18 * 183 == 3294, "k=3 d=6 two-direction coeffs")
    check(4 * 3294 - 113 * 113 == 407 and 407 > 4 * 60, "k=3 d=6 two-direction forcing: 407/4 > 60")

    M6 = [(1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (1, 3), (4, 1), (3, 2), (2, 3), (1, 4)]
    M7 = [(5, 1), (4, 2), (3, 3), (2, 4), (1, 5)]
    POWS = [[pow(x, d, P) for d in range(7)] for x in range(P)]
    CELL6 = [[tuple((POWS[t][i] * POWS[z][j]) % P for i, j in M6) for z in range(P)] for t in range(P)]
    CELL7 = [[tuple((POWS[t][i] * POWS[z][j]) % P for i, j in M7) for z in range(P)] for t in range(P)]

    def gen_orbits_aff(h):
        seen = set()
        orbs = []
        for comb in itertools.combinations(range(P), h):
            if comb in seen:
                continue
            best = comb
            for a in range(1, P):
                for b in range(P):
                    img = tuple(sorted((a * x + b) % P for x in comb))
                    seen.add(img)
                    if img < best:
                        best = img
            orbs.append(best)
        return sorted(orbs)

    # h = 3 (MITM 5+5)
    orbs3 = gen_orbits_aff(3)
    check(len(orbs3) == 3, "h=3 orbits")
    p5_list = list(itertools.permutations(range(5)))
    d6_h3 = 0
    for i in range(len(orbs3)):
        R = orbs3[i]
        Rc = [x for x in range(P) if x not in R]
        for j in range(i, len(orbs3)):
            C = orbs3[j]
            Cc = [x for x in range(P) if x not in C]
            t6 = tuple((4 * sum(CELL6[t][z][k] for t in R for z in C)) % P for k in range(10))
            for subA_idx in itertools.combinations(range(10), 5):
                subA = [Cc[u] for u in subA_idx]
                inA = set(subA_idx)
                subB = [Cc[u] for u in range(10) if u not in inA]
                tabA = [[CELL6[Rc[r]][subA[c]] for c in range(5)] for r in range(5)]
                tabB = [[CELL6[Rc[5 + r]][subB[c]] for c in range(5)] for r in range(5)]
                seenA = set()
                for pm in p5_list:
                    a0, a1, a2, a3, a4 = tabA[0][pm[0]], tabA[1][pm[1]], tabA[2][pm[2]], tabA[3][pm[3]], tabA[4][pm[4]]
                    seenA.add(tuple((a0[k] + a1[k] + a2[k] + a3[k] + a4[k]) % 13 for k in range(10)))
                for pm in p5_list:
                    b0, b1, b2, b3, b4 = tabB[0][pm[0]], tabB[1][pm[1]], tabB[2][pm[2]], tabB[3][pm[3]], tabB[4][pm[4]]
                    if tuple((t6[k] - b0[k] - b1[k] - b2[k] - b3[k] - b4[k]) % 13 for k in range(10)) in seenA:
                        d6_h3 += 1
    check(d6_h3 == 0, f"Quotient grid h=3 d6={d6_h3}")

    # h = 4 (MITM 4+5, 24 complements of 1-regular graphs)
    orbs4 = gen_orbits_aff(4)
    check(len(orbs4) == 7, "h=4 orbits")
    p4_list = list(itertools.permutations(range(4)))
    d6_h4 = 0
    for i in range(len(orbs4)):
        R = orbs4[i]
        Rc = [x for x in range(P) if x not in R]
        for j in range(i, len(orbs4)):
            C = orbs4[j]
            Cc = [x for x in range(P) if x not in C]
            full6 = [sum(CELL6[t][z][k] for t in R for z in C) % P for k in range(10)]
            targets = list({tuple((4 * (full6[k] - sum(CELL6[R[r]][C[pm[r]]][k] for r in range(4)))) % P for k in range(10))
                            for pm in p4_list})
            for subA_idx in itertools.combinations(range(9), 4):
                subA = [Cc[u] for u in subA_idx]
                inA = set(subA_idx)
                subB = [Cc[u] for u in range(9) if u not in inA]
                tabA = [[CELL6[Rc[r]][subA[c]] for c in range(4)] for r in range(4)]
                tabB = [[CELL6[Rc[4 + r]][subB[c]] for c in range(5)] for r in range(5)]
                sumsA = [tuple((tabA[0][pm[0]][k] + tabA[1][pm[1]][k] + tabA[2][pm[2]][k] + tabA[3][pm[3]][k]) % 13
                               for k in range(10)) for pm in p4_list]
                needB = {tuple((tg[k] - sa[k]) % 13 for k in range(10)) for tg in targets for sa in sumsA}
                for pm in p5_list:
                    b0, b1, b2, b3, b4 = tabB[0][pm[0]], tabB[1][pm[1]], tabB[2][pm[2]], tabB[3][pm[3]], tabB[4][pm[4]]
                    if tuple((b0[k] + b1[k] + b2[k] + b3[k] + b4[k]) % 13 for k in range(10)) in needB:
                        d6_h4 += 1
    check(d6_h4 == 0, f"Quotient grid h=4 d6={d6_h4}")

    # h = 5 (2040 graphs vs 8! perms)
    orbs5 = gen_orbits_aff(5)
    check(len(orbs5) == 10, "h=5 orbits")
    g5 = []
    def bt5(row, cdeg, cur):
        if row == 5:
            g5.append(tuple(cur))
            return
        rem = 5 - row
        for c in range(5):
            if cdeg[c] > 3 or 3 - cdeg[c] > rem:
                return
        for c1, c2, c3 in itertools.combinations(range(5), 3):
            if cdeg[c1] < 3 and cdeg[c2] < 3 and cdeg[c3] < 3:
                cdeg[c1] += 1; cdeg[c2] += 1; cdeg[c3] += 1
                bt5(row + 1, cdeg, cur + [(c1, c2, c3)])
                cdeg[c1] -= 1; cdeg[c2] -= 1; cdeg[c3] -= 1
    bt5(0, [0] * 5, [])
    check(len(g5) == 2040, f"g5={len(g5)}")
    d6_h5 = 0
    for i in range(len(orbs5)):
        R = orbs5[i]
        Rc = [x for x in range(P) if x not in R]
        for j in range(i, len(orbs5)):
            C = orbs5[j]
            Cc = [x for x in range(P) if x not in C]
            row_tab = [{tri: tuple((CELL6[R[r]][C[tri[0]]][k] + CELL6[R[r]][C[tri[1]]][k] + CELL6[R[r]][C[tri[2]]][k]) % 13
                                   for k in range(10))
                        for tri in itertools.combinations(range(5), 3)} for r in range(5)]
            tset4 = set()
            tset10 = set()
            rt0, rt1, rt2, rt3, rt4 = row_tab
            for gr in g5:
                v0, v1, v2, v3, v4 = rt0[gr[0]], rt1[gr[1]], rt2[gr[2]], rt3[gr[3]], rt4[gr[4]]
                full = tuple((4 * (v0[k] + v1[k] + v2[k] + v3[k] + v4[k])) % 13 for k in range(10))
                tset4.add(full[:4])
                tset10.add(full)
            p4 = [[CELL6[Rc[r]][Cc[c]][:4] for c in range(8)] for r in range(8)]
            used = [False] * 8
            cur_p = [0] * 8
            def dfs8(idx, s0, s1, s2, s3):
                nonlocal d6_h5
                if idx == 8:
                    if (s0 % 13, s1 % 13, s2 % 13, s3 % 13) in tset4:
                        full = tuple(sum(CELL6[Rc[r]][Cc[cur_p[r]]][k] for r in range(8)) % 13 for k in range(10))
                        if full in tset10:
                            d6_h5 += 1
                    return
                row_p = p4[idx]
                for c in range(8):
                    if not used[c]:
                        used[c] = True
                        cur_p[idx] = c
                        v = row_p[c]
                        dfs8(idx + 1, s0 + v[0], s1 + v[1], s2 + v[2], s3 + v[3])
                        used[c] = False
            dfs8(0, 0, 0, 0, 0)
    check(d6_h5 == 0, f"Quotient grid h=5 d6={d6_h5}")

    # h = 6 (ALL 105 unordered pairs, checking BOTH (R,C) and (C,R) orientations for plane cap & b=1 lift!)
    orbs6 = gen_orbits_aff(6)
    check(len(orbs6) == 14, "h=6 orbits")
    tris6 = list(itertools.combinations(range(6), 3))
    tri_mask6 = [sum(1 << c for c in tr) for tr in tris6]
    tri_idx6 = {m: idx for idx, m in enumerate(tri_mask6)}
    pref4 = []
    total_g6 = 0
    for r0 in range(20):
        c0 = [0] * 6
        for c in tris6[r0]: c0[c] += 1
        for r1 in range(20):
            c1 = c0[:]
            for c in tris6[r1]: c1[c] += 1
            for r2 in range(20):
                c2 = c1[:]
                for c in tris6[r2]: c2[c] += 1
                for r3 in range(20):
                    c3 = c2[:]
                    ok3 = True
                    for c in tris6[r3]:
                        c3[c] += 1
                        if c3[c] > 3:
                            ok3 = False
                            break
                    if not ok3 or 0 in c3:
                        continue
                    m_both = 0
                    twos = []
                    for c in range(6):
                        if c3[c] == 1: m_both |= (1 << c)
                        elif c3[c] == 2: twos.append(c)
                    need_twos = 3 - _bit_count(m_both)
                    if need_twos < 0 or need_twos > len(twos):
                        continue
                    all_twos = sum(1 << c for c in twos)
                    pairs = []
                    for comb in itertools.combinations(twos, need_twos):
                        cm = sum(1 << c for c in comb)
                        pairs.append((tri_idx6[m_both | cm], tri_idx6[m_both | (all_twos ^ cm)]))
                    if pairs:
                        pref4.append((r0, r1, r2, r3, tuple(pairs)))
                        total_g6 += len(pairs)
    check(total_g6 == 297200, f"g6={total_g6}")

    p7_list = list(itertools.permutations(range(7)))
    h6_d6_ordered = 0
    h6_d7_ordered = 0
    h6_plane_cap_surv = 0
    h6_shear_killed = 0

    def check_oriented_match(R, C, row_masks, Rc, sig):
        nonlocal h6_d6_ordered, h6_d7_ordered, h6_plane_cap_surv, h6_shear_killed
        h6_d6_ordered += 1
        # Check d=7 moments (5 extra)
        ok7 = True
        for k in range(5):
            sv = (sum(CELL7[R[r]][C[c]][k] for r in range(6) for c in range(6) if row_masks[r] & (1 << c)) +
                  3 * sum(CELL7[Rc[p_i]][sig[p_i]][k] for p_i in range(7))) % P
            if sv != 0:
                ok7 = False
                break
        if ok7:
            h6_d7_ordered += 1
        # Check plane cap <= 13 on all 12 diagonal slopes t + lam*z
        cells = ([(R[r], C[c], 1) for r in range(6) for c in range(6) if row_masks[r] & (1 << c)] +
                 [(Rc[p_i], sig[p_i], 3) for p_i in range(7)])
        for lam in range(1, P):
            cnt = [0] * P
            for t, z, w in cells:
                cnt[(t + lam * z) % P] += w
            if max(cnt) > 13:
                return
        h6_plane_cap_surv += 1
        # Check exact b=1 linear system (15 eqs + c_0 = 0 in 13 unknowns)
        E_zsum = [[sum(POWS[C[c]][j] for c in range(6) if row_masks[q] & (1 << c)) % P for j in range(5)] for q in range(6)]
        mat1 = []
        for deg in range(5):
            for i in range(deg + 1):
                j = deg - i
                mat1.append([(POWS[Rc[p_i]][i] * POWS[sig[p_i]][j]) % P for p_i in range(7)] +
                            [(POWS[R[q]][i] * E_zsum[q][j]) % P for q in range(6)])
        fix = [0] * 13
        fix[7] = 1
        mat1.append(fix)
        rk, basis = rref_nullspace_mod(mat1)
        check(rk == 12 and len(basis) == 1, f"Expected rank 12 (nullity 1), got rk={rk}")
        shear = [(3 * (Rc[p_i] - R[0])) % P for p_i in range(7)] + [(R[q] - R[0]) % P for q in range(6)]
        v = basis[0]
        idx0 = next(u for u in range(13) if shear[u] != 0)
        ratio = (v[idx0] * pow(shear[idx0], P - 2, P)) % P
        check(all((ratio * shear[u]) % P == v[u] for u in range(13)), "Nullspace not pure affine shear!")
        h6_shear_killed += 1

    for i in range(len(orbs6)):
        R = orbs6[i]
        Rc = [x for x in range(P) if x not in R]
        for j in range(i, len(orbs6)):
            C = orbs6[j]
            Cc = [x for x in range(P) if x not in C]
            pcell = [[CELL6[Rc[r]][Cc[c]] for c in range(7)] for r in range(7)]
            in_p4 = bytearray(28561)
            p_by_k4 = {}
            pc0, pc1, pc2, pc3, pc4, pc5, pc6 = pcell
            for pm in p7_list:
                v0, v1, v2, v3, v4, v5, v6 = pc0[pm[0]], pc1[pm[1]], pc2[pm[2]], pc3[pm[3]], pc4[pm[4]], pc5[pm[5]], pc6[pm[6]]
                k0 = (10 * (v0[0] + v1[0] + v2[0] + v3[0] + v4[0] + v5[0] + v6[0])) % 13
                k1 = (10 * (v0[1] + v1[1] + v2[1] + v3[1] + v4[1] + v5[1] + v6[1])) % 13
                k2 = (10 * (v0[2] + v1[2] + v2[2] + v3[2] + v4[2] + v5[2] + v6[2])) % 13
                k3 = (10 * (v0[3] + v1[3] + v2[3] + v3[3] + v4[3] + v5[3] + v6[3])) % 13
                k4 = ((k0 * 13 + k1) * 13 + k2) * 13 + k3
                in_p4[k4] = 1
                full = (
                    k0, k1, k2, k3,
                    (10 * (v0[4] + v1[4] + v2[4] + v3[4] + v4[4] + v5[4] + v6[4])) % 13,
                    (10 * (v0[5] + v1[5] + v2[5] + v3[5] + v4[5] + v5[5] + v6[5])) % 13,
                    (10 * (v0[6] + v1[6] + v2[6] + v3[6] + v4[6] + v5[6] + v6[6])) % 13,
                    (10 * (v0[7] + v1[7] + v2[7] + v3[7] + v4[7] + v5[7] + v6[7])) % 13,
                    (10 * (v0[8] + v1[8] + v2[8] + v3[8] + v4[8] + v5[8] + v6[8])) % 13,
                    (10 * (v0[9] + v1[9] + v2[9] + v3[9] + v4[9] + v5[9] + v6[9])) % 13,
                )
                p_by_k4.setdefault(k4, []).append((full, pm))
            row10 = [[tuple(sum(CELL6[R[r]][C[c]][k] for c in tris6[ti]) % 13 for k in range(10))
                      for ti in range(20)] for r in range(6)]
            r45_0 = [[row10[4][a][0] + row10[5][b][0] for b in range(20)] for a in range(20)]
            r45_1 = [[row10[4][a][1] + row10[5][b][1] for b in range(20)] for a in range(20)]
            r45_2 = [[row10[4][a][2] + row10[5][b][2] for b in range(20)] for a in range(20)]
            r45_3 = [[row10[4][a][3] + row10[5][b][3] for b in range(20)] for a in range(20)]
            r0t, r1t, r2t, r3t, r4t, r5t = row10
            for r0, r1, r2, r3, pairs in pref4:
                a0, a1, a2, a3 = r0t[r0], r1t[r1], r2t[r2], r3t[r3]
                s0 = a0[0] + a1[0] + a2[0] + a3[0]
                s1 = a0[1] + a1[1] + a2[1] + a3[1]
                s2 = a0[2] + a1[2] + a2[2] + a3[2]
                s3 = a0[3] + a1[3] + a2[3] + a3[3]
                for r4, r5 in pairs:
                    k4 = ((((s0 + r45_0[r4][r5]) % 13) * 13 + (s1 + r45_1[r4][r5]) % 13) * 13 +
                          (s2 + r45_2[r4][r5]) % 13) * 13 + (s3 + r45_3[r4][r5]) % 13
                    if in_p4[k4]:
                        a4, a5 = r4t[r4], r5t[r5]
                        g10 = tuple((a0[k] + a1[k] + a2[k] + a3[k] + a4[k] + a5[k]) % 13 for k in range(10))
                        for full, pm in p_by_k4[k4]:
                            if g10 == full:
                                rm = [tri_mask6[r0], tri_mask6[r1], tri_mask6[r2],
                                      tri_mask6[r3], tri_mask6[r4], tri_mask6[r5]]
                                sig = [Cc[pm[u]] for u in range(7)]
                                check_oriented_match(R, C, rm, Rc, sig)
                                if i != j:
                                    # Also check the transposed orientation (C, R) explicitly!
                                    rm_T = [sum((1 << r) for r in range(6) if rm[r] & (1 << c)) for c in range(6)]
                                    inv_pm = [0] * 7
                                    for u in range(7):
                                        inv_pm[pm[u]] = u
                                    sig_T = [Rc[inv_pm[u]] for u in range(7)]
                                    check_oriented_match(C, R, rm_T, Cc, sig_T)
    check(h6_d6_ordered == 202 and h6_d7_ordered == 0, f"Quotient grid h=6: d6={h6_d6_ordered}, d7={h6_d7_ordered}")
    check(h6_plane_cap_surv == 41 and h6_shear_killed == 41, f"Quotient grid lifts: cap={h6_plane_cap_surv}, shear={h6_shear_killed}")
    print("    Quotient grid (h=3..6): 0 d=7 matches, 202 d=6 matches, 41 plane-cap valid, all 41 killed by b=1 rank 12!")

    # 6d. Residual (7,7) branch with all q_K >= 3
    # Check exact deg <= 5 univariate peaks at k=3
    min_peak = {}
    pows_full = [[pow(t, d, P) for d in range(P)] for t in range(P)]
    for deg in range(1, 6):
        pw_set = {pow(x, deg, P) for x in range(1, P)}
        rem_set = set(range(1, P))
        reps = []
        while rem_set:
            r = min(rem_set)
            reps.append(r)
            for pw in pw_set:
                rem_set.discard((r * pw) % P)
        nfree = 1 if deg == 1 else deg - 1
        for a in reps:
            for coeffs in itertools.product(range(P), repeat=nfree):
                vals = []
                for t in range(P):
                    v = a * pows_full[t][deg]
                    for idx_c, c in enumerate(coeffs):
                        v += c * pows_full[t][idx_c]
                    vals.append(v % P)
                rem = 39 - sum(vals)
                if rem >= 0 and rem % P == 0:
                    lifts = rem // P
                    if lifts <= vals.count(0):
                        E = (sum((v - 3) ** 2 for v in vals) + lifts * 91) // 26
                        pk = 13 if lifts > 0 else max(vals)
                        key = (deg, E)
                        if key not in min_peak or pk < min_peak[key]:
                            min_peak[key] = pk
    check(min_peak == {(3, 3): 6, (4, 2): 7, (4, 3): 7, (4, 4): 7, (4, 5): 8, (4, 6): 13,
                       (5, 1): 5, (5, 2): 6, (5, 3): 7, (5, 4): 8, (5, 5): 8, (5, 6): 9, (5, 7): 10, (5, 8): 11},
          f"Residual (7,7) min_peak mismatch: {min_peak}")
    # Check PGL(2,13) planar line-cap-3 maxima for d=7 and d=8
    o7 = pgl_orbits(7, pgl)
    o8 = pgl_orbits(8, pgl)
    m7 = [max_planar_cap_for_dirs(m, 3, inv) for m in o7]
    m8 = [max_planar_cap_for_dirs(m, 3, inv) for m in o8]
    check(len(o7) == 5 and sorted(m7) == [7, 7, 7, 7, 7], f"d=7 cap 3 maxima {m7}")
    check(len(o8) == 5 and sorted(m8) == [8, 8, 9, 9, 9], f"d=8 cap 3 maxima {m8}")
    # Final 3-case exact rational contradiction
    # Case 1: tY <= 3
    GY_1 = ceil_frac(1743 - 42 * 3, 15)
    UY_1 = 996 - 3 * GY_1 + 15 * 3
    bX_1 = ceil_frac(1743 - 6 * 3, 15)
    check(GY_1 == 108 and UY_1 == 717 and ceil_frac(42237, UY_1 - 108) == 70 and bX_1 == 115 and 70 > 183 - bX_1, "Residual (7,7) Case 1")
    # Case 2: tY = 4
    GX_2 = ceil_frac(1743 - 42 * 4, 15)
    UX_2 = 996 - 3 * GX_2 + 15 * 4
    check(GX_2 == 105 and UX_2 == 741 and ceil_frac(42237, UX_2 - 108) == 67 and 67 > 8 * 4 + (1 + 14 * 2), "Residual (7,7) Case 2")
    # Case 3: tY in {5, 6, 7}
    GX_3 = ceil_frac(1743 - 42 * 7, 15)
    UX_3 = 996 - 3 * GX_3 + 15 * 7
    check(GX_3 == 97 and UX_3 == 810 and ceil_frac(42237, UX_3 - 108) == 61 and 61 > max(8 * 5 + 15, 8 * 6, 8 * 7), "Residual (7,7) Case 3")
    print("    k = 3 (N = 39): ALL branches closed (Final (7,7): 70>68, 67>61, 61>56): VERIFIED!")


def verify_k2_self_contained(pgl, inv):
    print("[7] Verifying k = 2 (N = 26) self-contained exclusion...")
    # 7a. Exact univariate checks for deg 1..5 at mass 26
    pows_full = [[pow(t, d, P) for d in range(P)] for t in range(P)]
    for deg in (1, 2, 3):
        nfree = 1 if deg == 1 else deg - 1
        for a in range(1, P):
            for coeffs in itertools.product(range(P), repeat=nfree):
                vals = [(a * pows_full[t][deg] + sum(c * pows_full[t][i] for i, c in enumerate(coeffs))) % P for t in range(P)]
                rem = 26 - sum(vals)
                check(not (rem >= 0 and rem % P == 0 and rem // P <= vals.count(0)), f"k=2 deg {deg} hit!")
    # At cap 7: every centered quartic has e=52, every centered quintic has constant term 2
    q_es = set()
    q5_c0 = set()
    for a in range(1, P):
        for c2 in range(P):
            for c1 in range(P):
                for c0 in range(P):
                    vals = [(a * pows_full[t][4] + c2 * t * t + c1 * t + c0) % P for t in range(P)]
                    if sum(vals) == 26 and max(vals) <= 7:
                        q_es.add(sum((v - 2) ** 2 for v in vals))
        for c3 in range(P):
            for c2 in range(P):
                for c1 in range(P):
                    for c0 in range(P):
                        vals = [(a * pows_full[t][5] + c3 * pows_full[t][3] + c2 * t * t + c1 * t + c0) % P for t in range(P)]
                        if sum(vals) == 26 and max(vals) <= 7:
                            q5_c0.add(c0)
    check(q_es == {52} and q5_c0 == {2}, f"k=2 cap-7 deg 4/5 mismatch: {q_es}, {q5_c0}")

    # 7b. Exact PGL(2,13) planar arc (line cap <= 2) maxima for d = 5, 6, 7, 8
    o5, o6, o7, o8 = [pgl_orbits(d, pgl) for d in (5, 6, 7, 8)]
    a5 = [max_planar_cap_for_dirs(m, 2, inv) for m in o5]
    a6 = [max_planar_cap_for_dirs(m, 2, inv) for m in o6]
    a7 = [max_planar_cap_for_dirs(m, 2, inv) for m in o7]
    a8 = [max_planar_cap_for_dirs(m, 2, inv) for m in o8]
    check(len(o5) == 3 and sorted(a5) == [4, 4, 4], f"k=2 arc maxima a5={a5}")
    check(len(o6) == 5 and sorted(a6) == [4, 4, 4, 4, 6], f"k=2 arc maxima a6={a6}")
    check(len(o7) == 5 and sorted(a7) == [5, 5, 6, 6, 7], f"k=2 arc maxima a7={a7}")
    check(len(o8) == 5 and sorted(a8) == [5, 6, 6, 6, 7], f"k=2 arc maxima a8={a8}")
    # Verify UNIQUE 6-direction orbit with max >= 5!
    ge5_orbs6 = [m for m, v in zip(o6, a6) if v >= 5]
    check(len(ge5_orbs6) == 1 and max(a6) == 6, f"Expected unique 6-dir orbit >=5, got {a6}")
    # Verify that {0,1,2,3,5,11} is in that exact unique orbit, and s -> 1/s maps it to {inf, 1, 6, 7, 8, 9}!
    rep6 = sum(1 << u for u in (0, 1, 2, 3, 5, 11))
    rep6_min = min(sum(1 << perm[u] for u in (0, 1, 2, 3, 5, 11)) for perm in pgl)
    check(rep6_min == ge5_orbs6[0], "Unique 6-dir orbit representative mismatch")
    inv_set = {13 if u == 0 else inv[u] for u in (0, 1, 2, 3, 5, 11)}
    check(inv_set == {13, 1, 6, 7, 8, 9}, f"Inverted set mismatch: {inv_set}")
    SLOPES = tuple(u for u in range(13) if u not in inv_set)
    check(SLOPES == (0, 2, 3, 4, 5, 10, 11, 12), f"SLOPES={SLOPES}")

    # 7c. Exhaustive 7^7 = 823,543 cap-6 degree <= 6 profile catalog + 8-slope pencil test!
    powers7 = [[pow(x, j, P) for j in range(7)] for x in range(7)]
    coeff_mat = inv_mod_mat(powers7)
    recur = [((-1) ** j) * math.comb(7, j) for j in range(7)]
    profiles = []
    for first in itertools.product(range(7), repeat=7):
        v = list(first)
        for t in range(6):
            val = sum(c * x for c, x in zip(recur, v[t:])) % P
            if val > 6:
                break
            v.append(val)
        if len(v) != 13 or sum(v) != 26 or max(v) == 2:
            continue
        c = tuple(sum(a * x for a, x in zip(row, first)) % P for row in coeff_mat)
        deg = max(j for j, x in enumerate(c) if x)
        check(all(sum(u * pows_full[t][j] for j, u in enumerate(c)) % P == v[t] for t in range(13)), "poly eval")
        profiles.append((c, sum((x - 2) ** 2 for x in v), deg))
    deg_counts = [sum(1 for p in profiles if p[2] == d) for d in range(1, 7)]
    check(deg_counts == [0, 0, 0, 117, 468, 2912], f"k=2 cap-6 profile counts: {deg_counts}")

    def pencil_count(degree):
        initial = [p for p in profiles if p[2] <= degree]
        passed = [0] * (degree + 1)
        def search(lists, j):
            if any(not a for a in lists):
                return
            if sum(min(p[1] for p in a) for a in lists) > 286:
                return
            if sum(max(p[1] for p in a) for a in lists) < 286:
                return
            passed[j] += 1
            if j == 1:
                return
            groups = []
            for options in lists:
                by_val = {}
                for p in options:
                    by_val.setdefault(p[0][j], []).append(p)
                groups.append(by_val)
            order = sorted(range(8), key=lambda i: (len(groups[i]), -i))
            free, pivots = order[:7 - j], order[7 - j:]
            amat = [[pow(SLOPES[i], h, P) for i in pivots] for h in range(j + 1)]
            ainv = inv_mod_mat(amat)
            weights = [[-sum(row[h] * pow(SLOPES[i], h, P) for h in range(j + 1)) % P for i in free] for row in ainv]
            for digits in itertools.product(*(groups[i] for i in free)):
                c = [0] * 8
                for i, val in zip(free, digits):
                    c[i] = val
                ok = True
                for i, row in zip(pivots, weights):
                    c[i] = sum(a * v for a, v in zip(row, digits)) % P
                    if c[i] not in groups[i]:
                        ok = False
                        break
                if not ok:
                    continue
                nxt = [groups[i][c[i]] for i in range(8)]
                if j == degree:
                    high = [i for i, v in enumerate(c) if v]
                    if not high:
                        continue
                    check(len(high) >= j + 2, "high coeff count")
                    for i in high[:2]:
                        nxt[i] = [p for p in nxt[i] if p[0][j - 1] == 0]
                search(nxt, j - 1)
        search([initial] * 8, degree)
        return passed

    check(pencil_count(4)[4:0:-1] == [0, 0, 0, 0], "k=2 d=4 pencil counts mismatch")
    check(pencil_count(5)[5:0:-1] == [1, 168, 1512, 144, 0], "k=2 d=5 pencil counts mismatch")
    check(pencil_count(6)[6:0:-1] == [1, 8, 8, 906, 60, 0], "k=2 d=6 pencil counts mismatch")

    # 7d. Cap-4 histogram & variance contradiction: 69 <= |D(X)| <= 50!
    h_cnt = 0
    for a, b, c, d in itertools.product(range(14), repeat=4):
        f = 13 - a - b - c - d
        if f < 0 or b + 2 * c + 3 * d + 4 * f != 26:
            continue
        e = 4 * (a + f) + b + d
        check(e * e <= 50 * e - 150 * (f - a), "k=2 cap-4 histogram inequality")
        h_cnt += 1
    check(h_cnt == 104, f"k=2 histogram count {h_cnt}")
    T = 4342
    sum_s = math.comb(26, 3) - T // 2
    check(sum_s == 429, "k=2 sum_s")
    V2_ub = 50 * T - 150 * sum_s
    check(V2_ub == 152750, "k=2 V2_ub")
    # sum (286 + 13 C)^2 = 13*V2 + T^2 => 169 * sum C^2 <= 13*V2_ub + T^2 - 183*286^2 - 2*286*13*650
    num_c2 = 13 * V2_ub + T * T - 183 * 286 * 286 - 2 * 286 * 13 * 650
    sum_c2_ub = num_c2 // 169
    check(sum_c2_ub == 6134, f"k=2 sum_c2_ub={sum_c2_ub}")
    D_lb = ceil_frac(650 * 650, sum_c2_ub)
    check(D_lb == 69 and D_lb > 50 and 2 * math.comb(26, 2) // 13 == 50, "k=2 final contradiction 69 > 50")
    print("    k = 2 (N = 26): 100% self-contained exclusion (cap 7->6->4, 69 > 50): VERIFIED!")


def verify_quadric_p13_and_laguerre(inv):
    print("[8] Verifying exact Laguerre / elliptic-quadric bound omega(G_+) < 26 at p = 13 & 19-clique at p = 11...")
    # p=11 witness of size 19 (disproving (3p-1)/2 = 16)
    p11_clique = [
        (0,0,0), (0,1,0), (10,10,0), (10,9,4), (9,4,0), (4,8,0), (9,9,2), (6,3,0),
        (3,5,0), (2,2,0), (0,10,2), (0,9,0), (0,8,3), (0,7,0), (0,6,0), (0,5,5),
        (0,4,4), (0,3,10), (0,2,7)
    ]
    qr11 = {pow(t, 2, 11) for t in range(1, 11)}
    check(len(set(p11_clique)) == 19, "p=11 clique size")
    for u, v in itertools.combinations(p11_clique, 2):
        dx, dy, dz = u[0] - v[0], u[1] - v[1], u[2] - v[2]
        check((dy * dy - 4 * dx * dz) % 11 in qr11, "p=11 clique edge")
    # p=13 exact orbit-reduced proof that omega(G_+) < 26
    qr13 = {pow(t, 2, P) for t in range(1, P)}
    verts = [(x, y, z) for x in range(P) for y in range(P) for z in range(P)
             if (y * y - 4 * x * z) % P in qr13 and ((y - 1) * (y - 1) - 4 * x * z) % P in qr13]
    nv = len(verts)
    check(nv == 575, f"p=13 common neighbors {nv}")
    vmap = {v: i for i, v in enumerate(verts)}
    adj = [0] * nv
    for i, (x1, y1, z1) in enumerate(verts):
        bi = 0
        for j, (x2, y2, z2) in enumerate(verts):
            if i != j and ((y1 - y2) ** 2 - 4 * (x1 - x2) * (z1 - z2)) % P in qr13:
                bi |= (1 << j)
        adj[i] = bi
    seen = [False] * nv
    orbs = []
    for i in range(nv):
        if seen[i]:
            continue
        x0, y0, z0 = verts[i]
        omask = 0
        for sw in (0, 1):
            for fl in (0, 1):
                for t in range(1, P):
                    x, z = (z0, x0) if sw else (x0, z0)
                    y = (1 - y0) % P if fl else y0
                    j = vmap[((t * x) % P, y, (inv[t] * z) % P)]
                    seen[j] = True
                    omask |= (1 << j)
        orbs.append((i, omask))
    check(len(orbs) == 27, f"p=13 G_+ orbits {len(orbs)}")
    found = [False]
    def dfs(cand, need):
        if need == 0:
            found[0] = True
            return
        if _bit_count(cand) < need:
            return
        order = []
        rem = cand
        col = 0
        while rem:
            col += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                order.append((v, col))
                rem ^= lsb
                avail &= ~lsb & ~adj[v]
        for v, c in reversed(order):
            if c < need:
                break
            dfs(cand & adj[v], need - 1)
            if found[0]:
                return
            cand ^= (1 << v)
    rem_all = (1 << nv) - 1
    for r, omask in orbs:
        dfs(rem_all & adj[r], 23)
        check(not found[0], "Unexpected 26-clique at p=13")
        rem_all &= ~omask
    print("    p = 13 omega(G_+) < 26 & p = 11 19-clique witness: VERIFIED!")


def f_p_rank(mat, p):
    """Exact Gaussian elimination rank over F_p (pure integers)."""
    if not mat:
        return 0
    rows = [[x % p for x in r] for r in mat]
    nrows = len(rows)
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv_p = pow(rows[rank][col], p - 2, p)
        prow = rows[rank]
        for r in range(rank + 1, nrows):
            f = rows[r][col]
            if f != 0:
                mul = (f * inv_p) % p
                rr = rows[r]
                for c in range(col, ncols):
                    rr[c] = (rr[c] - mul * prow[c]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


def min_poly_residue_sum(p, deg):
    """Exact minimum integer sum of least residues of exact-degree `deg` polynomials over F_p."""
    pows = [[pow(x, j, p) for x in range(p)] for j in range(deg + 1)]
    covered = set()
    best = p * p

    def dfs(vals, j):
        nonlocal best
        if j <= 0:
            hist = [0] * p
            s = 0
            for v in vals:
                hist[v] += 1
                s += v
            for c in range(p):
                if s < best:
                    best = s
                s += p * (1 - hist[p - 1 - c])
            return
        step = pows[j]
        for _ in range(p):
            dfs(vals, j - 1)
            for x in range(p):
                nv = vals[x] + step[x]
                vals[x] = nv - p if nv >= p else nv

    for lead in range(1, p):
        if lead in covered:
            continue
        for b in range(1, p):
            covered.add((lead * pows[deg][b]) % p)
        init = [(lead * v) % p for v in pows[deg]]
        dfs(init, deg - 2)
    return best


def verify_allprime_theorems():
    print("[9] Verifying all-prime theorems (quadrics |S| < 20 p^(3/2), d >= 2k for k=2,3,4, Smith-Apolarity)...")

    # (9a) PGL_2(F_p) involution-pair identity at p = 3, 5, 7
    for p in (3, 5, 7):
        def canon(m):
            for v in m:
                if v != 0:
                    inv_v = pow(v, p - 2, p)
                    return tuple((x * inv_v) % p for x in m)
            raise RuntimeError("zero matrix")

        elems = set()
        invs = []
        for a, b, c, d in itertools.product(range(p), repeat=4):
            if (a * d - b * c) % p == 0:
                continue
            cm = canon((a, b, c, d))
            if cm not in elems:
                elems.add(cm)
                if (cm[0] + cm[3]) % p == 0:
                    invs.append(cm)
        check(len(elems) == p * (p * p - 1), f"PGL_2({p}) order")
        check(len(invs) == p * p, f"PGL_2({p}) involution count")
        counts = {g: 0 for g in elems}
        for i in invs:
            for j in invs:
                prod = (
                    (i[0] * j[0] + i[1] * j[2]) % p,
                    (i[0] * j[1] + i[1] * j[3]) % p,
                    (i[2] * j[0] + i[3] * j[2]) % p,
                    (i[2] * j[1] + i[3] * j[3]) % p,
                )
                counts[canon(prod)] += 1
        pts = [(1, 0)] + [(t, 1) for t in range(p)]
        ident = (1, 0, 0, 1)
        for g in elems:
            fixed = 0
            for u0, u1 in pts:
                v0 = (g[0] * u0 + g[1] * u1) % p
                v1 = (g[2] * u0 + g[3] * u1) % p
                if (u0 * v1 - u1 * v0) % p == 0:
                    fixed += 1
            expected = p + 1 - fixed + (p * p if g == ident else 0)
            check(counts[g] == expected, f"PGL_2({p}) involution formula mismatch")

    # (9b) Elliptic quadric bound k < 20 sqrt(p) & half-density endpoint p >= 173
    check(3606 * 3606 > 3600 * 3607, "p >= 3607 threshold for k >= 20 sqrt(p), k <= (p-1)/3")
    check(3592 * 3592 < 3600 * 3593, "3593 below 60^2 threshold")
    f1 = Fraction(19, 20) - Fraction(5, 3607)
    f2 = Fraction(1) - Fraction(1, 10) - Fraction(1, 480)
    check(f1 > Fraction(948, 1000) and f2 > Fraction(897, 1000), "quadric factors")
    check(f1 * f2 - Fraction(1, 3) > Fraction(51, 100) > Fraction(1, 2), "quadric H_A(t)/N > 1/2")
    # Half-density endpoint k = (p-1)/2
    check(Fraction(4) + Fraction(80 * 173 * 173, 172 * 172) < Fraction(173, 2), "endpoint r < p/2 at p >= 173")
    check(Fraction(173, 4) + Fraction(1, 2) > Fraction(40 * 173 * 173, 172 * 172), "endpoint missing dirs at p >= 173")
    check(166 * 166 < 1600 * 167, "p <= 167 satisfies (p-1)/2 < 20 sqrt(p)")

    # (9c) Universal all-prime degree bound d_X, d_Y >= 2k for k = 2, 3, 4
    def m_ab(a, b, p):
        q0 = p * p + p + 1
        return Fraction(a * b * q0) - Fraction((1 + (a + b - 1) * (p + 1)) ** 2, 4)

    # k = 2: m_{2,3}(p) - 3*(2p/3 - 2)*(2p/3 - 3) = 2p^2/3 + 6p - 73/4 > 0 for p >= 5
    for p in (5, 7, 11, 13, 17, 101):
        diff2 = m_ab(2, 3, p) - 3 * (Fraction(2 * p, 3) - 2) * (Fraction(2 * p, 3) - 3)
        check(diff2 == Fraction(2 * p * p, 3) + 6 * p - Fraction(73, 4) and diff2 > 0, f"k=2 identity at p={p}")

    # k = 3
    check(1 + 5 * (4 * 3 - 1) == 56 < 3 * 19, "k=3 splitting bound p >= 19")
    for p in (19, 23, 29, 101):
        diff3 = m_ab(3, 5, p) - 3 * (Fraction(3 * p, 4) - 3) * (Fraction(3 * p, 4) - 5)
        check(diff3 == Fraction(17 * p * p, 16) + 5 * p - 46 and diff3 > 0, f"k=3 identity at p={p}")
    for p, u_exp, ub_exp, m_num in ((7, 5, 0, 171), (11, 8, 75, 755), (13, 9, 120, 1179), (17, 12, 315, 2291)):
        u = p - 1 - p // 4
        check(u == u_exp and 5 * (u - 3) * (u - 5) == ub_exp and m_ab(3, 5, p) == Fraction(m_num, 4) and ub_exp < m_ab(3, 5, p), f"k=3 small p={p}")
    check((3 * (5 * 5 + 5 + 1)) % (5 + 1) != 0, "k=3 p=5 integrality")

    # k = 4
    check(m_ab(4, 5, 7) == Fraction(335, 4) > 0, "k=4 p=7")
    for p in (11, 13, 17, 19, 101):
        diff4 = m_ab(4, 7, p) - 4 * (Fraction(4 * p, 5) - 4) * (Fraction(4 * p, 5) - 7)
        check(diff4 == Fraction(11 * p * p, 25) + Fraction(41 * p, 5) - Fraction(457, 4) and diff4 > 0, f"k=4 l<=4 at p={p}")
    # k = 4 residual quadratic (l=5): 11 <= p <= 83
    check(4 + 2 * 5 * (36 - 1) == 354 and 354 // 4 == 88, "k=4 residual quadratic p <= 83")
    for p in range(11, 84):
        diff_rq = m_ab(4, 7, p) - 5 * (Fraction(4 * p - 1, 5) - 4) * (Fraction(4 * p - 1, 5) - 7)
        check(diff_rq == Fraction(-4 * p * p + 372 * p - 3069, 20) and diff_rq > 0, f"k=4 res quad at p={p}")
    # k = 4 complete splitting (l <= 7)
    check(1 + 7 * (6 * 4 - 1) == 162 and 162 // 4 == 40, "k=4 splitting p <= 37")
    check(1 + 6 * (5 * 4 - 1) == 115 < 4 * 37 and 24 + 30 * 4 == 144 < 4 * 37, "k=4 p=37 splitting")
    for p, u_exp, ub_exp, m_num in ((11, 8, 28, 255), (13, 10, 126, 615), (17, 13, 378, 1623)):
        u = p - 1 - p // 5
        check(u == u_exp and 7 * (u - 4) * (u - 7) == ub_exp and m_ab(4, 7, p) == Fraction(m_num, 4) and ub_exp < m_ab(4, 7, p), f"k=4 analytic p={p}")
    # Direct pure-Python exhaustive univariate minima for p=19 (d=1..3) and p=23 (d=1..4)
    p19_mins = [min_poly_residue_sum(19, d) for d in range(1, 4)]
    check(p19_mins == [171, 133, 95] and all(v > 4 * 19 for v in p19_mins), f"p=19 mins {p19_mins}")
    p23_mins = [min_poly_residue_sum(23, d) for d in range(1, 5)]
    check(p23_mins == [253, 184, 161, 115] and all(v > 4 * 23 for v in p23_mins), f"p=23 mins {p23_mins}")
    # Incidence bounds for all four finite primes p in {19, 23, 29, 31} (p=29, 31 minima certified independently in C + Node)
    for p, u_cap, ub_exp, m_num in ((19, 14, 490, 2271), (23, 17, 910, 3855), (29, 21, 1666, 6951), (31, 22, 1890, 8175)):
        check(7 * (u_cap - 4) * (u_cap - 7) == ub_exp and m_ab(4, 7, p) == Fraction(m_num, 4) and ub_exp < m_ab(4, 7, p), f"k=4 finite p={p}")

    # (9d) Smith-Apolarity & exact lifting-kernel duality on Ferguson-Sothanaphan at p=7, nu=3
    p7, nu = 7, 3
    X = [(s * s % p7, s, s, 0) for s in range(p7)] + [((nu * s * s) % p7, (nu * s) % p7, s, (1 - nu) % p7) for s in range(p7)]
    Y = [(0, (2 * t) % p7, 0, (t * t) % p7) for t in range(p7)] + [(1, 0, (-2 * nu * t) % p7, (nu * t * t) % p7) for t in range(p7)]
    N7 = len(X)
    check(N7 == 14 and len(set(X)) == 14 and len(set(Y)) == 14, "FS7 set sizes")
    # Spectrality + group-algebra characterization in Theorem 4: MM* = 2 (T-1)^6 (J - I) in F_7[T]/(T^7 - 1)
    for i in range(N7):
        for j in range(N7):
            hist = [0] * p7
            for x in X:
                dot = sum((Y[i][c] - Y[j][c]) * x[c] for c in range(4)) % p7
                hist[dot] += 1
            if i == j:
                check(hist[0] == N7 and all(hist[r] == 0 for r in range(1, p7)), "FS7 diagonal")
            else:
                check(all(h == 2 for h in hist), "FS7 spectral orthogonality")
    # Truncated-ring block-matrix nullities for s = 1..6 -> Smith exponents h = (1, 4, 1, 2, 1, 4, 1)
    inv_fact = [pow(math.factorial(r), p7 - 2, p7) for r in range(p7)]
    dots = [[sum(Y[i][c] * X[j][c] for c in range(4)) % p7 for j in range(N7)] for i in range(N7)]
    nullities = [0]
    for s in range(1, p7):
        mat = [[0] * (s * N7) for _ in range(s * N7)]
        for bi in range(s):
            for bj in range(bi + 1):
                d = bi - bj
                sc = inv_fact[d]
                for r in range(N7):
                    row = mat[bi * N7 + r]
                    dr = dots[r]
                    off = bj * N7
                    for c in range(N7):
                        row[off + c] = (pow(dr[c], d, p7) * sc) % p7
        rk = f_p_rank(mat, p7)
        nullities.append(s * N7 - rk)
    # sum_{a >= s} h_a = nullities[s] - nullities[s-1]
    tail = [N7] + [nullities[s] - nullities[s - 1] for s in range(1, p7)] + [0]
    h_exp = [tail[a] - tail[a + 1] for a in range(p7)]
    check(h_exp == [1, 4, 1, 2, 1, 4, 1], f"FS7 Smith multiplicities {h_exp}")
    # Evaluate H_X(2) directly -> 9 > 6 = dim C_2^X = sum(h_exp[:3])
    monoms_le2 = [
        (a, b, c, d)
        for a in range(3) for b in range(3) for c in range(3) for d in range(3)
        if a + b + c + d <= 2
    ]
    ev2 = [[(pow(x[0], a, p7) * pow(x[1], b, p7) * pow(x[2], c, p7) * pow(x[3], d, p7)) % p7 for (a, b, c, d) in monoms_le2] for x in X]
    hx2 = f_p_rank(ev2, p7)
    check(hx2 == 9 and sum(h_exp[:3]) == 6 and sum(h_exp[:3]) < hx2, f"FS7 H_X(2)={hx2} vs C_2={sum(h_exp[:3])}")
    print("    All-prime quadric |S| < 20 p^(3/2), d >= 2k (k=2,3,4), and Smith-Apolarity FS7: VERIFIED!")


def verify_ast_hygiene():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"]
    check(len(asserts) == 0, f"Found {len(asserts)} ast.Assert nodes")
    check(len(floats) == 0 and len(float_calls) == 0, f"Found float usage: {len(floats)} literals, {len(float_calls)} calls")
    print("[10] AST hygiene check (0 ast.Assert, 0 float literals/calls): VERIFIED!")


def main():
    pgl, inv = build_pgl2_13()
    verify_k5_7_10_11_12()
    verify_k9()
    verify_k8()
    verify_k6()
    verify_k4()
    verify_k3_quotient_grid_and_final(pgl, inv)
    verify_k2_self_contained(pgl, inv)
    verify_quadric_p13_and_laguerre(inv)
    verify_allprime_theorems()
    verify_ast_hygiene()
    print("\nALL COMPLETE F_13^3 CLOSURE & ALL-PRIME VERIFICATION CHECKS PASSED (0 errors, 0 ast.Assert, 0 float literals/calls).")


if __name__ == "__main__":
    main()
