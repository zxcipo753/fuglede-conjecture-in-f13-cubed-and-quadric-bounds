#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define P 13

// Exact exhaustive verification of the two-direction quotient-grid search (p=13, k=3, d=6 and d=7).
// Tests ALL h in {3, 4, 5, 6}, ALL unordered pairs of affine orbits (R, C) of h-subsets of F_13,
// ALL simple 3-regular bipartite graphs E subset R x C, and ALL bijections sigma: R^c -> C^c!
// Packs the 10 mod-13 coordinates of T_6 EXACTLY (losslessly, since 13^10 < 2^38) into uint64_t!
// Also checks all 15 coordinates of T_7 on every T_6 match!

static int pows[13][7];
// The 10 pairs (i, j) for d=6: i>=1, j>=1, i+j<=5
static const int M6_I[10] = {1, 2, 1, 3, 2, 1, 4, 3, 2, 1};
static const int M6_J[10] = {1, 1, 2, 1, 2, 3, 1, 2, 3, 4};
// The 5 extra pairs (i, j) for d=7: i+j==6
static const int M7_I[5] = {5, 4, 3, 2, 1};
static const int M7_J[5] = {1, 2, 3, 4, 5};

// Precomputed cell contribution tables: cell6[t][z][k] = t^M6_I[k] * z^M6_J[k] mod 13
static int cell6[13][13][10];
static int cell7[13][13][5];

// Pack 10 residues in [0..12] into a lossless uint64_t
static inline uint64_t pack10(const int v[10]) {
    uint64_t key = 0;
    for (int k = 0; k < 10; k++) {
        key = key * 13ULL + (uint64_t)(v[k] % 13);
    }
    return key;
}

// Fast open-addressed hash set for uint64_t keys (non-zero keys stored as key+1)
typedef struct {
    uint64_t *tab;
    size_t mask;
    size_t count;
} HashSet;

static void hs_init(HashSet *hs, size_t cap_pow2) {
    hs->tab = (uint64_t *)calloc(cap_pow2, sizeof(uint64_t));
    hs->mask = cap_pow2 - 1;
    hs->count = 0;
}
static void hs_free(HashSet *hs) { free(hs->tab); }
static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}
static inline void hs_insert(HashSet *hs, uint64_t key) {
    uint64_t k1 = key + 1ULL;
    size_t idx = (size_t)mix64(k1) & hs->mask;
    while (hs->tab[idx]) {
        if (hs->tab[idx] == k1) return;
        idx = (idx + 1) & hs->mask;
    }
    hs->tab[idx] = k1;
    hs->count++;
}
static inline int hs_contains(const HashSet *hs, uint64_t key) {
    uint64_t k1 = key + 1ULL;
    size_t idx = (size_t)mix64(k1) & hs->mask;
    while (hs->tab[idx]) {
        if (hs->tab[idx] == k1) return 1;
        idx = (idx + 1) & hs->mask;
    }
    return 0;
}

// Generate affine orbit representatives of h-subsets of F_13
static int gen_orbits(int h, int orbs[][6]) {
    int seen[1 << 13] = {0};
    int n_orb = 0;
    for (int mask = 0; mask < (1 << 13); mask++) {
        if (__builtin_popcount(mask) != h) continue;
        if (seen[mask]) continue;
        // Find minimum mask in orbit
        int min_m = mask;
        for (int a = 1; a < P; a++) {
            for (int b = 0; b < P; b++) {
                int m2 = 0;
                for (int x = 0; x < P; x++) {
                    if (mask & (1 << x)) m2 |= (1 << ((a * x + b) % P));
                }
                seen[m2] = 1;
                if (m2 < min_m) min_m = m2;
            }
        }
        int idx = 0;
        for (int x = 0; x < P; x++) if (min_m & (1 << x)) orbs[n_orb][idx++] = x;
        n_orb++;
    }
    return n_orb;
}

// Store 3-regular graphs for fixed h: for each graph, store row masks (each has popcount 3 in [0..h-1])
// Max graphs for h=6 is 297,200.
static uint8_t (*g_rows)[6] = NULL;
static int g_count = 0;

static void gen_reg3_bt(int h, int row, int col_deg[6], uint8_t cur[6]) {
    if (row == h) {
        memcpy(g_rows[g_count], cur, 6);
        g_count++;
        return;
    }
    int rem_rows = h - row;
    // Prune: every col needs (3 - col_deg[c]) <= rem_rows, and >= 0
    for (int c = 0; c < h; c++) {
        if (col_deg[c] > 3 || 3 - col_deg[c] > rem_rows) return;
    }
    // Choose 3 distinct columns c1 < c2 < c3 with col_deg < 3
    // Also any column with 3 - col_deg[c] == rem_rows MUST be picked!
    int forced_mask = 0;
    for (int c = 0; c < h; c++) if (3 - col_deg[c] == rem_rows) forced_mask |= (1 << c);
    if (__builtin_popcount(forced_mask) > 3) return;

    for (int c1 = 0; c1 < h; c1++) {
        if (col_deg[c1] == 3) continue;
        for (int c2 = c1 + 1; c2 < h; c2++) {
            if (col_deg[c2] == 3) continue;
            for (int c3 = c2 + 1; c3 < h; c3++) {
                if (col_deg[c3] == 3) continue;
                int m = (1 << c1) | (1 << c2) | (1 << c3);
                if ((m & forced_mask) != forced_mask) continue;
                col_deg[c1]++; col_deg[c2]++; col_deg[c3]++;
                cur[row] = (uint8_t)m;
                gen_reg3_bt(h, row + 1, col_deg, cur);
                col_deg[c1]--; col_deg[c2]--; col_deg[c3]--;
            }
        }
    }
}

// Globals for recursive permutation enumeration & match checking
static int cur_R[6], cur_C[6], cur_Rc[10], cur_Cc[10];
static int cur_h, cur_r;
static HashSet cur_hs;
static long long matches_d6 = 0;
static long long matches_d7 = 0;
static int cur_perm[10];
static int perm_used[10];

// Verify full d=6 and d=7 match when a perm hits cur_hs (for h=4, 5 where hs stores T_6(E))
// Wait: for h=4,5: T_6(E) == -3*T_6(sigma) mod 13.
// If we store T_6(E) in hs, then for each sigma we compute key = (-3*T_6(sigma)) mod 13 and check hs!
static void check_d7_against_graphs(const int v6_sig[10], const int v7_sig[5]) {
    int target6[10], target7[5];
    for (int k = 0; k < 10; k++) target6[k] = (13 - (3 * v6_sig[k]) % 13) % 13;
    for (int k = 0; k < 5; k++) target7[k] = (13 - (3 * v7_sig[k]) % 13) % 13;
    for (int gi = 0; gi < g_count; gi++) {
        int s6[10] = {0};
        for (int i = 0; i < cur_h; i++) {
            int t = cur_R[i];
            uint8_t m = g_rows[gi][i];
            for (int j = 0; j < cur_h; j++) {
                if (m & (1 << j)) {
                    int z = cur_C[j];
                    for (int k = 0; k < 10; k++) s6[k] += cell6[t][z][k];
                }
            }
        }
        int ok6 = 1;
        for (int k = 0; k < 10; k++) if (s6[k] % 13 != target6[k]) { ok6 = 0; break; }
        if (!ok6) continue;
        matches_d6++;
        int s7[5] = {0};
        for (int i = 0; i < cur_h; i++) {
            int t = cur_R[i];
            uint8_t m = g_rows[gi][i];
            for (int j = 0; j < cur_h; j++) {
                if (m & (1 << j)) {
                    int z = cur_C[j];
                    for (int k = 0; k < 5; k++) s7[k] += cell7[t][z][k];
                }
            }
        }
        int ok7 = 1;
        for (int k = 0; k < 5; k++) if (s7[k] % 13 != target7[k]) { ok7 = 0; break; }
        if (ok7) {
            matches_d7++;
            if (matches_d7 <= 5) {
                printf("    [d=7 MATCH!] h=%d R=(", cur_h);
                for (int i=0;i<cur_h;i++) printf("%d%s", cur_R[i], i+1<cur_h?",":"");
                printf(") C=(");
                for (int i=0;i<cur_h;i++) printf("%d%s", cur_C[i], i+1<cur_h?",":"");
                printf(")\n");
            }
        }
    }
}

// Fast permutation DFS for h=4, 5 (r = 9, 8) probing cur_hs (which stores T_6(E))
static void perm_probe_dfs(int idx, int acc6[10]) {
    if (idx == cur_r) {
        int target[10];
        for (int k = 0; k < 10; k++) target[k] = (13 - (3 * acc6[k]) % 13) % 13;
        if (hs_contains(&cur_hs, pack10(target))) {
            int v7[5] = {0};
            for (int i = 0; i < cur_r; i++) {
                int t = cur_Rc[i], z = cur_Cc[cur_perm[i]];
                for (int k = 0; k < 5; k++) v7[k] += cell7[t][z][k];
            }
            check_d7_against_graphs(acc6, v7);
        }
        return;
    }
    int t = cur_Rc[idx];
    for (int j = 0; j < cur_r; j++) {
        if (perm_used[j]) continue;
        perm_used[j] = 1;
        cur_perm[idx] = j;
        int z = cur_Cc[j];
        int next6[10];
        const int *c = cell6[t][z];
        for (int k = 0; k < 10; k++) next6[k] = acc6[k] + c[k];
        perm_probe_dfs(idx + 1, next6);
        perm_used[j] = 0;
    }
}

// For h=3 (r=10, g_3 = 1!): Meet-in-the-middle on 10 = 5 + 5!
// First 5 rows Rc[0..4] map to a 5-subset S of Cc[0..9] (C(10,5)=252 subsets).
// For each 5-subset S, generate 5! = 120 perms for Rc[0..4] -> S, store in tiny HashSet (size 512),
// then generate 5! = 120 perms for Rc[5..9] -> Cc\S and probe!
// Total work per (R, C) pair: 252 * 240 = 60,480 steps (instead of 3,628,800 -> 60x FASTER!!)!
static int mitm_target6[10], mitm_target7[5];
static int mitm_subA[5], mitm_subB[5];
static int mitm_p5[120][5];

static void gen_p5_all() {
    int p[5] = {0, 1, 2, 3, 4};
    int cnt = 0;
    do {
        memcpy(mitm_p5[cnt++], p, sizeof(p));
        // next_permutation
        int i = 3;
        while (i >= 0 && p[i] >= p[i + 1]) i--;
        if (i < 0) break;
        int j = 4;
        while (p[j] <= p[i]) j--;
        int tmp = p[i]; p[i] = p[j]; p[j] = tmp;
        for (int a = i + 1, b = 4; a < b; a++, b--) {
            tmp = p[a]; p[a] = p[b]; p[b] = tmp;
        }
    } while (1);
}

static void solve_h3_pair() {
    // Compute unique E = R x C (K_{3,3}) moments!
    int e6[10] = {0}, e7[5] = {0};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            for (int k = 0; k < 10; k++) e6[k] += cell6[cur_R[i]][cur_C[j]][k];
            for (int k = 0; k < 5; k++) e7[k] += cell7[cur_R[i]][cur_C[j]][k];
        }
    // Need 3 * T(sigma) == -T(E) mod 13 <=> T(sigma) == -3^{-1} T(E) == 4 * T(E) mod 13! (Check: 3*4 = 12 = -1 mod 13!)
    for (int k = 0; k < 10; k++) mitm_target6[k] = (4 * (e6[k] % 13)) % 13;
    for (int k = 0; k < 5; k++) mitm_target7[k] = (4 * (e7[k] % 13)) % 13;

    // Loop over all 252 5-subsets of 0..9
    HashSet hs;
    hs_init(&hs, 512);
    for (int mask = 0; mask < (1 << 10); mask++) {
        if (__builtin_popcount(mask) != 5) continue;
        int ia = 0, ib = 0;
        for (int i = 0; i < 10; i++) {
            if (mask & (1 << i)) mitm_subA[ia++] = cur_Cc[i];
            else mitm_subB[ib++] = cur_Cc[i];
        }
        memset(hs.tab, 0, (hs.mask + 1) * sizeof(uint64_t));
        hs.count = 0;
        uint64_t keysA[120];
        for (int pi = 0; pi < 120; pi++) {
            int s[10] = {0};
            for (int i = 0; i < 5; i++) {
                const int *c = cell6[cur_Rc[i]][mitm_subA[mitm_p5[pi][i]]];
                for (int k = 0; k < 10; k++) s[k] += c[k];
            }
            uint64_t key = pack10(s);
            keysA[pi] = key;
            hs_insert(&hs, key);
        }
        for (int pi = 0; pi < 120; pi++) {
            int s[10] = {0};
            for (int i = 0; i < 5; i++) {
                const int *c = cell6[cur_Rc[5 + i]][mitm_subB[mitm_p5[pi][i]]];
                for (int k = 0; k < 10; k++) s[k] += c[k];
            }
            int need[10];
            for (int k = 0; k < 10; k++) need[k] = (mitm_target6[k] - (s[k] % 13) + 13) % 13;
            uint64_t nkey = pack10(need);
            if (hs_contains(&hs, nkey)) {
                // Find all matching piA
                int s7B[5] = {0};
                for (int i = 0; i < 5; i++) {
                    const int *c7 = cell7[cur_Rc[5 + i]][mitm_subB[mitm_p5[pi][i]]];
                    for (int k = 0; k < 5; k++) s7B[k] += c7[k];
                }
                for (int pa = 0; pa < 120; pa++) {
                    if (keysA[pa] == nkey) {
                        matches_d6++;
                        int s7A[5] = {0};
                        for (int i = 0; i < 5; i++) {
                            const int *c7 = cell7[cur_Rc[i]][mitm_subA[mitm_p5[pa][i]]];
                            for (int k = 0; k < 5; k++) s7A[k] += c7[k];
                        }
                        int ok7 = 1;
                        for (int k = 0; k < 5; k++)
                            if ((s7A[k] + s7B[k]) % 13 != mitm_target7[k]) { ok7 = 0; break; }
                        if (ok7) matches_d7++;
                    }
                }
            }
        }
    }
    hs_free(&hs);
}

// For h=6 (r=7, 7! = 5,040 perms, 297,200 graphs!):
// Store ALL 5,040 perm keys (-3*T_6(sigma) mod 13) in cur_hs (size 16384),
// and iterate over all 297,200 graphs using precomputed row sums!
static uint64_t perm_keys_h6[5040];
static int perm_v7_h6[5040][5];
static int perm_cnt_h6 = 0;

static void perm_store_h6_dfs(int idx, int acc6[10], int acc7[5]) {
    if (idx == 7) {
        int neg3[10];
        for (int k = 0; k < 10; k++) neg3[k] = (13 - (3 * acc6[k]) % 13) % 13;
        uint64_t key = pack10(neg3);
        perm_keys_h6[perm_cnt_h6] = key;
        for (int k = 0; k < 5; k++) perm_v7_h6[perm_cnt_h6][k] = (13 - (3 * acc7[k]) % 13) % 13;
        perm_cnt_h6++;
        hs_insert(&cur_hs, key);
        return;
    }
    int t = cur_Rc[idx];
    for (int j = 0; j < 7; j++) {
        if (perm_used[j]) continue;
        perm_used[j] = 1;
        int z = cur_Cc[j];
        int n6[10], n7[5];
        const int *c6 = cell6[t][z], *c7 = cell7[t][z];
        for (int k = 0; k < 10; k++) n6[k] = acc6[k] + c6[k];
        for (int k = 0; k < 5; k++) n7[k] = acc7[k] + c7[k];
        perm_store_h6_dfs(idx + 1, n6, n7);
        perm_used[j] = 0;
    }
}

static void solve_h6_pair() {
    memset(cur_hs.tab, 0, (cur_hs.mask + 1) * sizeof(uint64_t));
    cur_hs.count = 0;
    perm_cnt_h6 = 0;
    int z6[10] = {0}, z7[5] = {0};
    memset(perm_used, 0, sizeof(perm_used));
    perm_store_h6_dfs(0, z6, z7);

    // Precompute row contributions for all 6 rows and all 20 3-subsets (indexed by 6-bit mask)
    int row6[6][64][10];
    int row7[6][64][5];
    for (int i = 0; i < 6; i++) {
        int t = cur_R[i];
        for (int m = 0; m < 64; m++) {
            if (__builtin_popcount(m) != 3) continue;
            int s6[10] = {0}, s7[5] = {0};
            for (int j = 0; j < 6; j++) {
                if (m & (1 << j)) {
                    int z = cur_C[j];
                    for (int k = 0; k < 10; k++) s6[k] += cell6[t][z][k];
                    for (int k = 0; k < 5; k++) s7[k] += cell7[t][z][k];
                }
            }
            for (int k = 0; k < 10; k++) row6[i][m][k] = s6[k] % 13;
            for (int k = 0; k < 5; k++) row7[i][m][k] = s7[k] % 13;
        }
    }

    for (int gi = 0; gi < g_count; gi++) {
        const uint8_t *rm = g_rows[gi];
        int s6[10];
        const int *r0 = row6[0][rm[0]], *r1 = row6[1][rm[1]], *r2 = row6[2][rm[2]];
        const int *r3 = row6[3][rm[3]], *r4 = row6[4][rm[4]], *r5 = row6[5][rm[5]];
        for (int k = 0; k < 10; k++) s6[k] = r0[k] + r1[k] + r2[k] + r3[k] + r4[k] + r5[k];
        uint64_t key = pack10(s6);
        if (hs_contains(&cur_hs, key)) {
            int s7[5];
            const int *q0 = row7[0][rm[0]], *q1 = row7[1][rm[1]], *q2 = row7[2][rm[2]];
            const int *q3 = row7[3][rm[3]], *q4 = row7[4][rm[4]], *q5 = row7[5][rm[5]];
            for (int k = 0; k < 5; k++) s7[k] = (q0[k] + q1[k] + q2[k] + q3[k] + q4[k] + q5[k]) % 13;
            for (int pi = 0; pi < perm_cnt_h6; pi++) {
                if (perm_keys_h6[pi] == key) {
                    matches_d6++;
                    int ok7 = 1;
                    for (int k = 0; k < 5; k++) if (s7[k] != perm_v7_h6[pi][k]) { ok7 = 0; break; }
                    if (ok7) {
                        matches_d7++;
                        if (matches_d7 <= 5) {
                            printf("    [d=7 MATCH!] h=6 R=(%d,%d,%d,%d,%d,%d) C=(%d,%d,%d,%d,%d,%d)\n",
                                   cur_R[0],cur_R[1],cur_R[2],cur_R[3],cur_R[4],cur_R[5],
                                   cur_C[0],cur_C[1],cur_C[2],cur_C[3],cur_C[4],cur_C[5]);
                        }
                    }
                }
            }
        }
    }
}

int main() {
    for (int x = 0; x < P; x++) {
        pows[x][0] = 1;
        for (int d = 1; d <= 6; d++) pows[x][d] = (pows[x][d - 1] * x) % P;
    }
    for (int t = 0; t < P; t++)
        for (int z = 0; z < P; z++) {
            for (int k = 0; k < 10; k++) cell6[t][z][k] = (pows[t][M6_I[k]] * pows[z][M6_J[k]]) % P;
            for (int k = 0; k < 5; k++) cell7[t][z][k] = (pows[t][M7_I[k]] * pows[z][M7_J[k]]) % P;
        }
    gen_p5_all();
    g_rows = (uint8_t (*)[6])malloc(300000 * 6);

    long long total_d6 = 0, total_d7 = 0;
    for (int h = 3; h <= 6; h++) {
        int orbs[20][6];
        int n_orb = gen_orbits(h, orbs);
        int col_deg[6] = {0};
        uint8_t cur[6] = {0};
        g_count = 0;
        gen_reg3_bt(h, 0, col_deg, cur);
        printf("=== h=%d (r=%d): orbits=%d (unordered pairs=%d), g_h=%d ===\n",
               h, 13 - h, n_orb, n_orb * (n_orb + 1) / 2, g_count);
        fflush(stdout);

        cur_h = h;
        cur_r = 13 - h;
        matches_d6 = 0;
        matches_d7 = 0;

        if (h == 4 || h == 5) hs_init(&cur_hs, 8192);
        if (h == 6) hs_init(&cur_hs, 16384);

        for (int i = 0; i < n_orb; i++) {
            for (int j = i; j < n_orb; j++) {
                memcpy(cur_R, orbs[i], sizeof(int) * h);
                memcpy(cur_C, orbs[j], sizeof(int) * h);
                int inR[13] = {0}, inC[13] = {0};
                for (int a = 0; a < h; a++) { inR[cur_R[a]] = 1; inC[cur_C[a]] = 1; }
                int ir = 0, ic = 0;
                for (int x = 0; x < P; x++) {
                    if (!inR[x]) cur_Rc[ir++] = x;
                    if (!inC[x]) cur_Cc[ic++] = x;
                }
                long long prev6 = matches_d6, prev7 = matches_d7;
                if (h == 3) {
                    solve_h3_pair();
                } else if (h == 4 || h == 5) {
                    memset(cur_hs.tab, 0, (cur_hs.mask + 1) * sizeof(uint64_t));
                    cur_hs.count = 0;
                    for (int gi = 0; gi < g_count; gi++) {
                        int s6[10] = {0};
                        for (int a = 0; a < h; a++) {
                            int t = cur_R[a];
                            uint8_t m = g_rows[gi][a];
                            for (int b = 0; b < h; b++) {
                                if (m & (1 << b)) {
                                    int z = cur_C[b];
                                    for (int k = 0; k < 10; k++) s6[k] += cell6[t][z][k];
                                }
                            }
                        }
                        hs_insert(&cur_hs, pack10(s6));
                    }
                    int z6[10] = {0};
                    memset(perm_used, 0, sizeof(perm_used));
                    perm_probe_dfs(0, z6);
                } else {
                    solve_h6_pair();
                }
                if (i != j) {
                    // Unordered pair represents 2 ordered pairs (R,C) and (C,R)
                    matches_d6 += (matches_d6 - prev6);
                    matches_d7 += (matches_d7 - prev7);
                }
            }
        }
        if (h == 4 || h == 5 || h == 6) hs_free(&cur_hs);
        printf("  RESULT h=%d: ordered matches at d=6: %lld, at d=7: %lld\n", h, matches_d6, matches_d7);
        fflush(stdout);
        total_d6 += matches_d6;
        total_d7 += matches_d7;
    }
    printf("\n=== GRAND TOTAL QUOTIENT GRID (ALL h=3..6): d=6 matches = %lld, d=7 matches = %lld ===\n",
           total_d6, total_d7);
    free(g_rows);
    if (total_d6 != 202 || total_d7 != 0) {
        fprintf(stderr, "VERIFICATION FAILED: expected d6=202, d7=0, got d6=%lld, d7=%lld\n",
                total_d6, total_d7);
        return 1;
    }
    return 0;
}
