/*
 * Independent C cross-check of the 20 univariate minimum-residue-sum values
 * used for the 4 finite primes p in {19, 23, 29, 31} in the all-prime k=4,
 * d >= 8 theorem (using falling-factorial basis and direct threshold formula
 * sum_x [g(x)]_p + p * (#{x : [g(x)]_p < c} - c)).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int mod_pow(int a, int e, int p) {
    int r = 1;
    a %= p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static int P, DEG;
static int BASIS[10][32];
static int BEST;
static long long CASES;

static void dfs(int *vals, int j) {
    if (j <= 0) {
        int hist[32];
        memset(hist, 0, sizeof(int) * P);
        int base_sum = 0;
        for (int x = 0; x < P; x++) {
            int v = vals[x];
            hist[v]++;
            base_sum += v;
        }
        /* Independent threshold formula: for shift -c (mod p), new value is
         * (v - c) mod p = v - c + p * 1_{v < c}, so total sum is
         * base_sum + p * (#{x : v < c} - c). */
        int lt = 0;
        for (int c = 0; c < P; c++) {
            int s = base_sum + P * (lt - c);
            if (s < BEST) BEST = s;
            lt += hist[c];
        }
        CASES++;
        return;
    }
    int *step = BASIS[j];
    for (int a = 0; a < P; a++) {
        dfs(vals, j - 1);
        for (int x = 0; x < P; x++) {
            int nv = vals[x] + step[x];
            vals[x] = (nv >= P) ? (nv - P) : nv;
        }
    }
}

static int min_range_sum(int p, int d, long long *out_cases) {
    P = p;
    DEG = d;
    BEST = p * p;
    CASES = 0;
    /* Use falling factorials x*(x-1)*...*(x-j+1) for lower terms j=1..d-2,
     * and pure x^d for the leading term (since input translation kills x^(d-1)
     * in monomial basis, and span{x, x^2, ..., x^(d-2)} = span{falling_1, ..., falling_{d-2}}). */
    for (int x = 0; x < p; x++) {
        BASIS[0][x] = 1;
        BASIS[d][x] = mod_pow(x, d, p);
        int ff = 1;
        for (int j = 1; j <= d - 2; j++) {
            ff = (ff * ((x - (j - 1) + p) % p)) % p;
            BASIS[j][x] = ff;
        }
    }
    int covered[32];
    memset(covered, 0, sizeof(covered));
    /* Pick opposite leading representatives (from p-1 down to 1) */
    for (int lead = p - 1; lead >= 1; lead--) {
        if (covered[lead]) continue;
        for (int b = 1; b < p; b++) {
            covered[(lead * mod_pow(b, d, p)) % p] = 1;
        }
        int init[32];
        for (int x = 0; x < p; x++) init[x] = (lead * BASIS[d][x]) % p;
        dfs(init, d - 2);
    }
    *out_cases = CASES;
    return BEST;
}

int main(void) {
    struct { int p; int maxd; int exp[8]; } tests[4] = {
        {19, 3, {0, 171, 133, 95}},
        {23, 4, {0, 253, 184, 161, 115}},
        {29, 6, {0, 406, 319, 290, 232, 203, 174}},
        {31, 7, {0, 465, 372, 310, 279, 186, 186, 186}}
    };
    for (int t = 0; t < 4; t++) {
        int p = tests[t].p;
        for (int d = 1; d <= tests[t].maxd; d++) {
            long long cases = 0;
            int m = min_range_sum(p, d, &cases);
            printf("p=%2d d=%d reps=%lld min=%d expected=%d %s\n",
                   p, d, cases, m, tests[t].exp[d],
                   (m == tests[t].exp[d] && m > 4 * p) ? "OK" : "FAIL");
            if (m != tests[t].exp[d] || m <= 4 * p) return 1;
        }
    }
    printf("ALL 20 FINITE K=4 UNIVARIATE MINIMA INDEPENDENTLY VERIFIED IN C.\n");
    return 0;
}
