#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

// Sieve [1, 10^9] by wheel primes {2,3,5,7,11,13,17,19,23,29,31,37,41}
// and build exact k=1 histograms H[q_idx][r][bin] for all 14 primes + 51.
// Output binary file: for each q, uint8_t array of shape [q - 1][base_len] (for r = 1..q-1).

static const int WHEEL_P[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
static const int QS[17] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 51, 15, 45};
static const int REF_R[17] = {
    524288, 524288,
    524288, 524288,
    524288, 524288,
    262144, 262144, 262144,
    131072, 131072, 131072, 131072, 131072,
    131072,
    524288, 262144
};
static const int BASE_BIN[17] = {
    1971952, 1971952,
    1971952, 1971952,
    1971952, 1971952,
    985976, 985976, 985976,
    492988, 492988, 492988, 492988, 492988,
    492988,
    1971952, 985976
};
static const int CAP_BIN[17] = {
    10864959, 10864959,
    10864959, 10864959,
    10864959, 10864959,
    5432479, 5432479, 5432479,
    2716239, 2716239, 2716239, 2716239, 2716239,
    2716239,
    10864959, 5432479
};

// Exact 160-bit fixed-point arithmetic matching Task0ad539/Edges.lean
typedef struct { uint64_t w[3]; } u192; // < 2^162

static void mul_scale_down(const u192 *a, const u192 *b, u192 *out, int ceil_mode) {
    unsigned __int128 prod[6] = {0};
    for (int i = 0; i < 3; i++) {
        for (int j = 0; j < 3; j++) {
            prod[i + j] += (unsigned __int128)a->w[i] * b->w[j];
        }
    }
    uint64_t limb[6];
    unsigned __int128 carry = 0;
    for (int k = 0; k < 6; k++) {
        unsigned __int128 s = prod[k] + carry;
        limb[k] = (uint64_t)s;
        carry = s >> 64;
    }
    // Divide by 2^160 = 2^(2*64 + 32): shift right by 160 bits
    int rem_nonzero = (limb[0] != 0) || (limb[1] != 0) || ((limb[2] & 0xFFFFFFFFULL) != 0);
    out->w[0] = (limb[2] >> 32) | (limb[3] << 32);
    out->w[1] = (limb[3] >> 32) | (limb[4] << 32);
    out->w[2] = (limb[4] >> 32) | (limb[5] << 32);
    if (ceil_mode && rem_nonzero) {
        if (++out->w[0] == 0) {
            if (++out->w[1] == 0) out->w[2]++;
        }
    }
}

static uint64_t exact_edge_e(int R, int j) {
    // seed values from Edges.lean:
    // scale      = 2^160 -> w = {0, 0, 1ULL << 32}
    // seed524288 = 1461504424926711192213348962682034439069031777036
    // seed262144 = 1461507212527836388347368841282109413332230836602
    // seed131072 = 1461512787746037587553430451638622493375192811916
    u192 lo_s, hi_s;
    if (R == 524288) {
        lo_s = (u192){{0x0444445b05b0c30cULL, 0x0200001555560000ULL, 0x0000000100002000ULL}};
    } else if (R == 262144) {
        lo_s = (u192){{0xdddde38e3917917aULL, 0x080000aaaab55555ULL, 0x0000000100004000ULL}};
    } else {
        lo_s = (u192){{0x11127d27ec7ec98cULL, 0x2000055556000011ULL, 0x0000000100008000ULL}};
    }
    hi_s = lo_s;
    if (++hi_s.w[0] == 0) { if (++hi_s.w[1] == 0) hi_s.w[2]++; }
    u192 rlo = {{0, 0, 1ULL << 32}};
    int n = j;
    u192 blo = lo_s;
    while (n > 0) {
        if (n & 1) {
            u192 tmp;
            mul_scale_down(&rlo, &blo, &tmp, 0);
            rlo = tmp;
        }
        u192 tmp2;
        mul_scale_down(&blo, &blo, &tmp2, 0);
        blo = tmp2;
        n >>= 1;
    }
    // up(rlo) = ceil(rlo / 2^160)
    int rem = (rlo.w[0] != 0) || (rlo.w[1] != 0) || ((rlo.w[2] & 0xFFFFFFFFULL) != 0);
    uint64_t up = (rlo.w[2] >> 32) + (rem ? 1 : 0);
    uint64_t e = up - 1;
    if (e > 1000000000ULL) e = 1000000000ULL;
    return e;
}

static uint32_t *build_edges(int R, int base_bin, int cap_bin) {
    int len = cap_bin - base_bin + 2;
    uint32_t *E = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < len; i++) {
        int j = base_bin + i;
        long double x = expl((long double)j / (long double)R);
        long double fl = floorl(x);
        uint64_t e;
        if (x - fl > 1e-7L && fl + 1.0L - x > 1e-7L) {
            uint64_t up = (uint64_t)ceill(x);
            e = up - 1;
            if (e > 1000000000ULL) e = 1000000000ULL;
        } else {
            e = exact_edge_e(R, j);
        }
        E[i] = (uint32_t)e;
    }
    // Spot check 5 indices against exact_edge_e
    for (int k = 0; k < len; k += len / 5 + 1) {
        uint64_t ex = exact_edge_e(R, base_bin + k);
        if (E[k] != ex) {
            fprintf(stderr, "MISMATCH R=%d i=%d: got %u expected %lu\n", R, k, E[k], ex);
            exit(1);
        }
    }
    return E;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s out_dir\n", argv[0]); return 1; }
    const char *out_dir = argv[1];

    // 1. Bit-sieve odd numbers in [1, 10^9]: 500,000,001 bits = 62.5 MB
    const uint32_t MAXN = 1000000000U;
    const size_t NBYTES = ((MAXN / 2) + 8) / 8;
    uint8_t *sieve = (uint8_t *)calloc(NBYTES, 1); // 0 = coprime to wheel, 1 = composite
    sieve[0] |= 1; // 1 is not > 1
    for (int pidx = 1; pidx < 13; pidx++) {
        uint32_t p = (uint32_t)WHEEL_P[pidx];
        for (uint32_t m = p; m <= MAXN; m += 2 * p) {
            uint32_t idx = m >> 1;
            sieve[idx >> 3] |= (uint8_t)(1U << (idx & 7));
        }
    }

    // 2. Build bin edges for R = 524288, 262144, 131072
    uint32_t *E9  = build_edges(524288, 1971952, 10864959);
    uint32_t *E25 = build_edges(262144, 985976,  5432479);
    uint32_t *E49 = build_edges(131072, 492988,  2716239);

    // 3. For each q in QS, build H[r][i] for r = 1..q-1 (coprime to q), i = 0..base_len-1
    for (int qi = 0; qi < 17; qi++) {
        int q = QS[qi];
        int R = REF_R[qi];
        int base_len = CAP_BIN[qi] - BASE_BIN[qi] + 1;
        uint32_t *E = (R == 524288) ? E9 : (R == 262144 ? E25 : E49);
        uint8_t *H = (uint8_t *)calloc((size_t)q * (size_t)base_len, 1);

        #pragma omp parallel for schedule(dynamic, 65536)
        for (int i = 0; i < base_len; i++) {
            uint32_t lo = E[i] + 1;
            uint32_t hi = E[i + 1];
            if (lo > hi) continue;
            if ((lo & 1) == 0) lo++;
            for (uint32_t m = lo; m <= hi; m += 2) {
                uint32_t idx = m >> 1;
                if (!(sieve[idx >> 3] & (1U << (idx & 7)))) {
                    int r = (int)(m % (uint32_t)q);
                    H[(size_t)r * base_len + i]++;
                }
            }
        }
        char path[512];
        snprintf(path, sizeof(path), "%s/hist1_q%d.bin", out_dir, q);
        FILE *fp = fopen(path, "wb");
        fwrite(H, 1, (size_t)q * (size_t)base_len, fp);
        fclose(fp);
        free(H);
        printf("Saved %s (q=%d, base_len=%d)\n", path, q, base_len);
    }
    free(E9); free(E25); free(E49); free(sieve);
    return 0;
}
