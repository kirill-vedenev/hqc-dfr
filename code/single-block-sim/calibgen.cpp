// Calibration of the inner code with the hypergeometric coordinate law, for any HQC level
// (compile with that level's parameters.h). Each position of a block receives two independent
// integer counts, one per product, each Hyp(n, omega_r, omega) exponentially tilted to a chosen
// mean; the bit is the parity of their sum; the additive noise e flips each position with
// probability omega_e / n. Conditioning on the block sum K removes the tilt, so Pr[wrong | K] is the
// same at every tilt and the samples of all tilts are pooled by realized K.
// Usage: calibgen <calls per tilt> <threads>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <thread>
#include <vector>
#include <mutex>
#include <atomic>
#include <array>
#include <random>
extern "C" {
#include "parameters.h"
#include "code.h"
#include "reed_muller.h"
void reed_solomon_encode(uint64_t *cdw, const uint64_t *msg);
}
using namespace std;
constexpr int n = PARAM_N, L = PARAM_N2, B = PARAM_N1, USED = B * L, OM = PARAM_OMEGA, OMR = PARAM_OMEGA_R, OME = PARAM_OMEGA_E;
constexpr int JMAX = OM, KMAX = 2 * L * JMAX, KW = PARAM_K / 8, RSW = VEC_N1_SIZE_64, CWW = VEC_N1N2_SIZE_64;
static_assert(USED % 64 == 0 && CWW == USED / 64 && PARAM_K % 8 == 0 && PARAM_N1N2 == USED);
struct Rng {
    uint64_t s[4];
    static uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    uint64_t next() { uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17; s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45); return r; }
    double uni() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};
static inline void flip(uint64_t *v, int p) { v[p >> 6] ^= 1ULL << (p & 63); }
static double hyp[JMAX + 1];
static vector<array<double, JMAX + 1>> cdfs; static vector<double> means;
static long callsper; static atomic<size_t> nexttilt{0};
static vector<long> blocks(KMAX + 1), wrong(KMAX + 1); static mutex mu;
static void tilted(double target, array<double, JMAX + 1> &cdf) {
    double lo = -8, hi = 8;
    for (int it = 0; it < 200; it++) { double th = (lo + hi) / 2, Z = 0, m = 0; for (int j = 0; j <= JMAX; j++) { double w = hyp[j] * exp(th * j); Z += w; m += j * w; } if (m / Z < target) lo = th; else hi = th; }
    double th = (lo + hi) / 2, Z = 0; for (int j = 0; j <= JMAX; j++) Z += hyp[j] * exp(th * j);
    double c = 0; for (int j = 0; j <= JMAX; j++) { c += hyp[j] * exp(th * j) / Z; cdf[j] = c; } cdf[JMAX] = 1.0;
}
static void work() {
    Rng r;
    std::random_device rd;
    for (int i = 0; i < 4; i++) r.s[i] = ((uint64_t)rd() << 32) ^ (uint64_t)rd();
    for (int i = 0; i < 16; i++) r.next();
    const double pe = (double)OME / n;
    uint64_t msg[KW], rs[RSW], cw[CWW], word[CWW], dec[RSW];
    vector<long> lb(KMAX + 1), lw(KMAX + 1);
    for (;;) {
        size_t t = nexttilt++; if (t >= cdfs.size()) break;
        const auto &cdf = cdfs[t];
        for (long call = 0; call < callsper; call++) {
            for (int w = 0; w < KW; w++) msg[w] = r.next();
            memset(rs, 0, sizeof rs); reed_solomon_encode(rs, msg);
            memset(cw, 0, sizeof cw); code_encode(cw, msg);
            memcpy(word, cw, sizeof word);
            int K[B];
            for (int b = 0; b < B; b++) {
                int base = b * L, sum = 0;
                for (int c = 0; c < L; c++) { double u1 = r.uni(), u2 = r.uni(); int j1 = 0, j2 = 0; while (cdf[j1] < u1) j1++; while (cdf[j2] < u2) j2++; sum += j1 + j2; if ((j1 + j2) & 1) flip(word, base + c); }
                K[b] = sum;
                int p = -1;
                for (;;) { double u = r.uni(); int skip = (int)floor(log(1 - u) / log(1 - pe)); p += 1 + skip; if (p >= L) break; flip(word, base + p); }
            }
            memset(dec, 0, sizeof dec); reed_muller_decode(dec, word);
            const uint8_t *d = (const uint8_t *)dec, *c = (const uint8_t *)rs;
            for (int b = 0; b < B; b++) { lb[K[b]]++; lw[K[b]] += d[b] != c[b]; }
        }
        fprintf(stderr, "tilt %zu (mean %.4f) done\n", t, means[t]);
    }
    lock_guard<mutex> g(mu); for (int k = 0; k <= KMAX; k++) { blocks[k] += lb[k]; wrong[k] += lw[k]; }
}
int main(int argc, char **argv) {
    callsper = argc > 1 ? atol(argv[1]) : 1000000; int th = argc > 2 ? atoi(argv[2]) : 8;
    for (int j = 0; j <= JMAX; j++) {   // Hyp(n, OMR marked, OM draws)
        if (j > OMR) { hyp[j] = 0; continue; }
        double lp = lgamma(OMR + 1) - lgamma(j + 1) - lgamma(OMR - j + 1) + lgamma(n - OMR + 1) - lgamma(OM - j + 1) - lgamma(n - OMR - OM + j + 1) - (lgamma(n + 1) - lgamma(OM + 1) - lgamma(n - OM + 1));
        hyp[j] = exp(lp);
    }
    double mean = 0, par = 0; for (int j = 0; j <= JMAX; j++) { mean += j * hyp[j]; par += (j & 1 ? -1 : 1) * hyp[j]; }
    printf("# level n=%d L=%d B=%d omega=%d omega_r=%d omega_e=%d: Hyp mean %.6f, E(-1)^N %.6f, implied p* %.6f, mean block load %.2f\n", n, L, B, OM, OMR, OME, mean, par, (1 - (1 - 2.0 * OME / n) * par * par) / 2, 2 * mean * L);
    const double fac[] = {0.69, 0.80, 0.90, 1.00, 1.09, 1.20, 1.30, 1.40, 1.51, 1.61, 1.73, 1.87, 2.01, 2.15};
    for (double f : fac) { array<double, JMAX + 1> c; tilted(f * mean, c); cdfs.push_back(c); means.push_back(f * mean); }
    vector<thread> ts; for (int i = 0; i < th; i++) ts.emplace_back(work); for (auto &t : ts) t.join();
    printf("# K blocks wrong q\n");
    for (int k = 0; k <= KMAX; k++) if (blocks[k] > 0) printf("%d %ld %ld %.6e\n", k, blocks[k], wrong[k], wrong[k] / (double)blocks[k]);
    return 0;
}
