// Recomputation of the HQC v5.1 failure-rate figure under Model 2 (Section 6.1.4 of the
// specification): weight law of the truncated error (Equation (8), sums, truncation),
// block bound of Proposition 6.1.4, and the count over blocks of Equation (9).
//
// Usage: eq9 <set> [outdir]      set = 1, 3 or 5
// Prints a summary; with outdir, writes weights.dat (u, log2 P(u), log2 D(u)) and
// block.dat (j, log2 a_j) for the figures.
//
// All sums have non-negative terms and are evaluated in double precision. The only
// oscillating sum is the Fourier inversion that gives the probability that a tilted
// lattice sum equals its mean (the method the specification names for Equation (8)).

#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static double *LF;                                   // log factorials
static double lC(long n, long k) { return (k < 0 || k > n) ? -INFINITY : LF[n] - LF[k] - LF[n - k]; }
static double l2(double x) { return x > 0 ? log2(x) : -INFINITY; }

int main(int argc, char **argv) {
    int set = argc > 1 ? atoi(argv[1]) : 1;
    const char *out = argc > 2 ? argv[2] : NULL;
    long n, n1, t1, mult, w, wr;
    if (set == 1) { n = 17669; n1 = 46; t1 = 15; mult = 3; w = 67; wr = 76; }
    else if (set == 3) { n = 35851; n1 = 56; t1 = 16; mult = 5; w = 101; wr = 114; }
    else { n = 57637; n1 = 90; t1 = 29; mult = 5; w = 132; wr = 150; }
    long we = wr, d = 64 * mult, bl = 2 * d, N = n1 * bl, ell = n - N, s = w * wr;

    LF = malloc((n + 2) * sizeof(double));
    LF[0] = 0;
    for (long i = 1; i <= n + 1; i++) LF[i] = LF[i - 1] + log((double)i);

    // ---- Step 1a. One integer coordinate of a product: hypergeometric h_j. ----
    enum { J = 48 };
    double h[J];
    for (int j = 0; j < J; j++) h[j] = j <= w ? exp(lC(w, j) + lC(n - w, wr - j) - lC(n, wr)) : 0;
    double ptilde = 0;
    for (int j = 1; j < J; j += 2) ptilde += h[j];
    double pstar = 0.5 * (1 - (1 - 2 * ptilde) * (1 - 2 * ptilde) * (1 - 2.0 * we / n));

    // ---- Step 1b. Equation (8): law of the weight m of t = (integer product) mod 2. ----
    // Pr[m] = C(n,m) [z^s] O(z)^m E(z)^(n-m) / [z^s] H(z)^n, with O, E the odd and even parts of H.
    const int M = 1 << 14;
    double mean_t = n * ptilde, sd_t = sqrt(n * ptilde * (1 - ptilde));
    long mlo = (long)(mean_t - 14 * sd_t), mhi = (long)(mean_t + 14 * sd_t);
    if ((mlo ^ s) & 1) mlo++;                        // m has the parity of s
    long nm = (mhi - mlo) / 2 + 1;
    double *Pt = calloc(nm, sizeof(double));
    double logden = 0;
    {
        double complex acc = 0;
        for (int k = 0; k < M; k++) {
            double th = 2 * M_PI * k / M;
            double complex z = cexp(I * th), v = 0, zp = 1;
            for (int j = 0; j < J; j++) { v += h[j] * zp; zp *= z; }
            acc += cexp(n * clog(v) - I * th * (double)s);
        }
        logden = log(creal(acc) / M);
    }
    for (long q = 0; q < nm; q++) {
        long m = mlo + 2 * q;
        double lo = -6, hi = 6, tau = 0, Ov = 0, Ev = 0;
        for (int it = 0; it < 80; it++) {            // tilt: mean of the sum equals s
            tau = 0.5 * (lo + hi);
            double o = 0, e = 0, o1 = 0, e1 = 0;
            for (int j = 0; j < J; j++) {
                double t = h[j] * exp(tau * j);
                if (j & 1) { o += t; o1 += j * t; } else { e += t; e1 += j * t; }
            }
            double mu = m * o1 / o + (n - m) * e1 / e;
            Ov = o; Ev = e;
            if (mu > s) hi = tau; else lo = tau;
        }
        double ho[J], he[J];
        for (int j = 0; j < J; j++) {
            double t = h[j] * exp(tau * j);
            ho[j] = (j & 1) ? t / Ov : 0;
            he[j] = (j & 1) ? 0 : t / Ev;
        }
        double complex acc = 0;
        for (int k = 0; k < M; k++) {
            double th = 2 * M_PI * k / M;
            double complex z = cexp(I * th), vo = 0, ve = 0, zp = 1;
            for (int j = 0; j < J; j++) { vo += ho[j] * zp; ve += he[j] * zp; zp *= z; }
            acc += cexp(m * clog(vo) + (n - m) * clog(ve) - I * th * (double)s);
        }
        double pr = creal(acc) / M;
        Pt[q] = pr > 0 ? exp(lC(n, m) + m * log(Ov) + (n - m) * log(Ev) - tau * s + log(pr) - logden) : 0;
    }
    double s0 = 0, s1 = 0, s2 = 0;
    for (long q = 0; q < nm; q++) { double m = mlo + 2 * q; s0 += Pt[q]; s1 += m * Pt[q]; s2 += m * m * Pt[q]; }
    printf("HQC-%d  n=%ld  N=%ld  block=%ld  n1=%ld  t1=%ld  s=%ld\n", set, n, N, bl, n1, t1, s);
    printf("ptilde=%.6f  pstar=%.6f\n", ptilde, pstar);
    printf("weight of one product: total mass %.12f  mean %.2f  variance %.1f  (Model 1: %.1f)\n",
           s0, s1 / s0, s2 / s0 - (s1 / s0) * (s1 / s0), n * ptilde * (1 - ptilde));

    // ---- Step 1c. Sums: t1 + t2, then + e; supports of independent uniform-given-weight vectors. ----
    double *Q2 = calloc(n + 1, sizeof(double));
    for (long qa = 0; qa < nm; qa++) {
        if (Pt[qa] == 0) continue;
        long a = mlo + 2 * qa;
        for (long qb = qa; qb < nm; qb++) {
            if (Pt[qb] == 0) continue;
            long b = mlo + 2 * qb;
            double pp = Pt[qa] * Pt[qb] * (qa == qb ? 1 : 2);
            double mi = (double)a * b / n, sdi = sqrt(mi);
            long ilo = (long)(mi - 14 * sdi), ihi = (long)(mi + 14 * sdi);
            if (ilo < 0) ilo = 0;
            if (ihi > a) ihi = a;
            double base = -lC(n, b);
            for (long i = ilo; i <= ihi; i++) Q2[a + b - 2 * i] += pp * exp(lC(a, i) + lC(n - a, b - i) + base);
        }
    }
    double *Q3 = calloc(n + 1, sizeof(double));
    for (long v = 0; v <= n; v++) {
        if (Q2[v] == 0) continue;
        for (long i = 0; i <= we && i <= v; i++) Q3[v + we - 2 * i] += Q2[v] * exp(lC(v, i) + lC(n - v, we - i) - lC(n, we));
    }
    // ---- Step 1d. Truncation to the N coordinates of the code. ----
    double *P = calloc(N + 1, sizeof(double));
    for (long W = 0; W <= n; W++) {
        if (Q3[W] == 0) continue;
        for (long k = 0; k <= ell && k <= W; k++)
            if (W - k <= N) P[W - k] += Q3[W] * exp(lC(N, W - k) + lC(ell, k) - lC(n, W));
    }
    s0 = s1 = s2 = 0;
    for (long u = 0; u <= N; u++) { s0 += P[u]; s1 += u * P[u]; s2 += (double)u * u * P[u]; }
    double meanu = s1 / s0, varu = s2 / s0 - meanu * meanu;
    printf("weight of the truncated error: total mass %.12f  mean %.1f  variance %.1f  (Model 1: mean %.1f variance %.1f)\n",
           s0, meanu, varu, N * pstar, N * pstar * (1 - pstar));
    {
        double tail = 0; int got = 0; double lv[3] = {1e-5, 1e-4, 1e-3}; long qu[3] = {0, 0, 0};
        for (long u = N; u >= 0 && got < 3; u--) { tail += P[u]; while (got < 3 && tail > lv[got]) qu[got++] = u; }
        printf("weights exceeded by 0.1%%, 0.01%%, 0.001%% of the vectors: %ld %ld %ld\n", qu[2], qu[1], qu[0]);
    }

    // ---- Step 2. Proposition 6.1.4: bound A_j on the number of weight-j patterns a block fails on. ----
    // a[v][j] = A_j / C(bl, j). v = 0: two-way ties count 1/2 (specification); v = 1: every tie counts 1;
    // v = 2: the specification's bound without its third term (ties with two codewords at once).
    double a[3][1024];
    for (int v = 0; v < 3; v++)
        for (long j = 0; j <= bl; j++) {
            double tie = 255 * exp(lC(d, d / 2) + lC(d, j - d / 2));
            double closer = 0, pair = 0;
            for (long i = d / 2 + 1; i <= d; i++) closer += exp(lC(d, i) + lC(d, j - i));
            closer *= 255;
            for (long i = 0; i <= d / 2; i++) pair += exp(3 * lC(d / 2, i) + lC(d / 2, j - d + i));
            pair *= 255.0 * 254 / 2;
            double A = v == 0 ? 0.5 * tie + closer + 0.5 * pair : v == 1 ? tie + closer : 0.5 * tie + closer;
            double r = A / exp(lC(bl, j));
            a[v][j] = (r < 1 && j < d) ? r : 1;
            if (j < d / 2) a[v][j] = 0;
        }

    // ---- Step 3. Equation (9): patterns of weight u on which more than t1 blocks fail. ----
    // Count with a reference measure Bernoulli(p0) per bit; D(u) is the ratio to Pr[weight = u].
    double p0 = 0;
    for (int v = 0; v < 3; v++) {
        long K = t1 + 1, umax = (long)(meanu + 26 * sqrt(varu));
        if (umax > N) umax = N;
        double best = 0; long ubest = 0;
        if (v == 0) {                                 // centre the reference measure on the weights that matter
            p0 = (meanu + 5 * sqrt(varu)) / N;
        }
        double *f = calloc(bl + 1, sizeof(double)), *g = calloc(bl + 1, sizeof(double));
        double pblock = 0, pblock1 = 0;
        for (long j = 0; j <= bl; j++) {
            double b = exp(lC(bl, j) + j * log(p0) + (bl - j) * log(1 - p0));
            f[j] = b * a[v][j]; g[j] = b * (1 - a[v][j]);
            double b1 = exp(lC(bl, j) + j * log(pstar) + (bl - j) * log(1 - pstar));
            pblock1 += b1 * a[v][j]; pblock += f[j];
        }
        long jlo = 0, jhi = bl;
        while (f[jlo] + g[jlo] < 1e-80 && jlo < bl) jlo++;
        while (f[jhi] + g[jhi] < 1e-80 && jhi > 0) jhi--;
        double *T = calloc((K + 1) * (umax + 1), sizeof(double)), *Tn = calloc((K + 1) * (umax + 1), sizeof(double));
        T[0] = 1;
        for (long blk = 0; blk < n1; blk++) {
            memset(Tn, 0, (K + 1) * (umax + 1) * sizeof(double));
            long ucap = (blk + 1) * jhi < umax ? (blk + 1) * jhi : umax;
            long uprev = blk * jhi < umax ? blk * jhi : umax;
            for (long k = 0; k <= K && k <= blk; k++) {
                double *src = T + k * (umax + 1), *ok = Tn + k * (umax + 1), *bad = Tn + (k < K ? k + 1 : K) * (umax + 1);
                for (long u = blk * jlo; u <= uprev; u++) {
                    double x = src[u];
                    if (x == 0) continue;
                    long jm = ucap - u < jhi ? ucap - u : jhi;
                    for (long j = jlo; j <= jm; j++) { ok[u + j] += x * g[j]; bad[u + j] += x * f[j]; }
                }
            }
            double *tmp = T; T = Tn; Tn = tmp;
        }
        double dfr = 0, dfr1 = 0;
        double *D = calloc(umax + 1, sizeof(double));
        for (long u = 0; u <= umax; u++) {
            double bu = exp(lC(N, u) + u * log(p0) + (N - u) * log(1 - p0));
            D[u] = bu > 0 ? T[K * (umax + 1) + u] / bu : 0;
            if (D[u] > 1) D[u] = 1;
            double term = P[u] * D[u];
            dfr += term;
            dfr1 += exp(lC(N, u) + u * log(pstar) + (N - u) * log(1 - pstar)) * D[u];
            if (term > best) { best = term; ubest = u; }
        }
        double c = 0; long q05 = 0, q50 = 0, q95 = 0;
        for (long u = 0; u <= umax; u++) {
            c += P[u] * D[u];
            if (!q05 && c > 0.05 * dfr) q05 = u;
            if (!q50 && c > 0.50 * dfr) q50 = u;
            if (!q95 && c > 0.95 * dfr) q95 = u;
        }
        printf("\n%s\n", v == 0 ? "Two-way ties counted 1/2 (Proposition 6.1.4):" : v == 1 ? "Every tie counted as a failure (union bound):" : "Proposition 6.1.4 without its third term:");
        printf("  block failure bound at p*: 2^%.3f = %.4e\n", l2(pblock1), pblock1);
        printf("  failure bound, Model 2 weights:  2^%.2f\n", l2(dfr));
        printf("  failure bound, Model 1 weights:  2^%.2f\n", l2(dfr1));
        printf("  weights carrying the Model 2 sum: 5%% %ld, median %ld, 95%% %ld, largest term at %ld\n", q05, q50, q95, ubest);
        printf("    in standard deviations above the mean: %.2f  %.2f  %.2f\n",
               (q05 - meanu) / sqrt(varu), (q50 - meanu) / sqrt(varu), (q95 - meanu) / sqrt(varu));
        printf("    at the median: log2 P(u) = %.2f, log2 D(u) = %.2f\n", l2(P[q50]), l2(D[q50]));
        {
            double tailP = 0, pm = (double)q50 / N, pb = 0, pbm = 0;
            for (long u = q50; u <= N; u++) tailP += P[u];
            for (long j = 0; j <= bl; j++) {
                pb += exp(lC(bl, j) + j * log(pm) + (bl - j) * log(1 - pm)) * a[v][j];
                pbm += exp(lC(bl, j) + lC(N - bl, q50 - j) - lC(N, q50)) * a[v][j];
            }
            printf("    Pr[weight >= median] = 2^%.2f; mean block weight there %.1f (typical %.1f)\n", l2(tailP), pm * bl, meanu / n1);
            printf("    block failure bound given total weight = median: 2^%.3f = %.4e\n", l2(pbm), pbm);
            printf("    binomial tail with that block bound, C(n1,t1+1) q^(t1+1): 2^%.2f\n",
                   (lC(n1, t1 + 1) + (t1 + 1) * log(pbm)) / log(2));
        }
        if (out && v == 0) {
            char fn[512];
            snprintf(fn, sizeof fn, "%s/weights%d.dat", out, set);
            FILE *F = fopen(fn, "w");
            fprintf(F, "u lp ld lt lb\n");
            for (long u = (long)(meanu - 6 * sqrt(varu)); u <= umax; u++) {
                double lb = (lC(N, u) + u * log(pstar) + (N - u) * log(1 - pstar)) / log(2);
                if (P[u] > 0 && D[u] > 0) fprintf(F, "%ld %.4f %.4f %.4f %.4f\n", u, l2(P[u]), l2(D[u]), l2(P[u] * D[u]), lb);
            }
            fclose(F);
            snprintf(fn, sizeof fn, "%s/block%d.dat", out, set);
            F = fopen(fn, "w");
            fprintf(F, "j la lb\n");
            for (long j = d / 2; j <= d; j++) fprintf(F, "%ld %.4f %.4f\n", j, l2(a[0][j]), l2(a[1][j]));
            fclose(F);
        }
        free(f); free(g); free(T); free(Tn); free(D);
    }
    return 0;
}
