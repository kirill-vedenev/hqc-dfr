/*
 * fourier_bounds.c
 *
 * Interval-certified rigorous bounds on single-frequency Fourier tail
 * probabilities for HQC-1 (n = 17669, omega = 67, omega_r = 76):
 *
 *   1. Two-sided bounds on Pr[|N_hat(f)| >= A] (cyclic noise) via:
 *        - cyclic shift symmetry (Lemma 1),
 *        - smoothed Abel inversion with discrete-angle error bound (Lemma 2),
 *        - exact tilted generating-function DP on quantized cosines (Lemma 3),
 *        - monotone stochastic-dominance reduction across 4 factors (Lemma 4).
 *
 *   2. Upper bound on Pr[|N_{M2,hat}(f)| >= A] (Model 2) via:
 *        - I_0-Markov inequality + phase-shift Lipschitz factor e^{2*kappa*pi*W/n},
 *        - bivariate exponential tilting of i.i.d. Hyp(n, omega, omega_r),
 *        - elementary characteristic-function bound Pr[sum H_tilde = W] <= e^{-S_0} I_0(S_0),
 *        - certified evaluation of Pr[sum H = W] = [z^W] M_H(z)^n by repeated squaring.
 *
 * Floating-point certification:
 *   - All scalar bounds, transcendental calls, Abel kernels, stochastic-dominance
 *     measures, product convolutions, and Model 2 polynomial exponentiation use
 *     conservative outward-rounded interval arithmetic (lo <= exact <= hi).
 *   - Inside the nonnegative DP convolution, every kept entry satisfies >= 1e-24 and
 *     every kept binomial weight satisfies >= 1e-22, so products are >= 1e-46 >> DBL_MIN
 *     (zero subnormal underflow). Higham's nonnegative rounding bound (1 +- u)^depth
 *     combined with exact L1 mass-drop tracking (e_drop) certifies the final PMF
 *     interval [pmf_lo, pmf_hi] rigorously while allowing branchless SIMD execution.
 *
 * Compile (strict IEEE-754, NO -ffast-math):
 *   cc -O3 -pthread -o fourier_bounds fourier_bounds.c -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <pthread.h>
#include <time.h>

/* Conservative outward rounding constants for IEEE-754 binary64 (u = 2^-53). */
#define UNIT_U   (1.1102230246251565e-16)
#define MUL_DN   (1.0 - 4.0 * UNIT_U)
#define MUL_UP   (1.0 + 4.0 * UNIT_U)
#define LIBM_DN  (1.0 - 1e-12)
#define LIBM_UP  (1.0 + 1e-12)
#define LIBM_ABS 1e-12
#define SUB_EPS  1e-305
#define SUB_CUT  1e-290
#define EXP_M700_UP 1e-303 /* strictly > exp(-700) ~ 9.86e-305 */

typedef struct {
    double lo;
    double hi;
} iv_t;

static inline iv_t iv_make(double lo, double hi) {
    iv_t r = { lo, hi };
    return r;
}

static inline double nn_add_lo(double a, double b) { return (a + b) * MUL_DN; }
static inline double nn_add_hi(double a, double b) { return (a + b) * MUL_UP; }
static inline double nn_mul_lo(double a, double b) {
    if (a <= 0.0 || b <= 0.0) return 0.0;
    double p = a * b;
    return (p < SUB_CUT) ? 0.0 : p * MUL_DN;
}
static inline double nn_mul_hi(double a, double b) {
    if (a <= 0.0 || b <= 0.0) return 0.0;
    return (a * b) * MUL_UP + SUB_EPS;
}
static inline double nn_div_lo(double a, double b) {
    if (a <= 0.0) return 0.0;
    double q = a / b;
    return (q < SUB_CUT) ? 0.0 : q * MUL_DN;
}
static inline double nn_div_hi(double a, double b) {
    if (a <= 0.0) return 0.0;
    return (a / b) * MUL_UP + SUB_EPS;
}

static inline iv_t iv_add_nn(iv_t a, iv_t b) { return iv_make(nn_add_lo(a.lo, b.lo), nn_add_hi(a.hi, b.hi)); }
static inline iv_t iv_mul_nn(iv_t a, iv_t b) { return iv_make(nn_mul_lo(a.lo, b.lo), nn_mul_hi(a.hi, b.hi)); }
static inline iv_t iv_div_nn(iv_t a, iv_t b) { return iv_make(nn_div_lo(a.lo, b.hi), nn_div_hi(a.hi, b.lo)); }

static inline iv_t iv_add_signed(iv_t a, iv_t b) {
    double lo = a.lo + b.lo;
    double hi = a.hi + b.hi;
    lo = (lo >= 0.0) ? lo * MUL_DN : lo * MUL_UP;
    hi = (hi >= 0.0) ? hi * MUL_UP : hi * MUL_DN;
    return iv_make(lo - 1e-300, hi + 1e-300);
}
static inline iv_t iv_sub_signed(iv_t a, iv_t b) {
    return iv_add_signed(a, iv_make(-b.hi, -b.lo));
}
static inline iv_t iv_exp(iv_t a) {
    double lo = exp(a.lo);
    double hi = exp(a.hi);
    lo = (lo < SUB_CUT) ? 0.0 : lo * LIBM_DN;
    hi = hi * LIBM_UP + SUB_EPS;
    return iv_make(lo, hi);
}
static inline iv_t iv_log_pos(iv_t a) {
    double lo = log(a.lo);
    double hi = log(a.hi);
    lo = (lo >= 0.0) ? lo * LIBM_DN : lo * LIBM_UP;
    hi = (hi >= 0.0) ? hi * LIBM_UP : hi * LIBM_DN;
    return iv_make(lo - LIBM_ABS, hi + LIBM_ABS);
}

static inline iv_t iv_div_int(int m, int L) {
    if (m == 0) return iv_make(0.0, 0.0);
    if (m ==  L) return iv_make( 1.0,  1.0);
    if (m == -L) return iv_make(-1.0, -1.0);
    if (m > 0) return iv_make(nn_div_lo((double)m, (double)L), nn_div_hi((double)m, (double)L));
    return iv_make(-nn_div_hi((double)(-m), (double)L), -nn_div_lo((double)(-m), (double)L));
}

static inline iv_t cert_cos_angle(int j, int n) {
    if (j == 0) return iv_make(1.0, 1.0);
    double ang = (2.0 * M_PI * (double)j) / (double)n;
    double c = cos(ang);
    double lo = c - LIBM_ABS;
    double hi = c + LIBM_ABS;
    if (lo < -1.0) lo = -1.0;
    if (hi >  1.0) hi =  1.0;
    return iv_make(lo, hi);
}

static iv_t cert_log_binom(int n, int w) {
    iv_t s = iv_make(0.0, 0.0);
    for (int i = 0; i < w; i++) {
        iv_t num = iv_log_pos(iv_make((double)(n - i), (double)(n - i)));
        iv_t den = iv_log_pos(iv_make((double)(i + 1), (double)(i + 1)));
        s = iv_add_signed(s, iv_sub_signed(num, den));
    }
    return s;
}

static iv_t cert_I0_scaled(double x) {
    double half_x = 0.5 * x;
    int m_max = (int)ceil(x) + 60;
    if (m_max < 80) m_max = 80;
    double *log_lo = (double *)malloc((size_t)(m_max + 1) * sizeof(double));
    double *log_hi = (double *)malloc((size_t)(m_max + 1) * sizeof(double));
    iv_t lhx = (x > 0.0) ? iv_log_pos(iv_make(half_x, half_x)) : iv_make(-1e300, -1e300);
    iv_t cur = iv_make(-x, -x);
    log_lo[0] = cur.lo;
    log_hi[0] = cur.hi;
    double max_hi = cur.hi;
    for (int m = 1; m <= m_max; m++) {
        if (x == 0.0) {
            log_lo[m] = -1e300;
            log_hi[m] = -1e300;
            continue;
        }
        iv_t lm = iv_log_pos(iv_make((double)m, (double)m));
        iv_t diff = iv_sub_signed(lhx, lm);
        iv_t step = iv_add_signed(diff, diff);
        cur = iv_add_signed(cur, step);
        log_lo[m] = cur.lo;
        log_hi[m] = cur.hi;
        if (cur.hi > max_hi) max_hi = cur.hi;
    }
    double ratio_hi = nn_div_hi(nn_mul_hi(half_x, half_x),
                                nn_mul_lo((double)(m_max + 1), (double)(m_max + 1)));
    double one_minus_r_lo = iv_sub_signed(iv_make(1.0, 1.0), iv_make(ratio_hi, ratio_hi)).lo;
    double tail_mult = (one_minus_r_lo > 0.05) ? nn_div_hi(ratio_hi, one_minus_r_lo) : 1e300;

    double sum_lo = 0.0, sum_hi = 0.0;
    for (int m = 0; m <= m_max; m++) {
        iv_t dm = iv_sub_signed(iv_make(log_lo[m], log_hi[m]), iv_make(max_hi, max_hi));
        if (dm.hi < -700.0) {
            sum_hi = nn_add_hi(sum_hi, EXP_M700_UP);
            continue;
        }
        iv_t t = iv_exp(dm);
        sum_lo = nn_add_lo(sum_lo, t.lo);
        sum_hi = nn_add_hi(sum_hi, t.hi);
    }
    if (x > 0.0) {
        iv_t dlast = iv_sub_signed(iv_make(log_lo[m_max], log_hi[m_max]), iv_make(max_hi, max_hi));
        if (dlast.hi >= -700.0) {
            iv_t tlast = iv_exp(dlast);
            sum_hi = nn_add_hi(sum_hi, nn_mul_hi(tlast.hi, tail_mult));
        } else {
            sum_hi = nn_add_hi(sum_hi, nn_mul_hi(EXP_M700_UP, tail_mult));
        }
    }
    iv_t scale = iv_exp(iv_make(max_hi, max_hi));
    iv_t res = iv_mul_nn(iv_make(sum_lo, sum_hi), scale);
    free(log_lo);
    free(log_hi);
    return res;
}

static iv_t cert_H_kernel(double x, double r, double delta) {
    iv_t rmd = iv_sub_signed(iv_make(r, r), iv_make(delta, delta));
    if (rmd.lo < 0.0) rmd.lo = 0.0;
    if (rmd.hi < 0.0) rmd.hi = 0.0;
    if (x <= rmd.lo) return iv_make(0.0, 0.0);
    double u1 = (r < x) ? r : x;
    double q1_lo = nn_div_lo(u1, x);
    double q1_hi = nn_div_hi(u1, x);
    if (q1_lo > 1.0) q1_lo = 1.0;
    if (q1_hi > 1.0) q1_hi = 1.0;
    double q2_lo = nn_div_lo(rmd.lo, x);
    double q2_hi = (x <= rmd.hi) ? 1.0 : nn_div_hi(rmd.hi, x);
    if (q2_lo > 1.0) q2_lo = 1.0;
    if (q2_hi > 1.0) q2_hi = 1.0;

    double a1_lo = (u1 == x) ? (M_PI * 0.5 - LIBM_ABS) : (asin(q1_lo) - LIBM_ABS);
    double a1_hi = (u1 == x) ? (M_PI * 0.5 + LIBM_ABS) : (asin(q1_hi) + LIBM_ABS);
    double a2_lo = asin(q2_lo) - LIBM_ABS;
    double a2_hi = asin(q2_hi) + LIBM_ABS;
    if (a2_lo < 0.0) a2_lo = 0.0;

    double diff_lo = iv_sub_signed(iv_make(a1_lo, a1_lo), iv_make(a2_hi, a2_hi)).lo;
    if (diff_lo < 0.0) diff_lo = 0.0;
    double diff_hi = iv_sub_signed(iv_make(a1_hi, a1_hi), iv_make(a2_lo, a2_lo)).hi;
    if (diff_hi < 0.0) diff_hi = 0.0;

    iv_t pref = iv_div_nn(iv_make(nn_mul_lo(2.0, x), nn_mul_hi(2.0, x)),
                          iv_make(delta, delta));
    return iv_mul_nn(pref, iv_make(diff_lo, diff_hi));
}

/* =========================================================================
 * PART 1: FAST HIGHAM-CERTIFIED NONNEGATIVE TILTED DP
 * ========================================================================= */

typedef struct {
    int n;
    int w;
    int L;
    double kappa;
    int num_bins;
    const int *bin_m;
    const int *bin_N;
    iv_t log_bnw;
    double *log_lo;
    double *log_hi;
    double max_rel_width;
    double e_drop_total;
    double fac_err;
} tilt_job_t;

static void *run_tilt_dp(void *arg) {
    tilt_job_t *job = (tilt_job_t *)arg;
    const int w = job->w;
    const int L = job->L;
    const double kappa = job->kappa;
    const int num_bins = job->num_bins;
    const int *bin_m = job->bin_m;
    const int *bin_N = job->bin_N;

    /* Choose T so E[W_tilde] ~ w. Any T > 0 gives an exact algebraic identity. */
    double lo_logT = -kappa - 12.0, hi_logT = 12.0;
    for (int it = 0; it < 80; it++) {
        double mid = 0.5 * (lo_logT + hi_logT);
        double T_try = exp(mid);
        double s = 0.0;
        for (int b = 0; b < num_bins; b++) {
            double u = T_try * exp(kappa * (double)bin_m[b] / (double)L);
            s += (double)bin_N[b] * (u / (1.0 + u));
        }
        if (s < (double)w) lo_logT = mid;
        else hi_logT = mid;
    }
    double T_exact = exp(0.5 * (lo_logT + hi_logT));
    iv_t iv_logT = iv_log_pos(iv_make(T_exact, T_exact));

    iv_t log_Z = iv_make(0.0, 0.0);
    int k_offset = w * L;
    int K_size = 2 * w * L + 1;

    size_t grid_elems = (size_t)(w + 1) * (size_t)K_size;
    double *dp = (double *)calloc(grid_elems, sizeof(double));
    if (!dp) {
        fprintf(stderr, "OOM allocating DP buffer (%zu doubles)\n", grid_elems);
        exit(1);
    }
    dp[k_offset] = 1.0;

    int *row_lo = (int *)malloc((size_t)(w + 1) * sizeof(int));
    int *row_hi = (int *)malloc((size_t)(w + 1) * sizeof(int));
    for (int a = 0; a <= w; a++) { row_lo[a] = K_size; row_hi[a] = -1; }
    row_lo[0] = k_offset;
    row_hi[0] = k_offset;

    /* Order bins by increasing |m| so active k-windows stay narrow for most steps. */
    int *order = (int *)malloc((size_t)num_bins * sizeof(int));
    for (int b = 0; b < num_bins; b++) order[b] = b;
    for (int i = 0; i < num_bins - 1; i++) {
        int best = i;
        int ab = abs(bin_m[order[i]]);
        for (int j = i + 1; j < num_bins; j++) {
            int aj = abs(bin_m[order[j]]);
            if (aj < ab) { ab = aj; best = j; }
        }
        int tmp = order[i]; order[i] = order[best]; order[best] = tmp;
    }

    const double TAU_D  = 1e-22;
    const double TAU_DP = 1e-24;
    double fac_lo = 1.0, fac_hi = 1.0;
    double e_drop = 0.0;
    iv_t bd_arr[512];
    double bd_mid[512];

    for (int bi = 0; bi < num_bins; bi++) {
        int b = order[bi];
        int m = bin_m[b];
        int Nm = bin_N[b];
        int d_max = (w < Nm) ? w : Nm;
        if (d_max >= 512) { fprintf(stderr, "bd_arr overflow\n"); exit(1); }

        double arg_c = kappa * (double)m / (double)L;
        iv_t arg_iv = iv_make(arg_c - 1e-13 * fabs(arg_c) - 1e-16,
                              arg_c + 1e-13 * fabs(arg_c) + 1e-16);
        iv_t u = iv_mul_nn(iv_make(T_exact, T_exact), iv_exp(arg_iv));
        iv_t one_plus_u = iv_add_nn(iv_make(1.0, 1.0), u);
        iv_t one_minus_q = iv_div_nn(iv_make(1.0, 1.0), one_plus_u);

        iv_t l1u = iv_log_pos(one_plus_u);
        log_Z = iv_add_signed(log_Z, iv_make(nn_mul_lo((double)Nm, l1u.lo),
                                             nn_mul_hi((double)Nm, l1u.hi)));

        iv_t p0 = iv_make(1.0, 1.0);
        for (int t = 0; t < Nm; t++) p0 = iv_mul_nn(p0, one_minus_q);
        bd_arr[0] = p0;
        for (int d = 1; d <= d_max; d++) {
            iv_t fac = iv_div_nn(iv_make((double)(Nm - d + 1), (double)(Nm - d + 1)),
                                 iv_make((double)d, (double)d));
            bd_arr[d] = iv_mul_nn(iv_mul_nn(bd_arr[d - 1], fac), u);
        }

        int d_keep = d_max;
        double tail_d = 0.0;
        while (d_keep > 0 && bd_arr[d_keep].hi < TAU_D) {
            tail_d = nn_add_hi(tail_d, bd_arr[d_keep].hi);
            d_keep--;
        }
        double ratio_max = 1.0;
        for (int d = 0; d <= d_keep; d++) {
            bd_mid[d] = 0.5 * (bd_arr[d].lo + bd_arr[d].hi);
            if (bd_arr[d].lo <= 0.0 || bd_mid[d] < TAU_D) {
                fprintf(stderr, "ERROR: kept bd_arr[%d] below TAU_D at bin m=%d (lo=%.3e, mid=%.3e)\n",
                        d, m, bd_arr[d].lo, bd_mid[d]);
                exit(1);
            }
            double r1 = nn_div_hi(bd_arr[d].hi, bd_mid[d]);
            double r2 = nn_div_hi(bd_mid[d], bd_arr[d].lo);
            if (r1 > ratio_max) ratio_max = r1;
            if (r2 > ratio_max) ratio_max = r2;
        }

        double cur_sum_raw = 0.0;
        double pruned_raw = 0.0;
        for (int a = 0; a <= w; a++) {
            int rlo = row_lo[a], rhi = row_hi[a];
            if (rlo > rhi) continue;
            double *s = dp + (size_t)a * (size_t)K_size;
            int nlo = K_size, nhi = -1;
            for (int k = rlo; k <= rhi; k++) {
                double v = s[k];
                if (v == 0.0) continue;
                if (v < TAU_DP) {
                    pruned_raw = nn_add_hi(pruned_raw, v);
                    s[k] = 0.0;
                } else {
                    cur_sum_raw = nn_add_hi(cur_sum_raw, v);
                    if (k < nlo) nlo = k;
                    if (k > nhi) nhi = k;
                }
            }
            row_lo[a] = nlo;
            row_hi[a] = nhi;
        }
        if (pruned_raw > 0.0) e_drop = nn_add_hi(e_drop, nn_mul_hi(pruned_raw, fac_hi));
        if (tail_d > 0.0) {
            double cur_mass_hi = nn_mul_hi(cur_sum_raw, fac_hi);
            e_drop = nn_add_hi(e_drop, nn_mul_hi(cur_mass_hi, tail_d));
        }

        /* In-place reverse-a convolution (a = w down to 0):
         * For each row a: first scale dp[a] by bd_mid[0] (d=0), wait -- NO!
         * If we go a = w down to 0:
         *   for a = w down to 0:
         *     dp[a][k] = dp[a][k] * bd_mid[0] + sum_{d=1..min(a, d_keep)} dp[a-d][k - d*m] * bd_mid[d]!
         * Notice when computing row a from rows a-d (strictly smaller!), rows 0..a-1 have NOT been
         * touched yet! So updating row a in-place is 100% exact with ZERO temporary buffer!
         */
        const double b0 = bd_mid[0];
        for (int a = w; a >= 0; a--) {
            double *restrict dst = dp + (size_t)a * (size_t)K_size;
            int old_lo = row_lo[a], old_hi = row_hi[a];
            /* Scale existing row a by b0 */
            if (old_lo <= old_hi) {
                for (int k = old_lo; k <= old_hi; k++) dst[k] *= b0;
            }
            int new_lo = old_lo, new_hi = old_hi;
            int d_lim = (a < d_keep) ? a : d_keep;
            for (int d = 1; d <= d_lim; d++) {
                int sa = a - d;
                int slo = row_lo[sa], shi = row_hi[sa];
                if (slo > shi) continue;
                int shift = d * m;
                const double bval = bd_mid[d];
                const double *restrict src = dp + (size_t)sa * (size_t)K_size;
                double *restrict dsh = dst + shift;
                for (int k = slo; k <= shi; k++) {
                    dsh[k] += src[k] * bval;
                }
                if (slo + shift < new_lo) new_lo = slo + shift;
                if (shi + shift > new_hi) new_hi = shi + shift;
            }
            row_lo[a] = new_lo;
            row_hi[a] = new_hi;
        }

        double rnd_up = nn_add_hi(1.0, nn_mul_hi((double)(d_keep + 2), 3.0 * UNIT_U));
        double step_up = nn_mul_hi(ratio_max, rnd_up);
        double step_dn = nn_div_lo(1.0, step_up);
        fac_hi = nn_mul_hi(fac_hi, step_up);
        fac_lo = nn_mul_lo(fac_lo, step_dn);
    }

    iv_t wlogT = iv_make(
        (iv_logT.lo >= 0.0) ? nn_mul_lo((double)w, iv_logT.lo) : -nn_mul_hi((double)w, -iv_logT.lo),
        (iv_logT.hi >= 0.0) ? nn_mul_hi((double)w, iv_logT.hi) : -nn_mul_lo((double)w, -iv_logT.hi)
    );
    iv_t log_scale = iv_sub_signed(iv_sub_signed(log_Z, wlogT), job->log_bnw);

    const double *pmf = dp + (size_t)w * (size_t)K_size;
    double max_rel = 0.0;
    for (int idx = 0; idx < K_size; idx++) {
        int k = idx - k_offset;
        double shift_c = kappa * (double)k / (double)L;
        iv_t shift_iv = iv_make(shift_c - 1e-13 * fabs(shift_c) - 1e-16,
                                shift_c + 1e-13 * fabs(shift_c) + 1e-16);
        iv_t base = iv_sub_signed(log_scale, shift_iv);

        double raw = (idx < row_lo[w] || idx > row_hi[w]) ? 0.0 : pmf[idx];
        double p_hi = nn_add_hi(nn_mul_hi(raw, fac_hi), e_drop);
        if (p_hi > 1.0) p_hi = 1.0;
        double p_lo = nn_mul_lo(raw, fac_lo);

        if (p_hi <= 0.0) {
            job->log_lo[idx] = -1e300;
            job->log_hi[idx] = -1e300;
        } else {
            iv_t lp_hi = iv_log_pos(iv_make(p_hi, p_hi));
            job->log_hi[idx] = iv_add_signed(base, lp_hi).hi;
            if (p_lo > 0.0) {
                iv_t lp_lo = iv_log_pos(iv_make(p_lo, p_lo));
                job->log_lo[idx] = iv_add_signed(base, lp_lo).lo;
                if (p_lo > 1e-12) {
                    double rw = (p_hi / p_lo) - 1.0;
                    if (rw > max_rel) max_rel = rw;
                }
            } else {
                job->log_lo[idx] = -1e300;
            }
        }
    }
    job->max_rel_width = max_rel;
    job->e_drop_total = e_drop;
    job->fac_err = (fac_hi / fac_lo) - 1.0;

    free(dp);
    free(row_lo); free(row_hi); free(order);
    return NULL;
}

typedef struct {
    int n, w, L, k_offset;
    double eps_total;
    const double *log_pmf_lo;
    const double *log_pmf_hi;
    const double *r_grid;
    int r_start, r_end;
    const double *delta_list;
    int num_deltas;
    double *out_log_Flo;
    double *out_log_Fhi;
} abel_job_t;

static void *run_abel_range(void *arg) {
    abel_job_t *j = (abel_job_t *)arg;
    const int n = j->n, w = j->w, L = j->L, k_offset = j->k_offset;
    const double eps_total = j->eps_total;
    const double *log_pmf_lo = j->log_pmf_lo;
    const double *log_pmf_hi = j->log_pmf_hi;
    const double *r_grid = j->r_grid;

    for (int ri = j->r_start; ri < j->r_end; ri++) {
        double r = r_grid[ri];
        if (r >= (double)w) {
            j->out_log_Flo[ri] = -1e300;
            j->out_log_Fhi[ri] = -1e300;
            continue;
        }
        double best_lo = -1e300;
        double best_hi = 0.0;

        for (int di = 0; di < j->num_deltas; di++) {
            double d_eff = j->delta_list[di];
            if (d_eff >= 0.5 * r) d_eff = 0.5 * r;
            if (d_eff <= 0.0) continue;

            /* LOWER BOUND: Pr[R >= r] >= E[H_{r_lb, d_eff}^-(X_under)] / (1 + 2*M_lb/n),
             * where r_lb = nn_add_hi(r, d_eff) guarantees exact r_lb - d_eff >= r!
             */
            double r_lb = nn_add_hi(r, d_eff);
            if (r_lb < (double)w) {
                iv_t M_lb = cert_H_kernel(r_lb, r_lb, d_eff);
                double log_M_lb = log(M_lb.hi);
                double denom_hi = nn_add_hi(1.0, nn_div_hi(nn_mul_hi(2.0, M_lb.hi), (double)n));
                int k_start = (int)floor((r_lb - d_eff - eps_total) * (double)L) - 2;
                if (k_start < -w * L) k_start = -w * L;
                double max_lv = -1e300;
                int k_peak = (int)round(r_lb * (double)L);
                if (k_peak >= k_start && k_peak <= w * L && log_pmf_lo[k_peak + k_offset] > -1e200) {
                    max_lv = log_pmf_lo[k_peak + k_offset] - 2.0;
                }
                for (int k = k_start; k <= w * L; k++) {
                    double lpk = log_pmf_lo[k + k_offset];
                    if (lpk <= -1e200 || lpk + log_M_lb < max_lv - 50.0) continue;
                    iv_t xk = iv_div_int(k, L);
                    double x_lo = xk.lo;
                    double x_hi = iv_add_signed(xk, iv_make(eps_total, eps_total)).hi;
                    iv_t H1 = cert_H_kernel(x_lo, r_lb, d_eff);
                    iv_t H2 = cert_H_kernel(x_hi, r_lb, d_eff);
                    double h_lo = (H1.lo < H2.lo) ? H1.lo : H2.lo;
                    if (h_lo <= 0.0) continue;
                    double lv = lpk + log(h_lo);
                    if (lv > max_lv) max_lv = lv;
                }
                if (max_lv > -1e200) {
                    double sum_lo = 0.0;
                    for (int k = k_start; k <= w * L; k++) {
                        double lpk = log_pmf_lo[k + k_offset];
                        if (lpk <= -1e200 || lpk + log_M_lb < max_lv - 50.0) continue;
                        iv_t xk = iv_div_int(k, L);
                        double x_lo = xk.lo;
                        double x_hi = iv_add_signed(xk, iv_make(eps_total, eps_total)).hi;
                        iv_t H1 = cert_H_kernel(x_lo, r_lb, d_eff);
                        iv_t H2 = cert_H_kernel(x_hi, r_lb, d_eff);
                        double h_lo = (H1.lo < H2.lo) ? H1.lo : H2.lo;
                        if (h_lo <= 0.0) continue;
                        iv_t lv = iv_add_signed(iv_make(lpk, lpk), iv_log_pos(iv_make(h_lo, h_lo)));
                        double dl = iv_sub_signed(lv, iv_make(max_lv, max_lv)).lo;
                        if (dl < -50.0) continue;
                        sum_lo = nn_add_lo(sum_lo, iv_exp(iv_make(dl, dl)).lo);
                    }
                    if (sum_lo > 0.0) {
                        iv_t ls = iv_add_signed(iv_make(max_lv, max_lv), iv_log_pos(iv_make(sum_lo, sum_lo)));
                        double val_lo = iv_sub_signed(ls, iv_log_pos(iv_make(denom_hi, denom_hi))).lo;
                        if (val_lo > best_lo) best_lo = val_lo;
                    }
                }
            }

            /* UPPER BOUND: Pr[R >= r] <= E[H_{r, d_eff}^+(X_under)] / (1 - 2*M_ub/n) */
            iv_t M_ub = cert_H_kernel(r, r, d_eff);
            double log_M_ub = iv_log_pos(M_ub).hi;
            double ratio_n = nn_div_hi(nn_mul_hi(2.0, M_ub.hi), (double)n);
            if (ratio_n < 0.99) {
                double denom_lo = iv_sub_signed(iv_make(1.0, 1.0), iv_make(ratio_n, ratio_n)).lo;
                int k_start = (int)floor((r - d_eff - eps_total) * (double)L) - 2;
                if (k_start < -w * L) k_start = -w * L;
                double max_lv = -1e300;
                for (int k = k_start; k <= w * L; k++) {
                    double lpk = log_pmf_hi[k + k_offset];
                    if (lpk <= -1e200) continue;
                    if (lpk + log_M_ub < max_lv - 50.0) continue;
                    iv_t xk = iv_div_int(k, L);
                    double x_lo = xk.lo;
                    double x_hi = iv_add_signed(xk, iv_make(eps_total, eps_total)).hi;
                    double h_hi;
                    if (x_lo <= r && r <= x_hi) h_hi = M_ub.hi;
                    else {
                        iv_t H1 = cert_H_kernel(x_lo, r, d_eff);
                        iv_t H2 = cert_H_kernel(x_hi, r, d_eff);
                        h_hi = (H1.hi > H2.hi) ? H1.hi : H2.hi;
                    }
                    if (h_hi <= 0.0) continue;
                    double lv = lpk + log(h_hi);
                    if (lv > max_lv) max_lv = lv;
                }
                if (max_lv > -1e200) {
                    double sum_hi = 0.0;
                    for (int k = k_start; k <= w * L; k++) {
                        double lpk = log_pmf_hi[k + k_offset];
                        if (lpk <= -1e200) continue;
                        if (lpk + log_M_ub < max_lv - 45.0) {
                            iv_t lv_ub = iv_add_signed(iv_make(lpk, lpk), iv_make(log_M_ub, log_M_ub));
                            double d = iv_sub_signed(lv_ub, iv_make(max_lv, max_lv)).hi;
                            if (d < -700.0) sum_hi = nn_add_hi(sum_hi, EXP_M700_UP);
                            else sum_hi = nn_add_hi(sum_hi, iv_exp(iv_make(d, d)).hi);
                            continue;
                        }
                        iv_t xk = iv_div_int(k, L);
                        double x_lo = xk.lo;
                        double x_hi = iv_add_signed(xk, iv_make(eps_total, eps_total)).hi;
                        double h_hi;
                        if (x_lo <= r && r <= x_hi) h_hi = M_ub.hi;
                        else {
                            iv_t H1 = cert_H_kernel(x_lo, r, d_eff);
                            iv_t H2 = cert_H_kernel(x_hi, r, d_eff);
                            h_hi = (H1.hi > H2.hi) ? H1.hi : H2.hi;
                        }
                        if (h_hi <= 0.0) continue;
                        iv_t lv = iv_add_signed(iv_make(lpk, lpk), iv_log_pos(iv_make(h_hi, h_hi)));
                        double dh = iv_sub_signed(lv, iv_make(max_lv, max_lv)).hi;
                        if (dh < -700.0) sum_hi = nn_add_hi(sum_hi, EXP_M700_UP);
                        else sum_hi = nn_add_hi(sum_hi, iv_exp(iv_make(dh, dh)).hi);
                    }
                    iv_t ls = iv_add_signed(iv_make(max_lv, max_lv), iv_log_pos(iv_make(sum_hi, sum_hi)));
                    double val_hi = iv_sub_signed(ls, iv_log_pos(iv_make(denom_lo, denom_lo))).hi;
                    if (val_hi < best_hi) best_hi = val_hi;
                }
            }
        }
        j->out_log_Flo[ri] = best_lo;
        j->out_log_Fhi[ri] = best_hi;
    }
    return NULL;
}

/* Struct to run DP for both w and wr simultaneously across all cores! */
typedef struct {
    int n, w, L, num_tilts, num_r, num_deltas;
    const double *kappas;
    const double *r_grid;
    const double *delta_list;
    double *log_Flo;
    double *log_Fhi;
    double eps_cos;
} factor_task_t;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void prepare_bins(int n, int w, int L, int **bin_m_out, int **bin_N_out, int *num_bins_out, double *eps_out) {
    int *counts = (int *)calloc((size_t)(2 * L + 3), sizeof(int));
    double max_res = 0.0;
    for (int j = 0; j < n; j++) {
        iv_t cj = cert_cos_angle(j, n);
        int mj = (j == 0) ? L : (int)floor((double)L * cj.lo);
        if (mj < -L) mj = -L;
        if (mj >  L) mj =  L;
        while (mj > -L && iv_div_int(mj, L).hi > cj.lo) mj--;
        double res = iv_sub_signed(iv_make(cj.hi, cj.hi), iv_div_int(mj, L)).hi;
        if (res > max_res) max_res = res;
        counts[mj + L + 1]++;
    }
    *eps_out = nn_mul_hi((double)w, max_res);
    int num_bins = 0;
    int *bin_m = (int *)malloc((size_t)(2 * L + 3) * sizeof(int));
    int *bin_N = (int *)malloc((size_t)(2 * L + 3) * sizeof(int));
    for (int idx = 0; idx < 2 * L + 3; idx++) {
        if (counts[idx] > 0) {
            bin_m[num_bins] = idx - L - 1;
            bin_N[num_bins] = counts[idx];
            num_bins++;
        }
    }
    free(counts);
    *bin_m_out = bin_m;
    *bin_N_out = bin_N;
    *num_bins_out = num_bins;
}

static void finish_single_factor_abel(
    int n, int w, int L, double eps_total,
    tilt_job_t *jobs, int num_tilts,
    const double *r_grid, int num_r,
    const double *delta_list, int num_deltas,
    double *out_log_Flo, double *out_log_Fhi)
{
    int K_size = 2 * w * L + 1;
    int k_offset = w * L;
    double *log_pmf_lo = (double *)malloc((size_t)K_size * sizeof(double));
    double *log_pmf_hi = (double *)malloc((size_t)K_size * sizeof(double));
    double max_rel = 0.0, max_edrop = 0.0, max_fac = 0.0;
    for (int t = 0; t < num_tilts; t++) {
        if (jobs[t].max_rel_width > max_rel) max_rel = jobs[t].max_rel_width;
        if (jobs[t].e_drop_total > max_edrop) max_edrop = jobs[t].e_drop_total;
        if (jobs[t].fac_err > max_fac) max_fac = jobs[t].fac_err;
    }
    for (int idx = 0; idx < K_size; idx++) {
        double lo = -1e300, hi = 1e300;
        for (int t = 0; t < num_tilts; t++) {
            if (jobs[t].log_lo[idx] > lo) lo = jobs[t].log_lo[idx];
            if (jobs[t].log_hi[idx] < hi) hi = jobs[t].log_hi[idx];
        }
        if (lo > hi) {
            fprintf(stderr, "ERROR: interval inversion at w=%d, idx=%d (lo=%.15e > hi=%.15e)\n", w, idx, lo, hi);
            exit(1);
        }
        log_pmf_lo[idx] = lo;
        log_pmf_hi[idx] = hi;
    }
    printf("  [DP w=%d, L=%d] eps=%.5f, Higham fac_err=%.3e, max_rel=%.3e, e_drop=%.3e\n",
           w, L, eps_total, max_fac, max_rel, max_edrop);

    double ta0 = now_sec();
    out_log_Flo[0] = 0.0;
    out_log_Fhi[0] = 0.0;

    const int N_THR = 16;
    abel_job_t ajobs[16];
    pthread_t athr[16];
    int chunk = (num_r - 1 + N_THR - 1) / N_THR;
    for (int t = 0; t < N_THR; t++) {
        int s = 1 + t * chunk;
        int e = s + chunk;
        if (s > num_r) s = num_r;
        if (e > num_r) e = num_r;
        ajobs[t].n = n; ajobs[t].w = w; ajobs[t].L = L; ajobs[t].k_offset = k_offset;
        ajobs[t].eps_total = eps_total;
        ajobs[t].log_pmf_lo = log_pmf_lo; ajobs[t].log_pmf_hi = log_pmf_hi;
        ajobs[t].r_grid = r_grid; ajobs[t].r_start = s; ajobs[t].r_end = e;
        ajobs[t].delta_list = delta_list; ajobs[t].num_deltas = num_deltas;
        ajobs[t].out_log_Flo = out_log_Flo; ajobs[t].out_log_Fhi = out_log_Fhi;
        pthread_create(&athr[t], NULL, run_abel_range, &ajobs[t]);
    }
    for (int t = 0; t < N_THR; t++) pthread_join(athr[t], NULL);
    printf("  [Abel w=%d] %.2f s\n", w, now_sec() - ta0);

    for (int ri = 1; ri < num_r; ri++) {
        if (out_log_Fhi[ri] > out_log_Fhi[ri - 1]) out_log_Fhi[ri] = out_log_Fhi[ri - 1];
    }
    for (int ri = num_r - 2; ri >= 0; ri--) {
        if (out_log_Flo[ri] < out_log_Flo[ri + 1]) out_log_Flo[ri] = out_log_Flo[ri + 1];
    }
    for (int ri = 0; ri < num_r; ri++) {
        if (out_log_Flo[ri] > out_log_Fhi[ri]) {
            fprintf(stderr, "ERROR: survival inversion at w=%d, r=%.3f (lo=%.6f > hi=%.6f)\n",
                    w, r_grid[ri], out_log_Flo[ri], out_log_Fhi[ri]);
            exit(1);
        }
    }

    free(log_pmf_lo);
    free(log_pmf_hi);
}

static void survival_to_measure_lo(
    const double *r_grid, const double *log_Flo, int num_r,
    double *vals, double *log_m)
{
    for (int k = 0; k < num_r; k++) { vals[k] = r_grid[k]; log_m[k] = -1e300; }
    for (int k = 0; k < num_r - 1; k++) {
        double a = log_Flo[k], b = log_Flo[k + 1];
        if (a <= -1e200) continue;
        if (b <= -1e200) { log_m[k] = a; continue; }
        double d_hi = iv_sub_signed(iv_make(b, b), iv_make(a, a)).hi;
        if (d_hi >= 0.0) continue;
        double e_hi = iv_exp(iv_make(d_hi, d_hi)).hi;
        double diff_lo = iv_sub_signed(iv_make(1.0, 1.0), iv_make(e_hi, e_hi)).lo;
        if (diff_lo > 0.0) {
            log_m[k] = iv_add_signed(iv_make(a, a), iv_log_pos(iv_make(diff_lo, diff_lo))).lo;
        }
    }
    log_m[num_r - 1] = log_Flo[num_r - 1];
}

static void survival_to_measure_hi(
    const double *r_grid, const double *log_Fhi, int num_r, double w_val,
    double *vals, double *log_m)
{
    for (int k = 0; k < num_r - 1; k++) {
        vals[k] = r_grid[k + 1];
        log_m[k] = -1e300;
        double a = log_Fhi[k], b = log_Fhi[k + 1];
        if (a <= -1e200) continue;
        if (b <= -1e200) { log_m[k] = a; continue; }
        if (b >= a) continue; /* exact equality F_hi[k] == F_hi[k+1] => zero mass */
        double d_lo = iv_sub_signed(iv_make(b, b), iv_make(a, a)).lo;
        double e_lo = iv_exp(iv_make(d_lo, d_lo)).lo;
        double diff_hi = iv_sub_signed(iv_make(1.0, 1.0), iv_make(e_lo, e_lo)).hi;
        if (diff_hi > 0.0) {
            log_m[k] = iv_add_signed(iv_make(a, a), iv_log_pos(iv_make(diff_hi, diff_hi))).hi;
        }
    }
    vals[num_r - 1] = w_val;
    log_m[num_r - 1] = log_Fhi[num_r - 1];
}

static void certified_product_grid(
    const double *v1, const double *lp1, int n1,
    const double *v2, const double *lp2, int n2,
    double dp, int M, int mode,
    double *out_lp)
{
    double *bin_max = (double *)malloc((size_t)(M + 1) * sizeof(double));
    double *bin_sum = (double *)calloc((size_t)(M + 1), sizeof(double));
    for (int b = 0; b <= M; b++) bin_max[b] = -1e300;

    for (int i = 0; i < n1; i++) {
        if (lp1[i] <= -1e200) continue;
        for (int j = 0; j < n2; j++) {
            if (lp2[j] <= -1e200) continue;
            int idx;
            if (mode == 0) {
                idx = (int)floor(nn_div_lo(nn_mul_lo(v1[i], v2[j]), dp));
            } else {
                idx = (int)ceil(nn_div_hi(nn_mul_hi(v1[i], v2[j]), dp));
            }
            if (idx < 0) idx = 0;
            if (idx > M) idx = M;
            double lp = (mode == 0)
                ? iv_add_signed(iv_make(lp1[i], lp1[i]), iv_make(lp2[j], lp2[j])).lo
                : iv_add_signed(iv_make(lp1[i], lp1[i]), iv_make(lp2[j], lp2[j])).hi;
            if (lp > bin_max[idx]) bin_max[idx] = lp;
        }
    }

    for (int i = 0; i < n1; i++) {
        if (lp1[i] <= -1e200) continue;
        for (int j = 0; j < n2; j++) {
            if (lp2[j] <= -1e200) continue;
            int idx;
            if (mode == 0) {
                idx = (int)floor(nn_div_lo(nn_mul_lo(v1[i], v2[j]), dp));
            } else {
                idx = (int)ceil(nn_div_hi(nn_mul_hi(v1[i], v2[j]), dp));
            }
            if (idx < 0) idx = 0;
            if (idx > M) idx = M;
            double mx = bin_max[idx];
            if (mx <= -1e200) continue;
            iv_t lp = iv_add_signed(iv_make(lp1[i], lp1[i]), iv_make(lp2[j], lp2[j]));
            if (mode == 0) {
                double d = iv_sub_signed(iv_make(lp.lo, lp.lo), iv_make(mx, mx)).lo;
                if (d < -700.0) continue;
                bin_sum[idx] = nn_add_lo(bin_sum[idx], iv_exp(iv_make(d, d)).lo);
            } else {
                double d = iv_sub_signed(iv_make(lp.hi, lp.hi), iv_make(mx, mx)).hi;
                if (d < -700.0) bin_sum[idx] = nn_add_hi(bin_sum[idx], EXP_M700_UP);
                else bin_sum[idx] = nn_add_hi(bin_sum[idx], iv_exp(iv_make(d, d)).hi);
            }
        }
    }

    for (int b = 0; b <= M; b++) {
        if (bin_max[b] <= -1e200 || bin_sum[b] <= 0.0) out_lp[b] = -1e300;
        else if (mode == 0)
            out_lp[b] = iv_add_signed(iv_make(bin_max[b], bin_max[b]),
                                      iv_log_pos(iv_make(bin_sum[b], bin_sum[b]))).lo;
        else
            out_lp[b] = iv_add_signed(iv_make(bin_max[b], bin_max[b]),
                                      iv_log_pos(iv_make(bin_sum[b], bin_sum[b]))).hi;
    }
    free(bin_max);
    free(bin_sum);
}

static double cert_K_lo(double p1, double p2, double A, int n) {
    if (nn_add_hi(p1, p2) < A) return 0.0;
    double inv_n_hi = nn_div_hi(1.0, (double)n);
    double sum_sq_lo = nn_add_lo(nn_mul_lo(p1, p1), nn_mul_lo(p2, p2));
    double Asq_hi = nn_mul_hi(A, A);
    if (sum_sq_lo >= Asq_hi) {
        double v = iv_sub_signed(iv_make(0.5, 0.5), iv_make(inv_n_hi, inv_n_hi)).lo;
        return (v > 0.0) ? v : 0.0;
    }
    if (p1 <= 0.0 || p2 <= 0.0) return 0.0;
    double num_hi = iv_sub_signed(iv_make(Asq_hi, Asq_hi), iv_make(sum_sq_lo, sum_sq_lo)).hi;
    double den_lo = nn_mul_lo(2.0, nn_mul_lo(p1, p2));
    double c_hi = (num_hi <= 0.0) ? 0.0 : nn_div_hi(num_hi, den_lo);
    if (c_hi >= 1.0) return 0.0;
    double ac_lo = acos(c_hi) - LIBM_ABS;
    if (ac_lo <= 0.0) return 0.0;
    double k_lo = nn_div_lo(ac_lo, M_PI + LIBM_ABS);
    double v = iv_sub_signed(iv_make(k_lo, k_lo), iv_make(inv_n_hi, inv_n_hi)).lo;
    return (v > 0.0) ? v : 0.0;
}

static double cert_K_hi(double p1, double p2, double A, int n) {
    if (nn_add_hi(p1, p2) < A) return 0.0;
    if (p1 >= A || p2 >= A) return 1.0;
    if (p1 <= 0.0 || p2 <= 0.0) return 0.0;
    double inv_n_hi = nn_div_hi(1.0, (double)n);
    double Asq_lo = nn_mul_lo(A, A);
    double sum_sq_hi = nn_add_hi(nn_mul_hi(p1, p1), nn_mul_hi(p2, p2));
    double num_lo = iv_sub_signed(iv_make(Asq_lo, Asq_lo), iv_make(sum_sq_hi, sum_sq_hi)).lo;
    double c_lo;
    if (num_lo >= 0.0) {
        c_lo = nn_div_lo(num_lo, nn_mul_hi(2.0, nn_mul_hi(p1, p2)));
    } else {
        c_lo = -nn_div_hi(-num_lo, nn_mul_lo(2.0, nn_mul_lo(p1, p2)));
    }
    if (c_lo <= -1.0) return 1.0;
    if (c_lo >   1.0) c_lo = 1.0;
    double ac_hi = acos(c_lo) + LIBM_ABS;
    double k_hi = nn_div_hi(ac_hi, M_PI - LIBM_ABS);
    double v = nn_add_hi(k_hi, inv_n_hi);
    return (v > 1.0) ? 1.0 : v;
}

/* =========================================================================
 * PART 2: CERTIFIED MODEL 2 UPPER BOUND
 * ========================================================================= */

static void poly_mul_trunc(
    const double *a_lo, const double *a_hi, int da,
    const double *b_lo, const double *b_hi, int db,
    int W,
    double *c_lo, double *c_hi, int *dc_out)
{
    int dc = da + db;
    if (dc > W) dc = W;
    memset(c_lo, 0, (size_t)(dc + 1) * sizeof(double));
    memset(c_hi, 0, (size_t)(dc + 1) * sizeof(double));
    for (int i = 0; i <= da; i++) {
        double alo = a_lo[i], ahi = a_hi[i];
        if (ahi == 0.0) continue;
        int jmax = (db < W - i) ? db : (W - i);
        for (int j = 0; j <= jmax; j++) {
            double blo = b_lo[j], bhi = b_hi[j];
            if (bhi == 0.0) continue;
            double plo = alo * blo;
            plo = (plo < SUB_CUT) ? 0.0 : plo * MUL_DN;
            c_lo[i + j] = (c_lo[i + j] + plo) * MUL_DN;
            double phi = ahi * bhi * MUL_UP + SUB_EPS;
            c_hi[i + j] = (c_hi[i + j] + phi) * MUL_UP;
        }
    }
    *dc_out = dc;
}

static iv_t cert_model2_PW(int n, int w, int wr, iv_t *p_hyp_out, int *d_out) {
    int d = (w < wr) ? w : wr;
    *d_out = d;
    int W = w * wr;

    iv_t p0 = iv_make(1.0, 1.0);
    for (int i = 0; i < wr; i++) {
        p0 = iv_mul_nn(p0, iv_div_nn(iv_make((double)(n - w - i), (double)(n - w - i)),
                                     iv_make((double)(n - i), (double)(n - i))));
    }
    p_hyp_out[0] = p0;
    for (int j = 0; j < d; j++) {
        iv_t num = iv_mul_nn(iv_make((double)(w - j), (double)(w - j)),
                             iv_make((double)(wr - j), (double)(wr - j)));
        iv_t den = iv_mul_nn(iv_make((double)(j + 1), (double)(j + 1)),
                             iv_make((double)(n - w - wr + j + 1), (double)(n - w - wr + j + 1)));
        p_hyp_out[j + 1] = iv_mul_nn(p_hyp_out[j], iv_div_nn(num, den));
    }

    double *res_lo  = (double *)calloc((size_t)(W + 1), sizeof(double));
    double *res_hi  = (double *)calloc((size_t)(W + 1), sizeof(double));
    double *base_lo = (double *)calloc((size_t)(W + 1), sizeof(double));
    double *base_hi = (double *)calloc((size_t)(W + 1), sizeof(double));
    double *tmp_lo  = (double *)calloc((size_t)(W + 1), sizeof(double));
    double *tmp_hi  = (double *)calloc((size_t)(W + 1), sizeof(double));

    res_lo[0] = 1.0; res_hi[0] = 1.0;
    int dres = 0;
    for (int j = 0; j <= d; j++) {
        base_lo[j] = p_hyp_out[j].lo;
        base_hi[j] = p_hyp_out[j].hi;
    }
    int dbase = d;

    int e = n;
    while (e > 0) {
        if (e & 1) {
            int nd;
            poly_mul_trunc(res_lo, res_hi, dres, base_lo, base_hi, dbase, W, tmp_lo, tmp_hi, &nd);
            memcpy(res_lo, tmp_lo, (size_t)(nd + 1) * sizeof(double));
            memcpy(res_hi, tmp_hi, (size_t)(nd + 1) * sizeof(double));
            dres = nd;
        }
        e >>= 1;
        if (e > 0) {
            int nd;
            poly_mul_trunc(base_lo, base_hi, dbase, base_lo, base_hi, dbase, W, tmp_lo, tmp_hi, &nd);
            memcpy(base_lo, tmp_lo, (size_t)(nd + 1) * sizeof(double));
            memcpy(base_hi, tmp_hi, (size_t)(nd + 1) * sizeof(double));
            dbase = nd;
        }
    }
    iv_t PW = iv_make(res_lo[W], res_hi[W]);
    free(res_lo); free(res_hi); free(base_lo); free(base_hi); free(tmp_lo); free(tmp_hi);
    return PW;
}

static double cert_model2_ub_log2(int n, int w, int wr, double A_lo, iv_t PW, const iv_t *p_hyp, int d) {
    int W = w * wr;
    double *c0 = (double *)malloc((size_t)n * sizeof(double));
    for (int j = 0; j < n; j++) c0[j] = cos(2.0 * M_PI * (double)j / (double)n);

    double lo_k = 0.0, hi_k = 3.0;
    double best_T = 1.0, best_k = 0.1;
    for (int it = 0; it < 60; it++) {
        double k = 0.5 * (lo_k + hi_k);
        double lo_lt = -k - 3.0, hi_lt = 3.0;
        for (int jt = 0; jt < 60; jt++) {
            double lt = 0.5 * (lo_lt + hi_lt);
            double T = exp(lt);
            double sum_m1 = 0.0;
            for (int j = 0; j < n; j++) {
                double z = T * exp(k * c0[j]);
                double M = 0.0, m1 = 0.0, zp = 1.0;
                for (int t = 0; t <= d; t++) {
                    double term = p_hyp[t].hi * zp;
                    M += term;
                    m1 += (double)t * term;
                    zp *= z;
                }
                sum_m1 += m1 / M;
            }
            if (sum_m1 < (double)W) lo_lt = lt;
            else hi_lt = lt;
        }
        double T = exp(0.5 * (lo_lt + hi_lt));
        double proj = 0.0;
        for (int j = 0; j < n; j++) {
            double z = T * exp(k * c0[j]);
            double M = 0.0, m1 = 0.0, zp = 1.0;
            for (int t = 0; t <= d; t++) {
                double term = p_hyp[t].hi * zp;
                M += term;
                m1 += (double)t * term;
                zp *= z;
            }
            proj += (m1 / M) * c0[j];
        }
        best_k = k; best_T = T;
        if (proj < 0.5 * A_lo) lo_k = k;
        else hi_k = k;
    }
    free(c0);

    double kappa = best_k, T = best_T;
    iv_t iv_logT = iv_log_pos(iv_make(T, T));
    iv_t sum_logM = iv_make(0.0, 0.0);
    double S0_lo = 0.0;
    for (int j = 0; j < n; j++) {
        iv_t cj = cert_cos_angle(j, n);
        iv_t kc = iv_make(
            (cj.lo >= 0.0) ? nn_mul_lo(kappa, cj.lo) : -nn_mul_hi(kappa, -cj.lo),
            (cj.hi >= 0.0) ? nn_mul_hi(kappa, cj.hi) : -nn_mul_lo(kappa, -cj.hi)
        );
        iv_t z = iv_mul_nn(iv_make(T, T), iv_exp(kc));
        iv_t M = iv_make(0.0, 0.0);
        iv_t zp = iv_make(1.0, 1.0);
        iv_t w_term[256];
        if (d >= 256) { fprintf(stderr, "w_term overflow\n"); exit(1); }
        for (int t = 0; t <= d; t++) {
            w_term[t] = iv_mul_nn(p_hyp[t], zp);
            M = iv_add_nn(M, w_term[t]);
            zp = iv_mul_nn(zp, z);
        }
        sum_logM = iv_add_signed(sum_logM, iv_log_pos(M));
        for (int t = 0; t < d; t++) {
            double pt_lo  = nn_div_lo(w_term[t].lo, M.hi);
            double pt1_lo = nn_div_lo(w_term[t + 1].lo, M.hi);
            S0_lo = nn_add_lo(S0_lo, nn_mul_lo(pt_lo, pt1_lo));
        }
    }

    iv_t bessel_S0 = cert_I0_scaled(S0_lo);
    iv_t ratio_P = iv_div_nn(bessel_S0, PW);
    double kA_lo = nn_mul_lo(kappa, A_lo);
    iv_t scaled_kA = cert_I0_scaled(kA_lo);
    iv_t log_I0_kA = iv_add_signed(iv_make(kA_lo, kA_lo), iv_log_pos(scaled_kA));
    double phase_hi = nn_div_hi(nn_mul_hi(nn_mul_hi(2.0, kappa), nn_mul_hi(M_PI + LIBM_ABS, (double)W)), (double)n);

    iv_t WlogT = iv_make(
        (iv_logT.lo >= 0.0) ? nn_mul_lo((double)W, iv_logT.lo) : -nn_mul_hi((double)W, -iv_logT.lo),
        (iv_logT.hi >= 0.0) ? nn_mul_hi((double)W, iv_logT.hi) : -nn_mul_lo((double)W, -iv_logT.hi)
    );
    iv_t log_mgf1 = iv_sub_signed(sum_logM, WlogT);
    iv_t log_ratio = iv_log_pos(ratio_P);
    iv_t two_part = iv_add_signed(iv_add_signed(log_mgf1, log_mgf1), iv_add_signed(log_ratio, log_ratio));
    iv_t log_ub = iv_add_signed(
        iv_sub_signed(two_part, iv_make(log_I0_kA.lo, log_I0_kA.lo)),
        iv_make(phase_hi, phase_hi)
    );
    double ln2_lo = log(2.0) * LIBM_DN;
    double ln2_hi = log(2.0) * LIBM_UP;
    double log2_ub = (log_ub.hi < 0.0) ? (log_ub.hi / ln2_hi) : (log_ub.hi / ln2_lo);
    printf("  [Model 2 A=%.2f] kappa=%.5f, T=%.5f, S0_lo=%.1f, ratio_P<=%.4f, phase=+%.3f bits -> UB <= 2^%.4f\n",
           A_lo, kappa, T, S0_lo, ratio_P.hi, phase_hi / log(2.0), log2_ub);
    return log2_ub;
}

int main(int argc, char **argv) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    const int n = 17669, w = 67, wr = 76;
    const double vw  = (double)w  * (double)(n - w)  / (double)(n - 1);
    const double vwr = (double)wr * (double)(n - wr) / (double)(n - 1);

    int L = 2000;
    if (argc >= 2) L = atoi(argv[1]);
    double dr = 0.02;
    if (argc >= 3) dr = atof(argv[2]);
    double dp = 1.0;

    /* Candidate Abel smoothing widths delta; choosing max LB / min UB over fixed list is valid! */
    const double delta_list[6] = { 0.03, 0.05, 0.08, 0.12, 0.18, 0.28 };
    const int num_deltas = 6;

    printf("=== HQC-1 Certified Fourier Tail Bounds (n=%d, w=%d, wr=%d) ===\n", n, w, wr);
    printf("Parameters: L=%d, dr=%.3f, dp=%.2f\n\n", L, dr, dp);

    printf("--- Part 2: Model 2 Certified Upper Bounds ---\n");
    iv_t p_hyp[256];
    int d_hyp = 0;
    if (w >= 256 || wr >= 256) { fprintf(stderr, "p_hyp overflow\n"); exit(1); }
    iv_t PW = cert_model2_PW(n, w, wr, p_hyp, &d_hyp);
    printf("  Certified P_W = Pr[sum H_c = %d] in [%.12e, %.12e] (rel width=%.3e)\n",
           w * wr, PW.lo, PW.hi, (PW.hi / PW.lo) - 1.0);

    const double etas[4] = { 40.0, 100.0, 200.0, 275.0 };
    iv_t iv_vw  = iv_div_nn(iv_make((double)((int64_t)w  * (n - w)),  (double)((int64_t)w  * (n - w))),
                            iv_make((double)(n - 1), (double)(n - 1)));
    iv_t iv_vwr = iv_div_nn(iv_make((double)((int64_t)wr * (n - wr)), (double)((int64_t)wr * (n - wr))),
                            iv_make((double)(n - 1), (double)(n - 1)));
    iv_t A_iv[4];
    double As[4], m2_ub[4];
    for (int i = 0; i < 4; i++) {
        iv_t Asq = iv_mul_nn(iv_mul_nn(iv_make(2.0 * etas[i], 2.0 * etas[i]), iv_vw), iv_vwr);
        A_iv[i] = iv_make(sqrt(Asq.lo) * MUL_DN, sqrt(Asq.hi) * MUL_UP);
        As[i] = sqrt(2.0 * vw * vwr * etas[i]);
        m2_ub[i] = cert_model2_ub_log2(n, w, wr, A_iv[i].lo, PW, p_hyp, d_hyp);
    }

    printf("\n--- Part 1: Cyclic Noise Certified Two-Sided Bounds ---\n");
    const double kappas[8] = { 0.0, 0.35, 0.70, 1.05, 1.45, 1.90, 2.45, 3.15 };
    const int num_tilts = 8;

    int num_rw  = (int)round(62.0 / dr) + 1;
    int num_rwr = (int)round(70.0 / dr) + 1;
    double *rw  = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *rwr = (double *)malloc((size_t)num_rwr * sizeof(double));
    for (int i = 0; i < num_rw;  i++) rw[i]  = (double)i * dr;
    for (int i = 0; i < num_rwr; i++) rwr[i] = (double)i * dr;

    double *log_Fw_lo  = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *log_Fw_hi  = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *log_Fwr_lo = (double *)malloc((size_t)num_rwr * sizeof(double));
    double *log_Fwr_hi = (double *)malloc((size_t)num_rwr * sizeof(double));
    double eps_w = 0.0, eps_wr = 0.0;

    /* Launch ALL 16 DP threads (w=67 and w=76) simultaneously across 18 CPU cores! */
    double t_dp0 = now_sec();
    int *bin_m_w, *bin_N_w, num_bins_w;
    int *bin_m_wr, *bin_N_wr, num_bins_wr;
    prepare_bins(n, w,  L, &bin_m_w,  &bin_N_w,  &num_bins_w,  &eps_w);
    prepare_bins(n, wr, L, &bin_m_wr, &bin_N_wr, &num_bins_wr, &eps_wr);
    iv_t log_bnw  = cert_log_binom(n, w);
    iv_t log_bnwr = cert_log_binom(n, wr);

    tilt_job_t jobs_w[8], jobs_wr[8];
    pthread_t thr_all[16];
    int K_w = 2 * w * L + 1, K_wr = 2 * wr * L + 1;
    for (int t = 0; t < num_tilts; t++) {
        jobs_w[t].n = n; jobs_w[t].w = w; jobs_w[t].L = L; jobs_w[t].kappa = kappas[t];
        jobs_w[t].num_bins = num_bins_w; jobs_w[t].bin_m = bin_m_w; jobs_w[t].bin_N = bin_N_w;
        jobs_w[t].log_bnw = log_bnw;
        jobs_w[t].log_lo = (double *)malloc((size_t)K_w * sizeof(double));
        jobs_w[t].log_hi = (double *)malloc((size_t)K_w * sizeof(double));
        pthread_create(&thr_all[t], NULL, run_tilt_dp, &jobs_w[t]);

        jobs_wr[t].n = n; jobs_wr[t].w = wr; jobs_wr[t].L = L; jobs_wr[t].kappa = kappas[t];
        jobs_wr[t].num_bins = num_bins_wr; jobs_wr[t].bin_m = bin_m_wr; jobs_wr[t].bin_N = bin_N_wr;
        jobs_wr[t].log_bnw = log_bnwr;
        jobs_wr[t].log_lo = (double *)malloc((size_t)K_wr * sizeof(double));
        jobs_wr[t].log_hi = (double *)malloc((size_t)K_wr * sizeof(double));
        pthread_create(&thr_all[num_tilts + t], NULL, run_tilt_dp, &jobs_wr[t]);
    }
    for (int t = 0; t < 2 * num_tilts; t++) pthread_join(thr_all[t], NULL);
    printf("  [All %d DPs finished in %.2f s]\n", 2 * num_tilts, now_sec() - t_dp0);

    finish_single_factor_abel(n, w,  L, eps_w,  jobs_w,  num_tilts, rw,  num_rw,  delta_list, num_deltas, log_Fw_lo,  log_Fw_hi);
    finish_single_factor_abel(n, wr, L, eps_wr, jobs_wr, num_tilts, rwr, num_rwr, delta_list, num_deltas, log_Fwr_lo, log_Fwr_hi);

    for (int t = 0; t < num_tilts; t++) {
        free(jobs_w[t].log_lo); free(jobs_w[t].log_hi);
        free(jobs_wr[t].log_lo); free(jobs_wr[t].log_hi);
    }
    free(bin_m_w); free(bin_N_w); free(bin_m_wr); free(bin_N_wr);

    double ln2_lo = log(2.0) * LIBM_DN;
    double ln2_hi = log(2.0) * LIBM_UP;

    int iw_chk  = (int)round(25.8 / dr);
    int iwr_chk = (int)round(27.5 / dr);
    double w_chk_lo  = log_Fw_lo[iw_chk] / ln2_lo;
    double w_chk_hi  = (log_Fw_hi[iw_chk] < 0.0) ? (log_Fw_hi[iw_chk] / ln2_hi) : (log_Fw_hi[iw_chk] / ln2_lo);
    double wr_chk_lo = log_Fwr_lo[iwr_chk] / ln2_lo;
    double wr_chk_hi = (log_Fwr_hi[iwr_chk] < 0.0) ? (log_Fwr_hi[iwr_chk] / ln2_hi) : (log_Fwr_hi[iwr_chk] / ln2_lo);
    printf("  Single-factor w=%d, r=%.2f:  [2^%.4f, 2^%.4f]  (width=%.4f bits)\n",
           w,  rw[iw_chk],   w_chk_lo,  w_chk_hi,  w_chk_hi - w_chk_lo);
    printf("  Single-factor w=%d, r=%.2f:  [2^%.4f, 2^%.4f]  (width=%.4f bits)\n",
           wr, rwr[iwr_chk], wr_chk_lo, wr_chk_hi, wr_chk_hi - wr_chk_lo);

    double *vw_lo  = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *lpw_lo = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *vw_hi  = (double *)malloc((size_t)num_rw  * sizeof(double));
    double *lpw_hi = (double *)malloc((size_t)num_rw  * sizeof(double));

    double *vwr_lo  = (double *)malloc((size_t)num_rwr * sizeof(double));
    double *lpwr_lo = (double *)malloc((size_t)num_rwr * sizeof(double));
    double *vwr_hi  = (double *)malloc((size_t)num_rwr * sizeof(double));
    double *lpwr_hi = (double *)malloc((size_t)num_rwr * sizeof(double));

    survival_to_measure_lo(rw,  log_Fw_lo,  num_rw,  vw_lo,  lpw_lo);
    survival_to_measure_hi(rw,  log_Fw_hi,  num_rw,  (double)w,  vw_hi,  lpw_hi);
    survival_to_measure_lo(rwr, log_Fwr_lo, num_rwr, vwr_lo, lpwr_lo);
    survival_to_measure_hi(rwr, log_Fwr_hi, num_rwr, (double)wr, vwr_hi, lpwr_hi);

    int M_P = (int)ceil(nn_div_hi((double)((int64_t)w * wr), dp));
    double *lpP_lo = (double *)malloc((size_t)(M_P + 1) * sizeof(double));
    double *lpP_hi = (double *)malloc((size_t)(M_P + 1) * sizeof(double));
    certified_product_grid(vw_lo, lpw_lo, num_rw, vwr_lo, lpwr_lo, num_rwr, dp, M_P, 0, lpP_lo);
    certified_product_grid(vw_hi, lpw_hi, num_rw, vwr_hi, lpwr_hi, num_rwr, dp, M_P, 1, lpP_hi);

    printf("\n=== SUMMARY TABLE (HQC-1, n=%d, w=%d, wr=%d) ===\n", n, w, wr);
    printf("%5s %8s | %11s %11s %7s | %11s | %11s %11s | %9s\n",
           "eta", "A", "Cyc LB", "Cyc UB", "width", "Gauss P_G", "M2 UB", "M2 Gauss", "Gap LB");
    printf("-----------------------------------------------------------------------------------------------------\n");

    for (int ei = 0; ei < 4; ei++) {
        double eta = etas[ei];
        double A = As[ei];
        double A_lo = A_iv[ei].lo;
        double A_hi = A_iv[ei].hi;

        double max_lo = -1e300, max_hi = -1e300;
        for (int b1 = 0; b1 <= M_P; b1++) {
            double l1_lo = lpP_lo[b1], l1_hi = lpP_hi[b1];
            if (l1_lo <= -1e200 && l1_hi <= -1e200) continue;
            double p1_lo = nn_mul_lo((double)b1, dp);
            double p1_hi = nn_mul_hi((double)b1, dp);
            int b2_min = (int)floor((A_lo - p1_hi) / dp) - 2;
            if (b2_min < 0) b2_min = 0;
            for (int b2 = b2_min; b2 <= M_P; b2++) {
                double p2_lo = nn_mul_lo((double)b2, dp);
                double p2_hi = nn_mul_hi((double)b2, dp);
                if (l1_lo > -1e200 && lpP_lo[b2] > -1e200 && l1_lo + lpP_lo[b2] > max_lo - 40.0) {
                    double k = cert_K_lo(p1_lo, p2_lo, A_hi, n);
                    if (k > 0.0) {
                        double lv = l1_lo + lpP_lo[b2] + log(k);
                        if (lv > max_lo) max_lo = lv;
                    }
                }
                if (l1_hi > -1e200 && lpP_hi[b2] > -1e200 && l1_hi + lpP_hi[b2] > max_hi - 40.0) {
                    double k = cert_K_hi(p1_hi, p2_hi, A_lo, n);
                    if (k > 0.0) {
                        double lv = l1_hi + lpP_hi[b2] + log(k);
                        if (lv > max_hi) max_hi = lv;
                    }
                }
            }
        }

        double sum_lo = 0.0, sum_hi = 0.0;
        for (int b1 = 0; b1 <= M_P; b1++) {
            double l1_lo = lpP_lo[b1], l1_hi = lpP_hi[b1];
            if (l1_lo <= -1e200 && l1_hi <= -1e200) continue;
            double p1_lo = nn_mul_lo((double)b1, dp);
            double p1_hi = nn_mul_hi((double)b1, dp);
            int b2_min = (int)floor((A_lo - p1_hi) / dp) - 2;
            if (b2_min < 0) b2_min = 0;
            for (int b2 = b2_min; b2 <= M_P; b2++) {
                double p2_lo = nn_mul_lo((double)b2, dp);
                double p2_hi = nn_mul_hi((double)b2, dp);
                if (l1_lo > -1e200 && lpP_lo[b2] > -1e200 && l1_lo + lpP_lo[b2] >= max_lo - 50.0) {
                    double k = cert_K_lo(p1_lo, p2_lo, A_hi, n);
                    if (k > 0.0) {
                        iv_t lp12 = iv_add_signed(iv_make(l1_lo, l1_lo),
                                                  iv_make(lpP_lo[b2], lpP_lo[b2]));
                        iv_t lv = iv_add_signed(lp12, iv_log_pos(iv_make(k, k)));
                        double dl = iv_sub_signed(lv, iv_make(max_lo, max_lo)).lo;
                        if (dl >= -50.0) {
                            sum_lo = nn_add_lo(sum_lo, iv_exp(iv_make(dl, dl)).lo);
                        }
                    }
                }
                if (l1_hi > -1e200 && lpP_hi[b2] > -1e200) {
                    if (l1_hi + lpP_hi[b2] < max_hi - 45.0) {
                        double d = iv_sub_signed(iv_add_signed(iv_make(l1_hi, l1_hi), iv_make(lpP_hi[b2], lpP_hi[b2])),
                                                 iv_make(max_hi, max_hi)).hi;
                        if (d < -700.0) sum_hi = nn_add_hi(sum_hi, EXP_M700_UP);
                        else sum_hi = nn_add_hi(sum_hi, iv_exp(iv_make(d, d)).hi);
                    } else {
                        double k = cert_K_hi(p1_hi, p2_hi, A_lo, n);
                        if (k > 0.0) {
                            iv_t lp12 = iv_add_signed(iv_make(l1_hi, l1_hi),
                                                      iv_make(lpP_hi[b2], lpP_hi[b2]));
                            iv_t lv = iv_add_signed(lp12, iv_log_pos(iv_make(k, k)));
                            double dh = iv_sub_signed(lv, iv_make(max_hi, max_hi)).hi;
                            if (dh >= -700.0) {
                                sum_hi = nn_add_hi(sum_hi, iv_exp(iv_make(dh, dh)).hi);
                            } else {
                                sum_hi = nn_add_hi(sum_hi, EXP_M700_UP);
                            }
                        }
                    }
                }
            }
        }

        double log_lb = (sum_lo > 0.0)
            ? iv_add_signed(iv_make(max_lo, max_lo), iv_log_pos(iv_make(sum_lo, sum_lo))).lo
            : -1e300;
        double log_ub = (sum_hi > 0.0)
            ? iv_add_signed(iv_make(max_hi, max_hi), iv_log_pos(iv_make(sum_hi, sum_hi))).hi
            : -1e300;
        double l2_lb = (log_lb < 0.0) ? (log_lb / ln2_lo) : (log_lb / ln2_hi);
        double l2_ub = (log_ub < 0.0) ? (log_ub / ln2_hi) : (log_ub / ln2_lo);

        double z = 2.0 * sqrt(2.0 * eta);
        double dt = 0.005, s_pg = 0.0;
        for (int ti = -1600; ti <= 1600; ti++) {
            double t = (double)ti * dt;
            s_pg += exp(2.0 * t - z * (cosh(t) - 1.0)) * dt;
        }
        double l2_pg = (log(2.0 * eta * s_pg) - z) / log(2.0);
        double l2_m2g = -eta / log(2.0);

        printf("%5.0f %8.2f | 2^%8.3f  2^%8.3f %7.3f | 2^%8.3f  | 2^%8.3f  2^%8.3f  | %6.2f bits\n",
               eta, A, l2_lb, l2_ub, l2_ub - l2_lb, l2_pg, m2_ub[ei], l2_m2g, l2_lb - m2_ub[ei]);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);
    printf("\nTotal wall time: %.2f s\n", elapsed);

    free(rw); free(rwr);
    free(log_Fw_lo); free(log_Fw_hi); free(log_Fwr_lo); free(log_Fwr_hi);
    free(vw_lo); free(lpw_lo); free(vw_hi); free(lpw_hi);
    free(vwr_lo); free(lpwr_lo); free(vwr_hi); free(lpwr_hi);
    free(lpP_lo); free(lpP_hi);
    return 0;
}
