#!/usr/bin/env python3
"""
fourier_estimates.py

Computes the Section 3.2--3.3 and Section 4 Fourier estimates for HQC-1, HQC-3,
and HQC-5 using only the Python 3 standard library.

Outputs:
  - Section A: Exact Fourier second moments and block factors gamma_f
  - Section B: Single-frequency Fourier tail tables (Gaussian, KL-adjusted, Model 2)
  - Section C: Single-harmonic block-error heuristic (f=1, f=1..20, full passband),
               both Gaussian P_G and finite-weight KL-adjusted P_adj, plus sensitivity checks
  - Section D: Crossover curves m = 1..t+2 for HQC-1, HQC-3, and HQC-5
  - Section E: Consolidated comparison table against Model 2 (specification and deterministic block-load)
"""

import math
import os
import sys
import time

LN2 = math.log(2.0)
NEG_INF = -1e300

LEVELS = [
    {
        "name": "HQC-1",
        "n": 17669, "n1": 46, "n2": 384, "t": 15, "m": 16,
        "w": 67, "wr": 76, "we": 76,
        "qtable": "data/qtable_hqc1.txt",
        "bench_etas": [40.0, 100.0, 200.0, 229.0, 275.0],
        "eta_max": 2000.0,
        "ref": {
            "target": -127.0,
            "m2_spec": -127.9,
        },
    },
    {
        "name": "HQC-3",
        "n": 35851, "n1": 56, "n2": 640, "t": 16, "m": 17,
        "w": 101, "wr": 114, "we": 114,
        "qtable": "data/qtable_hqc3.txt",
        "bench_etas": [40.0, 100.0, 200.0, 400.0, 520.0, 623.0],
        "eta_max": 4000.0,
        "ref": {
            "target": -192.0,
            "m2_spec": -196.4,
        },
    },
    {
        "name": "HQC-5",
        "n": 57637, "n1": 90, "n2": 640, "t": 29, "m": 30,
        "w": 132, "wr": 150, "we": 150,
        "qtable": "data/qtable_hqc5.txt",
        "bench_etas": [40.0, 100.0, 200.0, 500.0, 927.0, 1038.0],
        "eta_max": 6000.0,
        "ref": {
            "target": -256.0,
            "m2_spec": -257.0,
        },
    },
]


# ---------------------------------------------------------------------------
# 1. Modified Bessel functions K_nu(z) and Gaussian inner-product tail P_G
# ---------------------------------------------------------------------------

def log_kv(nu, z):
    """Compute ln K_nu(z) via exponentially convergent trapezoid rule on [-10, 10]."""
    dt = 0.01
    s = 0.0
    for i in range(-1000, 1001):
        t = i * dt
        arg = nu * t - z * (math.cosh(t) - 1.0)
        if arg > -700.0:
            s += math.exp(arg)
    return math.log(0.5 * s * dt) - z


def log_PG(eta):
    z = 2.0 * math.sqrt(2.0 * eta)
    return math.log(4.0 * eta) + log_kv(2.0, z)


def log_neg_PG_prime(eta):
    z = 2.0 * math.sqrt(2.0 * eta)
    return math.log(4.0 * math.sqrt(2.0 * eta)) + log_kv(1.0, z)


# ---------------------------------------------------------------------------
# 2. Exact finite-weight KL divergence I_w(r) and Hermite interpolant
# ---------------------------------------------------------------------------

class KLSolver:
    """Exact KL divergence I_w(r) on Z_n with fast cubic-Hermite table for integration."""

    def __init__(self, n, w):
        self.n = n
        self.w = w
        self.q0 = w / n
        half = (n - 1) // 2
        self.cos_vals = [1.0] + [math.cos(2.0 * math.pi * j / n) for j in range(1, half + 1)]
        self.mults = [1.0] + [2.0] * half
        self._build_hermite_table()

    def _solve_T_for_kappa(self, kappa):
        """Given kappa >= 0, solve sum m_j q_j = w for ln T via Newton's method."""
        w = float(self.w)
        # Good initial guess: T ~ (w / n) / I_0(kappa)
        # Use simple approx for I_0(kappa)
        if kappa < 1e-12:
            return math.log(w / (self.n - w))
        # Rough starting logT via small-q limit
        cvals = self.cos_vals
        mults = self.mults
        # Compute sum m_j exp(kappa c_j)
        Z0 = 0.0
        for c, m in zip(cvals, mults):
            Z0 += m * math.exp(kappa * c)
        logT = math.log(w / Z0)
        for _ in range(25):
            s = 0.0
            ds = 0.0
            for c, m in zip(cvals, mults):
                x = logT + kappa * c
                if x > 35.0:
                    q = 1.0
                    dq = 0.0
                elif x < -35.0:
                    e = math.exp(x)
                    q = e
                    dq = e
                else:
                    e = math.exp(x)
                    q = e / (1.0 + e)
                    dq = q * (1.0 - q)
                s += m * q
                ds += m * dq
            diff = s - w
            if abs(diff) < 1e-12 * w:
                break
            step = diff / ds
            if step > 2.0:
                step = 2.0
            elif step < -2.0:
                step = -2.0
            logT -= step
        return logT

    def eval_at_kappa(self, kappa):
        """Return (r, I_w(r), logT) at given kappa >= 0."""
        logT = self._solve_T_for_kappa(kappa)
        q0 = self.q0
        ln_q0 = math.log(q0)
        ln_1mq0 = math.log(1.0 - q0)
        r = 0.0
        kl = 0.0
        for c, m in zip(self.cos_vals, self.mults):
            x = logT + kappa * c
            if x > 35.0:
                q = 1.0
                kl_j = -ln_q0
            elif x < -35.0:
                q = math.exp(x)
                # q*ln(q/q0) + (1-q)*ln((1-q)/(1-q0))
                kl_j = q * (x - ln_q0) + (1.0 - q) * (-q - ln_1mq0)
            else:
                e = math.exp(x)
                q = e / (1.0 + e)
                kl_j = q * (math.log(q) - ln_q0) + (1.0 - q) * (math.log1p(-q) - ln_1mq0)
            r += m * q * c
            kl += m * kl_j
        return r, kl, logT

    def exact_kl(self, r_target):
        """Solve exact (kappa, I_w(r_target)) via bisection on kappa."""
        if r_target <= 0.0:
            return 0.0, 0.0
        if r_target >= self.w:
            raise ValueError(f"r_target={r_target} >= w={self.w}")
        if hasattr(self, "knots_r") and self.knots_r and r_target < self.knots_r[-1]:
            kap_g, _ = self.fast_kl(r_target)
            lo = max(0.0, kap_g - 0.05)
            hi = kap_g + 0.05
            while self.eval_at_kappa(lo)[0] > r_target and lo > 0.0:
                lo = max(0.0, lo - 0.2)
            while self.eval_at_kappa(hi)[0] < r_target:
                hi += 0.2
            iters = 40
        else:
            lo, hi = 0.0, 2.0
            while True:
                r_hi, _, _ = self.eval_at_kappa(hi)
                if r_hi >= r_target:
                    break
                hi *= 2.0
                if hi > 100.0:
                    break
            iters = 55
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            r_mid, _, _ = self.eval_at_kappa(mid)
            if r_mid < r_target:
                lo = mid
            else:
                hi = mid
        kappa = 0.5 * (lo + hi)
        _, kl, _ = self.eval_at_kappa(kappa)
        return kappa, kl

    def _build_hermite_table(self):
        """Precompute exact (r, I, kappa) knots on kappa in [0, 6.0] for fast lookup."""
        kappas = [0.0]
        k = 0.0
        while k < 6.0:
            step = 0.05 if k < 1.5 else (0.12 if k < 3.5 else 0.25)
            k = min(6.0, k + step)
            kappas.append(k)
        self.knots_r = []
        self.knots_I = []
        self.knots_k = []
        for kap in kappas:
            r, kl, _ = self.eval_at_kappa(kap)
            self.knots_r.append(r)
            self.knots_I.append(kl)
            self.knots_k.append(kap)

    def fast_kl(self, r):
        """Cubic Hermite interpolation of I_w(r) and its derivative kappa(r) = dI/dr."""
        if r <= 0.0:
            return 0.0, 0.0
        if r >= self.knots_r[-1]:
            return self.exact_kl(r)
        # Binary search in knots_r
        lo, hi = 0, len(self.knots_r) - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if self.knots_r[mid] <= r:
                lo = mid
            else:
                hi = mid
        r0, r1 = self.knots_r[lo], self.knots_r[hi]
        I0, I1 = self.knots_I[lo], self.knots_I[hi]
        k0, k1 = self.knots_k[lo], self.knots_k[hi]
        h = r1 - r0
        t = (r - r0) / h
        t2 = t * t
        t3 = t2 * t
        h00 = 2.0 * t3 - 3.0 * t2 + 1.0
        h10 = t3 - 2.0 * t2 + t
        h01 = -2.0 * t3 + 3.0 * t2
        h11 = t3 - t2
        I_val = h00 * I0 + h10 * h * k0 + h01 * I1 + h11 * h * k1
        # Derivative of cubic Hermite interpolant wrt r
        dh00 = 6.0 * t2 - 6.0 * t
        dh10 = 3.0 * t2 - 4.0 * t + 1.0
        dh01 = -6.0 * t2 + 6.0 * t
        dh11 = 3.0 * t2 - 2.0 * t
        kap_val = (dh00 * I0 + dh01 * I1) / h + dh10 * k0 + dh11 * k1
        return kap_val, I_val


def make_adj_functions(n, w, wr, kl_w, kl_wr):
    """Return log_Padj(eta), log_neg_Padj_prime(eta), and delta_I(eta) helpers."""
    vw = w * (n - w) / (n - 1.0)
    vwr = wr * (n - wr) / (n - 1.0)

    def delta_I_and_deriv(eta, exact=False):
        s2e = math.sqrt(2.0 * eta)
        rw = math.sqrt(vw * s2e / 2.0)
        rwr = math.sqrt(vwr * s2e / 2.0)
        if rw >= w or rwr >= wr:
            return None, None, rw, rwr
        if exact:
            kw, Iw = kl_w.exact_kl(rw)
            kwr, Iwr = kl_wr.exact_kl(rwr)
        else:
            kw, Iw = kl_w.fast_kl(rw)
            kwr, Iwr = kl_wr.fast_kl(rwr)
        dI = 2.0 * Iw + 2.0 * Iwr - 2.0 * s2e
        # Envelope theorem: d(I_w(r))/dr = kappa_w(r), dr/d(eta) = r / (4*eta)
        ddI = (2.0 * kw * rw + 2.0 * kwr * rwr) / (4.0 * eta) - math.sqrt(2.0 / eta)
        return dI, ddI, rw, rwr

    def log_Padj(eta, exact=False):
        dI, _, _, _ = delta_I_and_deriv(eta, exact=exact)
        if dI is None:
            return NEG_INF
        return log_PG(eta) - dI

    def log_neg_Padj_prime(eta, exact=False):
        dI, ddI, _, _ = delta_I_and_deriv(eta, exact=exact)
        if dI is None:
            return NEG_INF
        lpg = log_PG(eta)
        lnpgp = log_neg_PG_prime(eta)
        # -d/deta [ln P_G(eta) - dI(eta)] = (-P'_G / P_G) + ddI
        rate = math.exp(lnpgp - lpg) + ddI
        if rate <= 0.0:
            return NEG_INF
        return (lpg - dI) + math.log(rate)

    return delta_I_and_deriv, log_Padj, log_neg_Padj_prime


# ---------------------------------------------------------------------------
# 3. Calibration table loading and Poisson-binomial tail
# ---------------------------------------------------------------------------

def load_qtable(path):
    rows = {}
    with open(path) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            parts = line.split()
            if len(parts) >= 4:
                rows[int(parts[0])] = (int(parts[1]), int(parts[2]), float(parts[3]))
    kmin, kmax = min(rows), max(rows)
    # Build dense raw array
    raw = [rows[k][2] if k in rows else 0.0 for k in range(kmin, kmax + 1)]
    # Also build posgen-style log-interpolated array for interior zeros
    pos_arr = list(raw)
    sz = len(pos_arr)
    for i in range(sz):
        if pos_arr[i] <= 0.0:
            lo = i - 1
            while lo >= 0 and pos_arr[lo] <= 0.0:
                lo -= 1
            hi = i + 1
            while hi < sz and pos_arr[hi] <= 0.0:
                hi += 1
            if lo >= 0 and hi < sz:
                pos_arr[i] = math.exp(
                    math.log(pos_arr[lo])
                    + (math.log(pos_arr[hi]) - math.log(pos_arr[lo])) * (i - lo) / (hi - lo)
                )
            elif hi < sz:
                hi2 = hi + 1
                while hi2 < sz and pos_arr[hi2] <= 0.0:
                    hi2 += 1
                slope = (math.log(pos_arr[hi2]) - math.log(pos_arr[hi])) / (hi2 - hi)
                pos_arr[i] = math.exp(math.log(pos_arr[hi]) - slope * (hi - i))
            else:
                pos_arr[i] = pos_arr[lo]
    return raw, pos_arr, kmin, kmax, rows


def q_lookup_linear(arr, kmin, kmax, mu, zero_below_kmin=True):
    if mu <= kmin:
        return 0.0 if zero_below_kmin else arr[0]
    if mu >= kmax:
        return arr[-1]
    lo = int(math.floor(mu))
    t = mu - lo
    idx = lo - kmin
    return arr[idx] * (1.0 - t) + arr[idx + 1] * t


def log_pb_tail(qs, m):
    """Exact log Pr[sum Ber(q_i) >= m]. Uses fast float DP with log-domain fallback."""
    dp = [0.0] * (m + 1)
    dp[0] = 1.0
    for q in qs:
        if q <= 0.0:
            continue
        omq = 1.0 - q
        dp[m] += dp[m - 1] * q
        for k in range(m - 1, 0, -1):
            dp[k] = dp[k] * omq + dp[k - 1] * q
        dp[0] *= omq
    if dp[m] > 1e-300:
        return math.log(dp[m])
    # Fallback to log-sum-exp DP to avoid binary64 underflow
    ldp = [NEG_INF] * (m + 1)
    ldp[0] = 0.0
    for q in qs:
        if q <= 0.0:
            continue
        if q >= 1.0:
            a, b = ldp[m], ldp[m - 1]
            if a <= NEG_INF / 2:
                ldp[m] = b
            elif b <= NEG_INF / 2:
                ldp[m] = a
            else:
                if a < b:
                    a, b = b, a
                ldp[m] = a + math.log1p(math.exp(b - a))
            for k in range(m - 1, 0, -1):
                ldp[k] = ldp[k - 1]
            ldp[0] = NEG_INF
            continue
        lq = math.log(q)
        l1q = math.log1p(-q)
        a, b = ldp[m], ldp[m - 1] + lq
        if a <= NEG_INF / 2:
            ldp[m] = b
        elif b <= NEG_INF / 2:
            ldp[m] = a
        else:
            if a < b:
                a, b = b, a
            ldp[m] = a + math.log1p(math.exp(b - a))
        for k in range(m - 1, 0, -1):
            a, b = ldp[k] + l1q, ldp[k - 1] + lq
            if a <= NEG_INF / 2:
                ldp[k] = b
            elif b <= NEG_INF / 2:
                ldp[k] = a
            else:
                if a < b:
                    a, b = b, a
                ldp[k] = a + math.log1p(math.exp(b - a))
        ldp[0] += l1q
    return ldp[m]


def gamma_f(f, n, n2):
    return abs(math.sin(math.pi * f * n2 / n) / (n2 * math.sin(math.pi * f / n)))


def log_sum_exp(vals):
    valid = [v for v in vals if v > NEG_INF / 2]
    if not valid:
        return NEG_INF
    mx = max(valid)
    return mx + math.log(sum(math.exp(v - mx) for v in valid if v - mx > -700.0))


def poisson_weight_change(n, w, wr, we, A):
    """Exact Poisson expected weight change (Prop. prop:concavity) times (1 - 2*we/n)."""
    lbar = 2.0 * w * wr / n
    pe = we / n
    # Exact sum over c in Z_n for f=1, psi=0
    two_A_over_n = 2.0 * A / n
    s = 0.0
    for c in range(n):
        d = two_A_over_n * math.cos(2.0 * math.pi * c / n)
        s += math.exp(-2.0 * d) - 1.0 + 2.0 * d
    delta_N = -0.5 * math.exp(-2.0 * lbar) * s
    return (1.0 - 2.0 * pe) * delta_N


def model2_blockload_saddle(n, n1, n2, m, w, wr, qt, kmin, kmax, use_hyp=True, two_totals=False):
    """
    Deterministic Model 2 block-load probability Pr[>= m wrong blocks] at fixed total 2*w*wr
    using exponential tilting and saddle-point conditioning.
      - use_hyp=True: exact Model 2 hypergeometric coordinate law (eq:hyp-marginal), 2*n2 coords/block.
      - use_hyp=False: Poisson block-load approximation (mean 2*w*wr*n2/n per block).
      - two_totals=True: separate fixed sums sum N_1 = w*wr and sum N_2 = w*wr (squares the
        saddle density ratio sqrt(var0/var_tilt) -> var0/var_tilt).
    """
    T = 2 * w * wr
    if not use_hyp:
        lam_blk = T * n2 / n
        var0 = float(T)

        def block_fail_pois(lam):
            k0 = max(kmin, min(kmax, int(round(lam))))
            lp0 = k0 * math.log(lam) - lam - math.lgamma(k0 + 1)
            p0 = math.exp(lp0)
            acc = 0.0
            p = p0
            for k in range(k0, kmax + 1):
                acc += p * qt[k - kmin]
                p *= lam / (k + 1.0)
            tail = 0.0
            k = kmax + 1
            while k < kmax + 1000 and p > 1e-300:
                tail += p
                p *= lam / (k + 1.0)
                k += 1
            acc += tail * qt[kmax - kmin]
            p = p0
            for k in range(k0 - 1, kmin - 1, -1):
                p *= (k + 1.0) / lam
                acc += p * qt[k - kmin]
            return min(acc, 1.0)

        def log_c(theta):
            e = math.exp(theta)
            f = block_fail_pois(lam_blk * e)
            lf = math.log(f)
            l1f = math.log1p(-f)
            terms = [
                math.lgamma(n1 + 1) - math.lgamma(j + 1) - math.lgamma(n1 - j + 1)
                + j * lf + (n1 - j) * l1f
                for j in range(m, n1 + 1)
            ]
            return log_sum_exp(terms) + T * (e - 1.0)
    else:
        d = min(w, wr)
        p_hyp = [0.0] * (d + 1)
        p0 = 1.0
        for i in range(wr):
            p0 *= (n - w - i) / (n - i)
        p_hyp[0] = p0
        for j in range(d):
            p_hyp[j + 1] = p_hyp[j] * (w - j) * (wr - j) / ((j + 1) * (n - w - wr + j + 1))
        mu1 = sum(j * p_hyp[j] for j in range(d + 1))
        var1 = sum((j - mu1) ** 2 * p_hyp[j] for j in range(d + 1))
        var0 = 2.0 * n * var1

        def block_fail_hyp(theta):
            e = math.exp(theta)
            w_t = [p_hyp[j] * (e ** j) for j in range(d + 1)]
            Z1 = sum(w_t)
            pt = [x / Z1 for x in w_t]
            jmax = d
            while jmax > 0 and pt[jmax] < 1e-18:
                jmax -= 1
            pt = pt[: jmax + 1]
            Kcap = kmax + 300

            def pmul(a, b):
                na, nb = len(a), len(b)
                nc = min(na + nb - 1, Kcap + 1)
                c = [0.0] * nc
                for i in range(na):
                    ai = a[i]
                    if ai < 1e-300:
                        continue
                    jlim = min(nb, nc - i)
                    for j in range(jlim):
                        c[i + j] += ai * b[j]
                return c

            res = [1.0]
            base = list(pt)
            expn = 2 * n2
            while expn > 0:
                if expn & 1:
                    res = pmul(res, base)
                expn >>= 1
                if expn > 0:
                    base = pmul(base, base)
            acc = 0.0
            for k in range(kmin, min(kmax + 1, len(res))):
                acc += res[k] * qt[k - kmin]
            if len(res) > kmax + 1:
                acc += sum(res[kmax + 1 :]) * qt[kmax - kmin]
            rem = max(0.0, 1.0 - sum(res))
            acc += rem * qt[kmax - kmin]
            return min(acc, 1.0), math.log(Z1)

        def log_c(theta):
            f, logZ1 = block_fail_hyp(theta)
            lf = math.log(f)
            l1f = math.log1p(-f)
            terms = [
                math.lgamma(n1 + 1) - math.lgamma(j + 1) - math.lgamma(n1 - j + 1)
                + j * lf + (n1 - j) * l1f
                for j in range(m, n1 + 1)
            ]
            return log_sum_exp(terms) + 2.0 * n * logZ1

    theta = -0.04
    h = 2e-3
    var = var0
    b = 0.0
    for _ in range(25):
        a, b, c = log_c(theta - h), log_c(theta), log_c(theta + h)
        mean = (c - a) / (2.0 * h)
        var = (c - 2.0 * b + a) / (h * h)
        step = (mean - T) / max(var, 1.0)
        if abs(step) < 1e-7:
            break
        theta -= min(max(step, -0.5), 0.5)
    # Saddle-point density factor
    density_corr = 0.5 * math.log(var0 / max(var, 1.0))
    if two_totals:
        density_corr *= 2.0
    return (-theta * T + b + density_corr) / LN2, theta


# ---------------------------------------------------------------------------
# 4. Self-checks
# ---------------------------------------------------------------------------

def run_self_checks(kl_checks):
    print("=== Built-in Mathematical Self-Checks ===")
    # Check -P'_G(eta) vs centered finite difference of P_G(eta)
    max_pg_err = 0.0
    for eta in (40.0, 200.0, 620.0, 1040.0):
        h = 1e-4 * eta
        # Finite diff on log P_G: -d(ln P_G)/deta = (-P'_G)/P_G
        fd_rate = -(log_PG(eta + h) - log_PG(eta - h)) / (2.0 * h)
        ex_rate = math.exp(log_neg_PG_prime(eta) - log_PG(eta))
        rel = abs(fd_rate - ex_rate) / ex_rate
        if rel > max_pg_err:
            max_pg_err = rel
    print(f"  [Check 1] -P'_G(eta) vs centered FD at eta=40,200,620,1040: max rel err = {max_pg_err:.3e}")
    assert max_pg_err < 1e-7, f"P_G derivative check failed: {max_pg_err}"

    # Check KL envelope identity dI_w/dr = kappa_w(r) and Hermite accuracy
    max_env_err = 0.0
    max_herm_I_err = 0.0
    max_herm_k_err = 0.0
    max_padj_err = 0.0
    for name, n, w, wr, kl_w, kl_wr, eta_test in kl_checks:
        vw = w * (n - w) / (n - 1.0)
        r_test = math.sqrt(vw * math.sqrt(2.0 * eta_test) / 2.0)
        kap_ex, I_ex = kl_w.exact_kl(r_test)
        h = 1e-4 * r_test
        _, I_p = kl_w.exact_kl(r_test + h)
        _, I_m = kl_w.exact_kl(r_test - h)
        fd_kap = (I_p - I_m) / (2.0 * h)
        env_err = abs(fd_kap - kap_ex) / kap_ex
        max_env_err = max(max_env_err, env_err)

        kap_h, I_h = kl_w.fast_kl(r_test)
        max_herm_I_err = max(max_herm_I_err, abs(I_h - I_ex) / I_ex)
        max_herm_k_err = max(max_herm_k_err, abs(kap_h - kap_ex) / kap_ex)

        _, log_Padj, log_neg_Padj_p = make_adj_functions(n, w, wr, kl_w, kl_wr)
        he = 1e-4 * eta_test
        fd_r = -(log_Padj(eta_test + he, exact=True) - log_Padj(eta_test - he, exact=True)) / (2.0 * he)
        ex_r = math.exp(log_neg_Padj_p(eta_test, exact=True) - log_Padj(eta_test, exact=True))
        max_padj_err = max(max_padj_err, abs(fd_r - ex_r) / ex_r)

    print(f"  [Check 2] Envelope theorem dI_w/dr = kappa_w(r): max rel err = {max_env_err:.3e}")
    print(f"  [Check 3] Cubic Hermite vs exact KL: max I rel err = {max_herm_I_err:.3e}, max kappa rel err = {max_herm_k_err:.3e}")
    print(f"  [Check 4] -P'_adj(eta) vs centered FD: max rel err = {max_padj_err:.3e}")
    assert max_env_err < 1e-7, f"Envelope check failed: {max_env_err}"
    assert max_herm_I_err < 1e-7, f"Hermite I check failed: {max_herm_I_err}"
    assert max_padj_err < 1e-7, f"P_adj derivative check failed: {max_padj_err}"
    print("  All self-checks PASSED.\n")


# ---------------------------------------------------------------------------
# 5. Main computation per level
# ---------------------------------------------------------------------------

def integrate_single_harmonic_pair(
    f, lv, arr, kmin, kmax, etas, log_dens_g, log_dens_a, deta, psi=0.0, zero_below_kmin=True
):
    """Integrate both Gaussian and KL-adjusted densities in one pass over eta."""
    n, n1, n2, m = lv["n"], lv["n1"], lv["n2"], lv["m"]
    w, wr = lv["w"], lv["wr"]
    vw = w * (n - w) / (n - 1.0)
    vwr = wr * (n - wr) / (n - 1.0)
    Kbar = 2.0 * w * wr * n2 / n
    gf = gamma_f(f, n, n2)
    pref = (2.0 * n2 / n) * gf * math.sqrt(2.0 * vw * vwr)
    cos_blk = [math.cos(2.0 * math.pi * f / n * (i * n2 + (n2 - 1) / 2.0) - psi) for i in range(n1)]

    npts = len(etas)
    lvals_g = [NEG_INF] * npts
    lvals_a = [NEG_INF] * npts
    best_g = NEG_INF
    best_gi = 0
    best_a = NEG_INF
    best_ai = 0

    for idx in range(npts):
        ldg = log_dens_g[idx]
        lda = log_dens_a[idx]
        skip_g = (ldg <= NEG_INF / 2) or (best_g > NEG_INF / 2 and ldg < best_g - 50.0)
        skip_a = (lda <= NEG_INF / 2) or (best_a > NEG_INF / 2 and lda < best_a - 50.0)
        if skip_g and skip_a:
            continue
        amp = pref * math.sqrt(etas[idx])
        qs = [q_lookup_linear(arr, kmin, kmax, Kbar + amp * c, zero_below_kmin) for c in cos_blk]
        lq = log_pb_tail(qs, m)
        if not skip_g:
            vg = ldg + lq
            lvals_g[idx] = vg
            if vg > best_g:
                best_g = vg
                best_gi = idx
        if not skip_a:
            va = lda + lq
            lvals_a[idx] = va
            if va > best_a:
                best_a = va
                best_ai = idx

    def finish(lvals, log_dens, best_lv, best_idx):
        if best_lv <= NEG_INF / 2:
            return NEG_INF, 0.0, 0.0, NEG_INF, NEG_INF
        s = 0.0
        for idx, lv_val in enumerate(lvals):
            if lv_val <= NEG_INF / 2 or lv_val - best_lv < -700.0:
                continue
            wt = 0.5 if (idx == 0 or idx == npts - 1) else 1.0
            s += wt * math.exp(lv_val - best_lv)
        log_int = best_lv + math.log(s * deta)
        peak_eta = etas[best_idx]
        peak_mu = Kbar + pref * math.sqrt(peak_eta)
        peak_lq = lvals[best_idx] - log_dens[best_idx]
        tail_ratio = lvals[-1] - best_lv if lvals[-1] > NEG_INF / 2 else NEG_INF
        return log_int, peak_eta, peak_mu, peak_lq, tail_ratio

    return finish(lvals_g, log_dens_g, best_g, best_gi), finish(lvals_a, log_dens_a, best_a, best_ai)


def integrate_single_harmonic(
    f, lv, arr, kmin, kmax, etas, log_dens_arr, deta, psi=0.0, zero_below_kmin=True, m_override=None
):
    """Integrate int (-P'(eta)) Q_f(m|eta) d(eta) on precomputed eta grid."""
    n, n1, n2 = lv["n"], lv["n1"], lv["n2"]
    m = lv["m"] if m_override is None else m_override
    w, wr = lv["w"], lv["wr"]
    vw = w * (n - w) / (n - 1.0)
    vwr = wr * (n - wr) / (n - 1.0)
    Kbar = 2.0 * w * wr * n2 / n
    gf = gamma_f(f, n, n2)
    pref = (2.0 * n2 / n) * gf * math.sqrt(2.0 * vw * vwr)
    cos_blk = [math.cos(2.0 * math.pi * f / n * (i * n2 + (n2 - 1) / 2.0) - psi) for i in range(n1)]

    npts = len(etas)
    lvals = [NEG_INF] * npts
    best_lv = NEG_INF
    best_idx = 0

    for idx in range(npts):
        ld = log_dens_arr[idx]
        if ld <= NEG_INF / 2:
            continue
        # Rigorous early-stop: since Q_f <= 1, if density itself is 50 nats below peak, skip
        if best_lv > NEG_INF / 2 and ld < best_lv - 50.0:
            continue
        amp = pref * math.sqrt(etas[idx])
        qs = [q_lookup_linear(arr, kmin, kmax, Kbar + amp * c, zero_below_kmin) for c in cos_blk]
        lq = log_pb_tail(qs, m)
        lv_val = ld + lq
        lvals[idx] = lv_val
        if lv_val > best_lv:
            best_lv = lv_val
            best_idx = idx

    if best_lv <= NEG_INF / 2:
        return NEG_INF, 0.0, 0.0, NEG_INF, NEG_INF

    s = 0.0
    for idx, lv_val in enumerate(lvals):
        if lv_val <= NEG_INF / 2 or lv_val - best_lv < -700.0:
            continue
        wt = 0.5 if (idx == 0 or idx == npts - 1) else 1.0
        s += wt * math.exp(lv_val - best_lv)
    log_int = best_lv + math.log(s * deta)
    peak_eta = etas[best_idx]
    peak_mu = Kbar + pref * math.sqrt(peak_eta)
    peak_lq = lvals[best_idx] - log_dens_arr[best_idx]
    tail_ratio = lvals[-1] - best_lv if lvals[-1] > NEG_INF / 2 else NEG_INF
    return log_int, peak_eta, peak_mu, peak_lq, tail_ratio


def main():
    t0 = time.time()
    # Resolve paths relative to this script's directory
    script_dir = os.path.dirname(os.path.abspath(__file__))
    root_dir = script_dir

    # Build KL solvers once per level
    solvers = {}
    kl_checks = []
    for lv in LEVELS:
        kl_w = KLSolver(lv["n"], lv["w"])
        kl_wr = KLSolver(lv["n"], lv["wr"])
        solvers[lv["name"]] = (kl_w, kl_wr)
        eta_chk = 200.0 if lv["name"] == "HQC-1" else (620.0 if lv["name"] == "HQC-3" else 1040.0)
        kl_checks.append((lv["name"], lv["n"], lv["w"], lv["wr"], kl_w, kl_wr, eta_chk))

    run_self_checks(kl_checks)

    summary_rows = []

    for lv in LEVELS:
        name = lv["name"]
        n, n1, n2, t, m, w, wr, we = (
            lv["n"], lv["n1"], lv["n2"], lv["t"], lv["m"], lv["w"], lv["wr"], lv["we"]
        )
        vw = w * (n - w) / (n - 1.0)
        vwr = wr * (n - wr) / (n - 1.0)
        m2_cyc = 2.0 * vw * vwr
        rms = math.sqrt(m2_cyc)
        Kbar = 2.0 * w * wr * n2 / n
        kl_w, kl_wr = solvers[name]
        delta_I_fn, log_Padj_fn, log_neg_Padj_p_fn = make_adj_functions(n, w, wr, kl_w, kl_wr)

        qpath = os.path.join(root_dir, lv["qtable"])
        raw_q, pos_q, kmin, kmax, rows_q = load_qtable(qpath)

        print("=" * 88)
        print(f"{name}: n={n}, n1={n1}, n2={n2}, t={t}, m=t+1={m}, w={w}, wr=we={wr}")
        print("=" * 88)

        # --- Section A: Second moments & low-pass filter ---
        print("\n[Section A] Exact Fourier second moments and block low-pass filter:")
        print(f"  v_w = {vw:.4f},  v_wr = {vwr:.4f},  E[|N_hat(f)|^2] = 2*v_w*v_wr = {m2_cyc:.2f},  RMS = {rms:.3f}")
        print(f"  Mean block load Kbar = {Kbar:.3f},  cutoff n/n2 = {n / n2:.2f}")
        f_samples = [f for f in [1, 3, 5, 10, 13, 15, 20, 25, 30, 45, n1] if f <= n1]
        print("  gamma_f: " + "  ".join(f"f={f}:{gamma_f(f, n, n2):.4f}" for f in f_samples))

        # --- Section B: Single-frequency Fourier tail table ---
        print("\n[Section B] Single-frequency Fourier tail estimates (exact KL adjustment):")
        print(
            f"  {'eta':>6s} {'A':>8s} {'Swing':>7s} {'PeakK':>6s} {'rw/w':>6s} {'rwr/wr':>6s} "
            f"{'dE[wt]':>8s} {'Gauss P_G':>10s} {'Adj P_adj':>10s} {'-dI(b)':>7s} {'M2 exp':>10s}"
        )
        print("  " + "-" * 96)
        g1 = gamma_f(1, n, n2)
        for eta in lv["bench_etas"]:
            A = rms * math.sqrt(eta)
            swing = (2.0 * n2 / n) * g1 * A
            peakK = Kbar + swing
            dI, _, rw, rwr = delta_I_fn(eta, exact=True)
            l2_pg = log_PG(eta) / LN2
            l2_padj = (log_PG(eta) - dI) / LN2 if dI is not None else float("-inf")
            dI_bits = -dI / LN2 if dI is not None else float("-inf")
            l2_m2 = -eta / LN2
            dwt = poisson_weight_change(n, w, wr, we, A)
            print(
                f"  {eta:6.0f} {A:8.1f} {swing:7.1f} {peakK:6.1f} {rw/w:6.3f} {rwr/wr:6.3f} "
                f"{dwt:8.1f} 2^{l2_pg:8.2f} 2^{l2_padj:8.2f} {dI_bits:7.2f} 2^{l2_m2:8.2f}"
            )

        # --- Section C: Single-harmonic block-error heuristic & Model 2 block-load baseline ---
        print("\n[Section C] Single-harmonic block-error heuristic (Section 4.3-4.4) & Model 2 baseline:")
        # Print single-block calibration summary around mean load
        nz_keys = [k for k in sorted(rows_q) if rows_q[k][1] > 0]
        k_mean_int = int(round(Kbar))
        b_mean, w_mean, q_mean = rows_q[k_mean_int]
        print(
            f"  qtable stats: first nonzero K={nz_keys[0]} (blocks={rows_q[nz_keys[0]][0]}, wrong={rows_q[nz_keys[0]][1]}), "
            f"at K={k_mean_int}: blocks={b_mean}, wrong={w_mean}, q={q_mean:.4e}"
        )
        m2_hyp_1, th_m2 = model2_blockload_saddle(n, n1, n2, m, w, wr, pos_q, kmin, kmax, use_hyp=True, two_totals=False)
        m2_hyp_2, _ = model2_blockload_saddle(n, n1, n2, m, w, wr, pos_q, kmin, kmax, use_hyp=True, two_totals=True)
        m2_hyp_raw, _ = model2_blockload_saddle(n, n1, n2, m, w, wr, raw_q, kmin, kmax, use_hyp=True, two_totals=False)
        m2_pois, _ = model2_blockload_saddle(n, n1, n2, m, w, wr, pos_q, kmin, kmax, use_hyp=False, two_totals=False)
        print(
            f"  Model 2 block-load (deterministic saddle): "
            f"Exact-Hyp(1-tot) 2^{m2_hyp_1:.3f} (theta={th_m2:.5f}) | "
            f"Exact-Hyp(2-tot) 2^{m2_hyp_2:.3f} | Exact-Hyp(raw) 2^{m2_hyp_raw:.3f} | "
            f"Pois 2^{m2_pois:.3f}"
        )
        flat_round = log_pb_tail([q_lookup_linear(raw_q, kmin, kmax, round(Kbar))] * n1, m) / LN2
        flat_exact = log_pb_tail([q_lookup_linear(raw_q, kmin, kmax, Kbar)] * n1, m) / LN2
        print(f"  Flat profile mu_i = round(Kbar)={round(Kbar)}: 2^{flat_round:.3f}  (mu_i = Kbar={Kbar:.2f}: 2^{flat_exact:.3f})")

        # Precompute eta grid and densities once
        eta0 = 40.0
        eta_max = lv["eta_max"]
        deta = 1.0
        npts = int(round((eta_max - eta0) / deta)) + 1
        etas = [eta0 + i * deta for i in range(npts)]
        ld_gauss = [log_neg_PG_prime(e) for e in etas]
        ld_adj = [log_neg_Padj_p_fn(e, exact=False) for e in etas]

        # Integrate over f = 1..n1-1 for both Gaussian and KL-adjusted in one pass
        f_list = list(range(1, n1))
        res_g = {}
        res_a = {}
        for f in f_list:
            rg, ra = integrate_single_harmonic_pair(f, lv, raw_q, kmin, kmax, etas, ld_gauss, ld_adj, deta, psi=0.0)
            res_g[f] = rg
            res_a[f] = ra

        sum_g_20 = log_sum_exp([res_g[f][0] for f in f_list if f <= 20])
        sum_g_all = log_sum_exp([res_g[f][0] for f in f_list])
        sum_a_20 = log_sum_exp([res_a[f][0] for f in f_list if f <= 20])
        sum_a_all = log_sum_exp([res_a[f][0] for f in f_list])

        g1_int, g1_pe, g1_pmu, g1_lq, g1_tr = res_g[1]
        a1_int, a1_pe, a1_pmu, a1_lq, a1_tr = res_a[1]
        mult_g_20 = math.exp(sum_g_20 - g1_int)
        mult_g_all = math.exp(sum_g_all - g1_int)
        mult_a_all = math.exp(sum_a_all - a1_int)

        print(f"  [Gaussian P_G]")
        k_pk_int = int(round(g1_pmu))
        b_pk, w_pk, q_pk = rows_q[k_pk_int]
        g1_tr_str = f"2^{g1_tr/LN2:.1f}" if g1_tr > NEG_INF / 2 else "0"
        print(
            f"    f=1:         2^{g1_int/LN2:.3f}  "
            f"(peak eta*={g1_pe:.0f}, peak mu={g1_pmu:.1f}, Q_1(m|eta*)=2^{g1_lq/LN2:.2f}, "
            f"P_G(eta*)=2^{log_PG(g1_pe)/LN2:.2f}, tail@eta_max={g1_tr_str})"
        )
        print(
            f"    qtable at peak K={k_pk_int}: blocks={b_pk}, wrong={w_pk}, q={q_pk:.4e} "
            f"({q_pk/q_mean:.1f}x q({k_mean_int}))"
        )
        print(
            f"    sum f=1..20: 2^{sum_g_20/LN2:.3f}  "
            f"(mult={mult_g_20:.2f}x, +{math.log2(mult_g_20):.2f} bits over f=1)"
        )
        print(
            f"    sum f=1..{n1-1}: 2^{sum_g_all/LN2:.3f}  "
            f"(mult={mult_g_all:.2f}x, +{math.log2(mult_g_all):.2f} bits over f=1)"
        )

        print(f"  [Finite-weight KL-adjusted P_adj]")
        a1_tr_str = f"2^{a1_tr/LN2:.1f}" if a1_tr > NEG_INF / 2 else "0"
        print(
            f"    f=1:         2^{a1_int/LN2:.3f}  "
            f"(peak eta*={a1_pe:.0f}, peak mu={a1_pmu:.1f}, Q_1(m|eta*)=2^{a1_lq/LN2:.2f}, "
            f"P_adj(eta*)=2^{log_Padj_fn(a1_pe, exact=True)/LN2:.2f}, tail@eta_max={a1_tr_str})"
        )
        print(
            f"    sum f=1..20: 2^{sum_a_20/LN2:.3f}"
        )
        print(
            f"    sum f=1..{n1-1}: 2^{sum_a_all/LN2:.3f}  "
            f"(mult={mult_a_all:.2f}x, +{math.log2(mult_a_all):.2f} bits over f=1; "
            f"KL shift vs Gauss = {(sum_a_all - sum_g_all)/LN2:+.2f} bits)"
        )

        # Print selected individual frequency contributions
        print("  Selected frequency breakdown (log2 contribution, peak eta*):")
        f_show = [f for f in [1, 2, 3, 5, 8, 10, 13, 15, 20, 25, 30, 40, 50] if f < n1]
        for f in f_show:
            gi, gpe, _, _, _ = res_g[f]
            ai, ape, _, _, _ = res_a[f]
            print(
                f"    f={f:2d} (gamma={gamma_f(f, n, n2):.4f}): "
                f"Gauss 2^{gi/LN2:8.3f} (eta*={gpe:4.0f}) | "
                f"KL-adj 2^{ai/LN2:8.3f} (eta*={ape:4.0f})"
            )

        # --- Sensitivity checks on f=1 ---
        print("  Sensitivity checks (f=1, Gaussian P_G):")
        # (i) Phase averaging over 16 phases
        nphi = 16
        phi_vals = [
            integrate_single_harmonic(
                1, lv, raw_q, kmin, kmax, etas, ld_gauss, deta, psi=2.0 * math.pi * k / nphi
            )[0]
            for k in range(nphi)
        ]
        phi_avg = log_sum_exp(phi_vals) - math.log(nphi)
        # (ii) Step size deta = 0.25
        deta_fine = 0.25
        npts_f = int(round((eta_max - eta0) / deta_fine)) + 1
        etas_f = [eta0 + i * deta_fine for i in range(npts_f)]
        ld_g_f = [log_neg_PG_prime(e) for e in etas_f]
        fine_int = integrate_single_harmonic(1, lv, raw_q, kmin, kmax, etas_f, ld_g_f, deta_fine, psi=0.0)[0]
        # (iii) Lower cutoff eta0 = 1.0
        etas_low = [1.0 + i * 1.0 for i in range(int(eta_max))]
        ld_g_low = [log_neg_PG_prime(e) for e in etas_low]
        low_int = integrate_single_harmonic(1, lv, raw_q, kmin, kmax, etas_low, ld_g_low, 1.0, psi=0.0)[0]
        # (iv) posgen-style log-interpolated interior zeros
        pos_int = integrate_single_harmonic(
            1, lv, pos_q, kmin, kmax, etas, ld_gauss, deta, psi=0.0, zero_below_kmin=False
        )[0]
        print(
            f"    psi=0: 2^{g1_int/LN2:.4f} | 16-phase avg: 2^{phi_avg/LN2:.4f} "
            f"(range {min(phi_vals)/LN2:.4f}..{max(phi_vals)/LN2:.4f})"
        )
        print(
            f"    deta=0.25: 2^{fine_int/LN2:.4f} (diff {(fine_int - g1_int)/LN2:+.4f} b) | "
            f"eta0=1: 2^{low_int/LN2:.4f} (diff {(low_int - g1_int)/LN2:+.4f} b)"
        )
        print(
            f"    posgen log-interp table: 2^{pos_int/LN2:.4f} (diff {(pos_int - g1_int)/LN2:+.4f} b)"
        )

        # --- Section D: HQC-1 Figure 6(b) curve, and crossover curves for HQC-3 and HQC-5 ---
        if name == "HQC-1":
            print("\n[Section D] HQC-1 Figure 6(b) curves (m = 1..18, Exact-Hyp Model 2 vs f=1 Gauss):")
            print(f"  {'m':>3s} | {'M2 Exact-Hyp':>12s} {'M2 Pois':>10s} | {'f=1 Gauss':>10s}")
            print("  " + "-" * 45)
            for mv in range(1, 19):
                m2h, _ = model2_blockload_saddle(n, n1, n2, mv, w, wr, pos_q, kmin, kmax, use_hyp=True, two_totals=False)
                m2p, _ = model2_blockload_saddle(n, n1, n2, mv, w, wr, pos_q, kmin, kmax, use_hyp=False, two_totals=False)
                fg1 = integrate_single_harmonic(1, lv, raw_q, kmin, kmax, etas, ld_gauss, deta, psi=0.0, m_override=mv)[0]
                print(f"  {mv:3d} | 2^{m2h:10.2f} 2^{m2p:8.2f} | 2^{fg1/LN2:8.2f}")
        if name in ("HQC-3", "HQC-5"):
            print(f"\n[Section D] Crossover curve m = 1..{t+2} ({name}, f=1 and passband f=1..{n1-1}):")
            print(f"  {'m':>3s} | {'f=1 Gauss':>10s} {'f=1 KL-adj':>11s} | {'All Gauss':>10s} {'All KL-adj':>11s}")
            print("  " + "-" * 56)
            m_max = t + 2
            m_vals = list(range(1, m_max + 1)) if name == "HQC-3" else (
                [1, 2, 3, 4, 6, 8, 10, 12, 15, 18, 20, 22, 24, 26, 28, 29, 30, 31]
            )
            # Single-pass DP over all m = 1..m_max simultaneously for each (f, eta)
            deta_c = 4.0
            npts_c = int(round((eta_max - eta0) / deta_c)) + 1
            etas_c = [eta0 + i * deta_c for i in range(npts_c)]
            ld_gc = [log_neg_PG_prime(e) for e in etas_c]
            ld_ac = [log_neg_Padj_p_fn(e, exact=False) for e in etas_c]
            all_g = {mv: [] for mv in m_vals}
            all_a = {mv: [] for mv in m_vals}
            f1_g = {}
            f1_a = {}
            for f in f_list:
                gf = gamma_f(f, n, n2)
                pref = (2.0 * n2 / n) * gf * math.sqrt(2.0 * vw * vwr)
                cos_blk = [math.cos(2.0 * math.pi * f / n * (i * n2 + (n2 - 1) / 2.0)) for i in range(n1)]
                lg_m = {mv: [NEG_INF] * npts_c for mv in m_vals}
                la_m = {mv: [NEG_INF] * npts_c for mv in m_vals}
                best_g_mmax = NEG_INF
                for idx in range(npts_c):
                    if best_g_mmax > NEG_INF / 2 and ld_gc[idx] < best_g_mmax - 50.0:
                        continue
                    amp = pref * math.sqrt(etas_c[idx])
                    qs = [q_lookup_linear(raw_q, kmin, kmax, Kbar + amp * c, True) for c in cos_blk]
                    # Compute exact PMF dp[0..m_max] where dp[m_max] = Pr[>= m_max]
                    dp = [0.0] * (m_max + 1)
                    dp[0] = 1.0
                    for q in qs:
                        if q <= 0.0:
                            continue
                        omq = 1.0 - q
                        dp[m_max] += dp[m_max - 1] * q
                        for k in range(m_max - 1, 0, -1):
                            dp[k] = dp[k] * omq + dp[k - 1] * q
                        dp[0] *= omq
                    # Suffix sums give Pr[>= mv] for all mv = 1..m_max
                    suf = [0.0] * (m_max + 1)
                    suf[m_max] = dp[m_max]
                    for k in range(m_max - 1, 0, -1):
                        suf[k] = suf[k + 1] + dp[k]
                    for mv in m_vals:
                        if suf[mv] > 1e-300:
                            lq = math.log(suf[mv])
                        else:
                            lq = NEG_INF
                        if lq > NEG_INF / 2:
                            lg_m[mv][idx] = ld_gc[idx] + lq
                            if ld_ac[idx] > NEG_INF / 2:
                                la_m[mv][idx] = ld_ac[idx] + lq
                    if lg_m[m_max][idx] > best_g_mmax:
                        best_g_mmax = lg_m[m_max][idx]
                for mv in m_vals:
                    for store, arr_l, f1_dict in ((all_g, lg_m[mv], f1_g), (all_a, la_m[mv], f1_a)):
                        mx = max(arr_l)
                        if mx <= NEG_INF / 2:
                            val = NEG_INF
                        else:
                            s = 0.0
                            for idx, v in enumerate(arr_l):
                                if v > NEG_INF / 2 and v - mx > -700.0:
                                    wt = 0.5 if (idx == 0 or idx == npts_c - 1) else 1.0
                                    s += wt * math.exp(v - mx)
                            val = mx + math.log(s * deta_c)
                        store[mv].append(val)
                        if f == 1:
                            f1_dict[mv] = val
            for mv in m_vals:
                fg1 = f1_g[mv]
                fa1 = f1_a[mv]
                fg_all = log_sum_exp(all_g[mv])
                fa_all = log_sum_exp(all_a[mv])
                print(
                    f"  {mv:3d} | 2^{fg1/LN2:8.2f} 2^{fa1/LN2:9.2f} | 2^{fg_all/LN2:8.2f} 2^{fa_all/LN2:9.2f}"
                )

        summary_rows.append({
            "name": name,
            "ref": lv["ref"],
            "m2_blk": m2_hyp_1,
            "m2_pois": m2_pois,
            "g1": g1_int / LN2,
            "g20": sum_g_20 / LN2,
            "gall": sum_g_all / LN2,
            "g_peak": g1_pe,
            "a1": a1_int / LN2,
            "aall": sum_a_all / LN2,
            "a_peak": a1_pe,
            "gap_g_blk": (sum_g_all / LN2) - m2_hyp_1,
            "gap_g_spec": (sum_g_all / LN2) - lv["ref"]["m2_spec"],
            "gap_a_blk": (sum_a_all / LN2) - m2_hyp_1,
            "gap_a_spec": (sum_a_all / LN2) - lv["ref"]["m2_spec"],
        })

    # --- Section E: Consolidated comparison table ---
    print("\n" + "=" * 100)
    print("[Section E] Consolidated Comparison Table (all values are log2 probability)")
    print("=" * 100)
    hdr = f"{'Quantity':<44s} | {'HQC-1':>12s} | {'HQC-3':>12s} | {'HQC-5':>12s}"
    print(hdr)
    print("-" * len(hdr))
    r1, r3, r5 = summary_rows
    lines = [
        ("Target DFR (v5.1)", r1["ref"]["target"], r3["ref"]["target"], r5["ref"]["target"]),
        ("Model 2 (specification bound)", r1["ref"]["m2_spec"], r3["ref"]["m2_spec"], r5["ref"]["m2_spec"]),
        ("Model 2 block-load (Exact-Hyp saddle)", r1["m2_blk"], r3["m2_blk"], r5["m2_blk"]),
        ("Model 2 block-load (Pois saddle)", r1["m2_pois"], r3["m2_pois"], r5["m2_pois"]),
        ("Fourier heuristic (f=1, Gaussian)", r1["g1"], r3["g1"], r5["g1"]),
        ("Fourier heuristic (f=1..20, Gaussian)", r1["g20"], r3["g20"], r5["g20"]),
        ("Fourier heuristic (passband, Gaussian)", r1["gall"], r3["gall"], r5["gall"]),
        ("Fourier heuristic (f=1, KL-adjusted)", r1["a1"], r3["a1"], r5["a1"]),
        ("Fourier heuristic (passband, KL-adjusted)", r1["aall"], r3["aall"], r5["aall"]),
    ]
    for label, v1, v3, v5 in lines:
        print(f"{label:<44s} | {v1:12.2f} | {v3:12.2f} | {v5:12.2f}")
    print("-" * len(hdr))
    p1_str = f"{r1['g_peak']:.0f} / {r1['a_peak']:.0f}"
    p3_str = f"{r3['g_peak']:.0f} / {r3['a_peak']:.0f}"
    p5_str = f"{r5['g_peak']:.0f} / {r5['a_peak']:.0f}"
    print(f"{'Peak eta* (f=1, Gauss / KL-adj)':<44s} | {p1_str:>12s} | {p3_str:>12s} | {p5_str:>12s}")
    print(f"{'Gap: Gauss passband vs M2 blk-Hyp (bits)':<44s} | {r1['gap_g_blk']:+12.2f} | {r3['gap_g_blk']:+12.2f} | {r5['gap_g_blk']:+12.2f}")
    print(f"{'Gap: KL-adj passband vs M2 blk-Hyp (bits)':<44s} | {r1['gap_a_blk']:+12.2f} | {r3['gap_a_blk']:+12.2f} | {r5['gap_a_blk']:+12.2f}")
    print(f"{'Gap: Gauss passband vs M2 spec (bits)':<44s} | {r1['gap_g_spec']:+12.2f} | {r3['gap_g_spec']:+12.2f} | {r5['gap_g_spec']:+12.2f}")
    print(f"{'Gap: KL-adj passband vs M2 spec (bits)':<44s} | {r1['gap_a_spec']:+12.2f} | {r3['gap_a_spec']:+12.2f} | {r5['gap_a_spec']:+12.2f}")
    print(f"\nElapsed wall time: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
