#!/usr/bin/env python3
"""
toy_even_odd.py

Reproduces Example 1 and Figure 2(b) (Section 3.1: The even-odd imbalance)
on Z[X]/(X^{2m} - 1) with 2m = 17670, omega = 67, omega_r = 76 using only
the Python 3 standard library.
"""

import math


def log_sum_exp(vals):
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def hyp_pmf(N, K, n, k):
    if k < 0 or k > K or k > n or (n - k) > (N - K):
        return 0.0
    return math.comb(K, k) * math.comb(N - K, n - k) / math.comb(N, n)


def main():
    m = 8835
    two_m = 2 * m  # 17670
    w = 67
    wr = 76
    W = w * wr     # 5092
    D_bench = 1054

    # 1. Exact product uv on Z[X]/(X^{17670} - 1)
    pu = [hyp_pmf(two_m, m, w, k) for k in range(w + 1)]
    pv = [hyp_pmf(two_m, m, wr, k) for k in range(wr + 1)]

    # Pr[u(-1) >= 31] (u0 >= 49) and Pr[v(-1) >= 34] (v0 >= 55)
    p_u_ge31 = sum(pu[k] for k in range(49, w + 1))
    p_v_ge34 = sum(pv[k] for k in range(55, wr + 1))
    prop1_lb = 2.0 * p_u_ge31 * p_v_ge34

    var_prod = w * wr * (two_m - w) * (two_m - wr) / ((two_m - 1) ** 2)

    def prod_tail(D):
        return sum(
            pu[u0] * pv[v0]
            for u0 in range(w + 1)
            for v0 in range(wr + 1)
            if (2 * u0 - w) * (2 * v0 - wr) >= D
        )

    # 2. Exact single-product Model 2 on Z_{17670}
    # M_0 = sum_{c even} H_c and M_1 = sum_{c odd} H_c are independent sums of m i.i.d.
    # Hyp(2m, w, wr) coordinates conditioned on M_0 + M_1 = W.
    # Compute log f_k = log([z^k] M_H(z)^m) for 0 <= k <= W via the positive recurrence
    #   k * p_0 * f_k = sum_{j=1}^{min(d,k)} ((m + 1)*j - k) * p_j * f_{k-j}.
    # Since m = 8835 > W = 5092, every coefficient (m + 1)*j - k > 0 (zero cancellation).
    d = min(w, wr)
    p = [hyp_pmf(two_m, w, wr, j) for j in range(d + 1)]
    log_p = [math.log(x) if x > 0.0 else -1e300 for x in p]

    log_f = [0.0] * (W + 1)
    log_f[0] = m * log_p[0]
    for k in range(1, W + 1):
        terms = []
        for j in range(1, min(d, k) + 1):
            if p[j] > 0.0:
                terms.append(math.log((m + 1) * j - k) + log_p[j] + log_f[k - j])
        log_f[k] = log_sum_exp(terms) - math.log(k) - log_p[0]

    # Joint conditioned distribution of M_0 given M_0 + M_1 = W
    log_joint = [log_f[k] + log_f[W - k] for k in range(W + 1)]
    log_Z = log_sum_exp(log_joint)
    pmf_M0 = [math.exp(v - log_Z) for v in log_joint]

    # Variance of M_0 - M_1 = 2*M_0 - W
    var_m2 = sum(((2 * k - W) ** 2) * pmf_M0[k] for k in range(W + 1))

    def m2_tail(D):
        k_min = (W + D + 1) // 2  # smallest integer k with 2*k - W >= D
        return math.exp(log_sum_exp(log_joint[k_min:]) - log_Z)

    # 3. Reference independent sign sum S_5092
    k_s = (W + D_bench + 1) // 2
    p_s5092 = sum(math.comb(W, k) for k in range(k_s, W + 1)) / (2 ** W)

    print(f"=== Example 1: Even-odd imbalance on Z_{two_m} (omega={w}, omega_r={wr}, W={W}) ===")
    print(f"  Pr[u(-1) >= 31] = 2^{math.log2(p_u_ge31):.2f}")
    print(f"  Pr[v(-1) >= 34] = 2^{math.log2(p_v_ge34):.2f}")
    print(f"  Prop 1(3) lower bound at (31, 34): 2^{math.log2(prop1_lb):.2f}")
    print()
    print(f"  {'Model':<32s} | {'Var(M0 - M1)':>12s} | {'Pr[M0 - M1 >= 1054]':>20s}")
    print("  " + "-" * 72)
    print(f"  {'Product uv':<32s} | {var_prod:12.2f} | 2^{math.log2(prod_tail(D_bench)):8.2f}")
    print(f"  {'Single-product Model 2':<32s} | {var_m2:12.2f} | 2^{math.log2(m2_tail(D_bench)):8.2f}")
    print(f"  {'Independent signs S_5092':<32s} | {float(W):12.2f} | 2^{math.log2(p_s5092):8.2f}")
    gap = math.log2(prod_tail(D_bench)) - math.log2(m2_tail(D_bench))
    print(f"\n  Tail gap at D = {D_bench}: {gap:.1f} bits")

    print("\n=== Figure 2(b): Exact log2 Pr[M_0 - M_1 >= D] ===")
    Ds = list(range(0, 1001, 50)) + [1054, 1100]
    print(f"  {'D':>5s} | {'Product':>10s} | {'Model 2':>10s}")
    print("  " + "-" * 32)
    for D in Ds:
        lp = math.log2(prod_tail(D))
        lm = math.log2(m2_tail(D))
        print(f"  {D:5d} | {lp:10.2f} | {lm:10.2f}")


if __name__ == "__main__":
    main()
