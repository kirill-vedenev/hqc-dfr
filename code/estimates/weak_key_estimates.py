#!/usr/bin/env python3
"""
weak_key_estimates.py

Computes and self-checks all numbers, table entries, TikZ plot coordinates,
Monte Carlo key-tail checks, discrete-sampling resonance checks, and offline
ciphertext filtering estimates for Section 5 (Weak keys) of the paper.

Uses only the Python 3 standard library and helpers from fourier_estimates.py.
"""

import math
import os
import random
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import fourier_estimates as fe

LN2 = math.log(2.0)

# Reference values from Table 5 (tab:hqc-fourier-comparison) and fourier_estimates_out.txt
REF_F1_GAUSS = {
    "HQC-1": -122.512,
    "HQC-3": -174.583,
    "HQC-5": -228.409,
}
REF_M2_BLK = {
    "HQC-1": -130.711,
    "HQC-3": -198.149,
    "HQC-5": -261.736,
}

TABLE_US = {
    "HQC-1": [10.0, 15.0, 20.0, 25.0, 30.0],
    "HQC-3": [10.0, 20.0, 30.0, 40.0],
    "HQC-5": [15.0, 20.0, 30.0, 45.0],
}

PANEL_A_US = {
    "HQC-1": [8.0, 9.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 22.0, 24.0, 26.0, 28.0, 30.0, 33.0, 36.0, 40.0, 44.0, 48.0],
    "HQC-3": [8.0, 9.0, 10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 22.0, 25.0, 28.0, 31.0, 35.0, 38.0, 42.0, 46.0, 50.0],
    "HQC-5": [10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 23.0, 26.0, 29.0, 32.0, 36.0, 40.0, 44.0, 48.0, 52.0],
}

TAIL_SHARE_THRESHOLDS = {
    "HQC-1": [15.0, 20.0, 25.0],
    "HQC-3": [25.0, 30.0, 35.0],
    "HQC-5": [35.0, 40.0, 45.0],
}


def extend_kl_knots(solver):
    """Extend KLSolver Hermite knots up to kappa=12 so fast_kl covers large moduli."""
    for kap in [6.5, 7.0, 8.0, 9.0, 10.0, 12.0]:
        r, kl, _ = solver.eval_at_kappa(kap)
        solver.knots_r.append(r)
        solver.knots_I.append(kl)
        solver.knots_k.append(kap)


def log_sum_exp(vals):
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def main():
    t0 = time.time()
    out_lines = []

    def emit(line=""):
        print(line)
        out_lines.append(line)

    emit("=== Weak-Key Estimates for HQC-1, HQC-3, and HQC-5 (Section 5) ===")
    emit()

    for lvl in fe.LEVELS:
        name = lvl["name"]
        n, n1, n2, t, m = lvl["n"], lvl["n1"], lvl["n2"], lvl["t"], lvl["m"]
        w, wr, we = lvl["w"], lvl["wr"], lvl["we"]
        vw = w * (n - w) / (n - 1.0)
        vwr = wr * (n - wr) / (n - 1.0)
        Kbar = 2.0 * w * wr * n2 / n
        qtable_path = os.path.join(SCRIPT_DIR, lvl["qtable"])
        raw_q, _, kmin, kmax, _ = fe.load_qtable(qtable_path)

        kl_w = fe.KLSolver(n, w)
        kl_wr = fe.KLSolver(n, wr)
        extend_kl_knots(kl_w)
        extend_kl_knots(kl_wr)

        gammas = [
            abs(math.sin(math.pi * f * n2 / n) / (n2 * math.sin(math.pi * f / n)))
            for f in range(1, n1)
        ]
        gamma1 = gammas[0]

        def Q_log(eta, f=1, psi=0.0):
            A = math.sqrt(2.0 * vw * vwr * eta)
            amp = (2.0 * n2 / n) * gammas[f - 1] * A
            qs = []
            for i in range(n1):
                theta = (2.0 * math.pi * f / n) * (i * n2 + (n2 - 1) / 2.0) - psi
                mu = Kbar + amp * math.cos(theta)
                qs.append(fe.q_lookup_linear(raw_q, kmin, kmax, mu, zero_below_kmin=True))
            return fe.log_pb_tail(qs, m)

        # Fine eta grid up to 2 * lvl["eta_max"] (4000, 8000, 12000)
        eta_max = int(lvl["eta_max"] * 2.0)
        deta = 2.0
        etas_all = [float(e) for e in range(1, eta_max, int(deta))]
        logQ1_all = [Q_log(e, 1) for e in etas_all]

        def eval_Qbar_G(u, eta0=40.0):
            vals = []
            best = (-1e300, 0.0)
            for e, lq in zip(etas_all, logQ1_all):
                if e < eta0:
                    continue
                v = math.log(2.0 / u) - 2.0 * e / u + lq
                vals.append(v)
                if v > best[0]:
                    best = (v, e)
            return log_sum_exp(vals) + math.log(deta), best[1]

        def eval_Qbar_KL(u, eta0=40.0):
            vals = []
            best = (-1e300, 0.0, 0.0)
            for e, lq in zip(etas_all, logQ1_all):
                if e < eta0:
                    continue
                rwr = math.sqrt(vwr * e / u)
                if rwr >= kl_wr.knots_r[-1]:
                    continue
                kwr, Iwr = kl_wr.fast_kl(rwr)
                rate = kwr * rwr / e
                if rate <= 0.0:
                    continue
                v = math.log(rate) - 2.0 * Iwr + lq
                vals.append(v)
                if v > best[0]:
                    best = (v, e, rwr / wr)
            return log_sum_exp(vals) + math.log(deta), best[1], best[2]

        # 1. Tonelli disaggregation self-check (du = 0.1, centered midpoints + integer peak refinement)
        du = 0.1
        u_grid = [0.05 + k * du for k in range(int(120.0 / du))]
        u_contribs = []
        peak_u = (-1e300, 0.0, 0.0)
        for u in u_grid:
            lQ, _ = eval_Qbar_G(u, eta0=40.0)
            c = math.log(u) - u + lQ
            u_contribs.append((u, c, lQ))
            if c > peak_u[0]:
                peak_u = (c, u, lQ)
        # Refine exact peak u* on step 0.01 around peak_u[1]
        for k in range(-20, 21):
            u_try = peak_u[1] + 0.01 * k
            if u_try <= 0.0:
                continue
            lQ, _ = eval_Qbar_G(u_try, eta0=40.0)
            c = math.log(u_try) - u_try + lQ
            if c > peak_u[0]:
                peak_u = (c, u_try, lQ)
        mc = max(c for _, c, _ in u_contribs)
        avg_from_u = (mc + math.log(sum(math.exp(c - mc) for _, c, _ in u_contribs) * du)) / LN2
        tonelli_diff = abs(avg_from_u - REF_F1_GAUSS[name])
        assert tonelli_diff < 0.005, f"Tonelli check failed for {name}: diff={tonelli_diff:.5f}"

        # Sensitivity check: eta0 = 0 vs eta0 = 40 for u >= 10
        max_eta0_diff = 0.0
        for u in TABLE_US[name]:
            q0, _ = eval_Qbar_G(u, eta0=0.0)
            q40, _ = eval_Qbar_G(u, eta0=40.0)
            max_eta0_diff = max(max_eta0_diff, abs(q0 - q40) / LN2)
        assert max_eta0_diff < 0.02, f"eta0 sensitivity check failed for {name}: {max_eta0_diff}"

        # 2. Peak key energy u* and tail shares
        tot_mass = sum(math.exp(c - mc) for _, c, _ in u_contribs)
        eta_star_ref = lvl["bench_etas"][-1]
        s2e = math.sqrt(2.0 * eta_star_ref)

        # 3. Full passband frequency scaling check across ALL f = 1..20 (both psi=0 and 100-phase average)
        n_psi = 100
        q1_ref = Q_log(eta_star_ref, 1, 0.0) / LN2
        q1_avg_ref = (log_sum_exp([Q_log(eta_star_ref, 1, 2.0 * math.pi * j / n_psi) for j in range(n_psi)]) - math.log(n_psi)) / LN2
        freq_diffs = []
        freq_avg_diffs = []
        for f in range(1, 21):
            ratio = gamma1 / gammas[f - 1]
            eta_f = eta_star_ref * ratio * ratio
            qf0 = Q_log(eta_f, f, 0.0) / LN2
            freq_diffs.append((f, qf0 - q1_ref))
            q_psis = [Q_log(eta_f, f, 2.0 * math.pi * j / n_psi) for j in range(n_psi)]
            q_avg = (log_sum_exp(q_psis) - math.log(n_psi)) / LN2
            freq_avg_diffs.append((f, q_avg - q1_avg_ref))
        worst_f0 = max(freq_diffs, key=lambda x: abs(x[1]))
        worst_favg = max(freq_avg_diffs, key=lambda x: abs(x[1]))

        # 4. Passband key tail P_key(u) (Gaussian and KL) using u_f = (gamma_1 / gamma_f)^2 * u
        def log_pkey_G(u, F=20):
            lps = []
            for f in range(1, min(F, n1 - 1) + 1):
                uf = ((gamma1 / gammas[f - 1]) ** 2) * u
                lps.append(math.log(1.0 + uf) - uf)
            if max(lps) > -10.0:
                p_none = 1.0
                for lp in lps:
                    p_none *= max(0.0, 1.0 - math.exp(lp))
                return math.log(max(1e-300, 1.0 - p_none))
            return log_sum_exp(lps)

        def log_pkey_KL(u, F=20):
            lps = []
            for f in range(1, min(F, n1 - 1) + 1):
                uf = ((gamma1 / gammas[f - 1]) ** 2) * u
                rw = math.sqrt(uf * vw / 2.0)
                if rw >= kl_w.knots_r[-1]:
                    continue
                _, Iw = kl_w.fast_kl(rw)
                lps.append(math.log(1.0 + uf) - 2.0 * Iw)
            if not lps:
                return -1e300
            if max(lps) > -10.0:
                p_none = 1.0
                for lp in lps:
                    p_none *= max(0.0, 1.0 - math.exp(lp))
                return math.log(max(1e-300, 1.0 - p_none))
            return log_sum_exp(lps)

        # Fixed-seed Monte Carlo check on N = 10,000 uniform keys for U_eff = max_{f=1..20} (gamma_f/gamma_1)^2 U_f
        F_pass = 20
        rng = random.Random(42)
        N_mc = 10000
        twopi_f_n = [2.0 * math.pi * f / n for f in range(1, F_pass + 1)]
        g_ratio2 = [(gammas[f - 1] / gamma1) ** 2 for f in range(1, F_pass + 1)]
        max_ueffs = []
        for _ in range(N_mc):
            sx = rng.sample(range(n), w)
            sy = rng.sample(range(n), w)
            best_u = 0.0
            for idx in range(F_pass):
                ang = twopi_f_n[idx]
                rx = sum(math.cos(ang * j) for j in sx)
                ix = sum(math.sin(ang * j) for j in sx)
                ry = sum(math.cos(ang * j) for j in sy)
                iy = sum(math.sin(ang * j) for j in sy)
                ueff = g_ratio2[idx] * (rx * rx + ix * ix + ry * ry + iy * iy) / vw
                if ueff > best_u:
                    best_u = ueff
            max_ueffs.append(best_u)

        emit("=" * 88)
        emit(f"{name}: n={n}, n1={n1}, n2={n2}, t={t}, m={m}, w={w}, wr={wr}, M2=2^{REF_M2_BLK[name]:.3f}")
        emit("=" * 88)
        emit(f"[Self-check 1] Tonelli int u e^-u Qbar_1(m|u) du = 2^{avg_from_u:.3f} vs ref 2^{REF_F1_GAUSS[name]:.3f} (diff={tonelli_diff:.4f} b) PASS")
        emit(f"[Self-check 2] Max |Qbar_1(eta0=0) - Qbar_1(eta0=40)| over table u = {max_eta0_diff:.5f} b PASS")
        emit(f"[Self-check 3] Passband scaling Q_f(m|eta*(g1/gf)^2) - Q_1(m|eta) across ALL f=1..20 at eta={eta_star_ref:.0f}:")
        emit("   psi=0 worst: f=" + f"{worst_f0[0]} ({worst_f0[1]:+.3f}b) | phase-avg worst: f={worst_favg[0]} ({worst_favg[1]:+.3f}b)")
        emit("   all |psi=0 diff| > 0.25b: " + ", ".join(f"f={f}:{d:+.3f}b" for f, d in freq_diffs if abs(d) > 0.25))
        emit("   all |avg diff|   > 0.25b: " + ", ".join(f"f={f}:{d:+.3f}b" for f, d in freq_avg_diffs if abs(d) > 0.25))

        emit(f"\n[Section 1] Concentration on weak keys (f=1):")
        emit(f"  Peak u* = {peak_u[1]:.2f} (sqrt(2*eta*) = {s2e:.2f}), Qbar_1(m|u*) = 2^{peak_u[2]/LN2:.2f}, gap vs M2 = {peak_u[2]/LN2 - REF_M2_BLK[name]:+.1f} b")
        emit(f"  Single-freq tail at u*: (1+u*)e^-u* = 2^{(math.log(1+peak_u[1]) - peak_u[1])/LN2:.2f}, passband P_key(u*) = 2^{log_pkey_G(peak_u[1])/LN2:.2f}")
        for u0 in TAIL_SHARE_THRESHOLDS[name]:
            sh = sum(math.exp(c - mc) for u, c, _ in u_contribs if u >= u0) / tot_mass
            emit(f"  Share of f=1 integral from U_1 >= {u0:4.1f}: {100.0 * sh:5.1f}%")

        emit(f"\n[Section 2] Monte Carlo key-tail check (N={N_mc}, seed=42, f=1..20):")
        for u_mc in [6.0, 8.0, 10.0, 12.0]:
            cnt = sum(1 for v in max_ueffs if v >= u_mc)
            lp_g = log_pkey_G(u_mc) / LN2
            lp_kl = log_pkey_KL(u_mc) / LN2
            mc_str = f"2^{math.log(cnt / N_mc) / LN2:6.2f} ({cnt}/{N_mc})" if cnt > 0 else f"0/{N_mc}"
            emit(f"  u={u_mc:4.1f} | Gauss P_key: 2^{lp_g:6.2f} | KL P_key: 2^{lp_kl:6.2f} | MC: {mc_str}")

        emit(f"\n[Section 3] Table tab:weak-keys values:")
        emit("   u  | (1+u)e^-u | P_key(u) | Qbar_1(G) | Gap vs M2 | rw/w | rwr/wr(G) | peak_eta(G)")
        for u in TABLE_US[name]:
            k1 = (math.log(1.0 + u) - u) / LN2
            kp = log_pkey_G(u) / LN2
            qG, peta = eval_Qbar_G(u, eta0=40.0)
            rw_rat = math.sqrt(u * vw / 2.0) / w
            rwr_rat_G = math.sqrt(vwr * peta / u) / wr
            gap = qG / LN2 - REF_M2_BLK[name]
            emit(
                f" {u:4.1f} | 2^{k1:6.2f}  | 2^{kp:6.2f} | 2^{qG/LN2:7.2f} | {gap:+6.1f} b  | {rw_rat:.2f} |   {rwr_rat_G:.3f}   | {peta:6.0f}"
            )

        if name == "HQC-1":
            emit(f"\n[Section 4] Offline ciphertext filtering example (HQC-1, f=1):")
            for u_fb, v_fb in [(20.0, 36.0)]:
                cfilt_G = (v_fb - math.log(1.0 + v_fb)) / LN2
                rwr_fb = math.sqrt(v_fb * vwr / 2.0)
                N_th = 400
                lqs = [Q_log(0.5 * u_fb * v_fb * (j + 0.5) / N_th, 1) for j in range(N_th)]
                log2_qsub = (log_sum_exp(lqs) - math.log(N_th)) / LN2
                qD_fb = -log2_qsub
                qH_G = qD_fb + cfilt_G
                pk1_fb = -(math.log(1.0 + u_fb) - u_fb) / LN2
                emit(
                    f"  u={u_fb:.0f} (key 2^-{pk1_fb:.1f}), v={v_fb:.0f} (r_wr/wr={rwr_fb/wr:.3f}): "
                    f"q_fail=2^{log2_qsub:.2f} (q_D=2^{qD_fb:.2f}), c_filt=2^{cfilt_G:.2f}, "
                    f"q_H(cond)=2^{qH_G:.2f}, q_H/P_1f=2^{qH_G + pk1_fb:.2f}"
                )

        emit(f"\n[Section 5] TikZ coordinates for Figures 10 and 11:")
        pts_a = []
        for u in PANEL_A_US[name]:
            kp = log_pkey_G(u) / LN2
            qG, _ = eval_Qbar_G(u, eta0=40.0)
            pts_a.append(f"({kp:.2f},{qG/LN2:.2f})")
        emit("  Panel (a) (log2 P_key(u), log2 Qbar_1(m|u)):")
        emit("    " + " ".join(pts_a))

        pts_b = []
        u_b_list = [float(k) for k in range(2, 66, 2)]
        # Find exact peak over u_grid
        max_c = peak_u[0]
        for u in u_b_list:
            lQ, _ = eval_Qbar_G(u, eta0=40.0)
            c = math.log(u) - u + lQ
            rel = math.exp(c - max_c)
            pts_b.append(f"({u:.0f},{rel:.4f})")
        emit("  Panel (b) (u, normalized u*e^-u*Qbar_1(m|u)):")
        emit("    " + " ".join(pts_b))
        emit()

    emit(f"Elapsed wall time: {time.time() - t0:.2f} s")

    out_dir = os.path.join(SCRIPT_DIR, "outputs")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "weak_key_estimates_out.txt")
    with open(out_path, "w") as f:
        f.write("\n".join(out_lines) + "\n")
    print(f"\nWrote {os.path.relpath(out_path, SCRIPT_DIR)}")


if __name__ == "__main__":
    main()
