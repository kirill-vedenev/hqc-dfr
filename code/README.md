# Numerical, Simulation, and Interval-Certified Code

This directory reproduces every numerical table, plot, and interval-certified single-frequency bound in the paper using only a standard C/C++ compiler (`cc`, `c++`) and the **Python 3 standard library** (no third-party Python packages required).

---

## Quick Start

```bash
# 1. Fast reproduction (~2 min): Tables 2–6, Example 1, Figures 2 & 6–12
make fast

# 2. Interval-certified C bounds (~10 min): Appendix B.5, Tables 7–9
make certified
```

---

## Paper-to-Code Map

| Paper element | File(s) | Command | Typical runtime |
|---|---|---|---|
| **Table 2** (Model 1 & Model 2 specification baselines) | `prelim/eq9.c` | `cc -O2 prelim/eq9.c -o prelim/eq9 -lm && ./prelim/eq9 1 && ./prelim/eq9 3 && ./prelim/eq9 5` | ~10 s |
| **Example 1 & Figure 2(b)** (even–odd imbalance on $\mathbb{Z}_{17\,670}$) | `prelim/toy_even_odd.py` | `python3 prelim/toy_even_odd.py` | <1 s |
| **Sections 3.2–4, Tables 3–5, Figure 8** (Fourier moments, $\gamma_f$, multi-block estimates, Model 2 block-load baseline) | `estimates/fourier_estimates.py`, `estimates/data/qtable_hqc*.txt` | `python3 estimates/fourier_estimates.py` | ~1.5 min |
| **Section 5, Table 6, Figures 10–12** (weak-key concentration, low-frequency trade-off, $f=18$ resonance, offline filtering) | `estimates/weak_key_estimates.py`, `estimates/data/qtable_hqc*.txt` | `python3 estimates/weak_key_estimates.py` | ~20 s |
| **Appendix B.5, Table 7** (interval-certified bounds for HQC-1) | `certified-bounds/fourier_bounds.c` | `cc -O3 -pthread certified-bounds/fourier_bounds.c -o certified-bounds/fourier_bounds -lm && ./certified-bounds/fourier_bounds` | ~1 min |
| **Appendix B.5, Tables 8–9** (interval-certified bounds for HQC-3 and HQC-5) | `certified-bounds/fourier_bounds_levels.c` | `cc -O3 -pthread certified-bounds/fourier_bounds_levels.c -o certified-bounds/fourier_bounds_levels -lm && ./certified-bounds/fourier_bounds_levels 3 && ./certified-bounds/fourier_bounds_levels 5` | ~9 min |
| **Sections 4.2 & 4.5** (regenerating `qtable_hqc*.txt` with the unmodified $\mathrm{RM}(1,7)^\nu$ decoder) | `single-block-sim/calibgen.cpp`, `single-block-sim/build.sh` | `HQC_REF_SRC=/path/to/hqc-v5.1/src ./single-block-sim/build.sh` | varies by sample count |

---

## Notes

- **Strict IEEE-754 compilation:** Do **not** compile `fourier_bounds.c` or `fourier_bounds_levels.c` with `-ffast-math` or similar flags that relax IEEE-754 rounding semantics.
- **Reference outputs:** Pre-recorded reference outputs (with wall-clock timing lines stripped) live in `certified-bounds/outputs/` and `estimates/outputs/` for quick comparison.
- **Single-block calibration tables:** `estimates/data/qtable_hqc{1,3,5}.txt` contain the precomputed empirical inner-decoder error rates $q_{\mathrm{blk}}(K)$ measured on the unmodified HQC v5.1 reference $\mathrm{RM}(1,7)^\nu$ decoder, so `fourier_estimates.py` and `weak_key_estimates.py` run directly without needing the HQC reference C package. To regenerate the tables from scratch, download the official HQC specification v5.1 reference implementation and follow `single-block-sim/build.sh`.
