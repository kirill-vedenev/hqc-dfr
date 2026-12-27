# HQC Single-Frequency Fourier Tail Analysis — Verification Artifact

This repository contains the complete reproducibility and formal-verification artifact accompanying the paper 'On Modeling Gaps in HQC DFR Estimates'.

It is organized into two self-contained components:

- **[`code/`](code/)** (`~250 KB`, standard C/C++ and Python 3 stdlib only): reproduces all numerical tables, plots, single-block calibration inputs, and IEEE-754 interval-certified single-frequency bounds for HQC-1, HQC-3, and HQC-5 (Tables 2–9, Example 1, Figures 2 and 6–12).
- **[`lean/`](lean/)** (`8.9 MB`, Lean `v4.36.0` + Mathlib `v4.36.0`): formally proves the entire non-asymptotic theory of Appendix B (Lemmas 1–4 and Propositions 7–8), proves soundness of dyadic certificate verifiers, and kernel-verifies the HQC-1 separation theorems with zero `sorry` and zero custom axioms.

---

## Quick Verification Guide

| Verification tier | Directory | Command(s) | Requirements | Time |
|---|---|---|---|---|
| **1. Numerical tables & plots** (Tables 2–6, Ex. 1, Figs. 2 & 6–12) | `code/` | `make fast` | `cc`, Python 3 (stdlib only) | ~2 min |
| **2. Interval-certified C bounds** (Appendix B.5, Tables 7–9) | `code/` | `make certified` | `cc` with pthreads, `-lm` | ~10 min |
| **3. Lean 4 theory + HQC-1 Model 2 bounds** (App. B proofs & Table 7 M2) | `lean/` | `lake exe cache get && LEAN_NUM_THREADS=1 lake build && lake env lean -DwarningAsError=true Audit.lean` | [elan](https://github.com/leanprover/elan) (Lean `v4.36.0`), $\le 8$ GiB RAM | ~4 min |
| **4. Full Lean 4 HQC-1 cyclic & gap replay** (88 modules + `leanchecker`) | `lean/` | `./build_full_hqc1.sh && lake env lean -DwarningAsError=true AuditFull.lean` | Lean `v4.36.0`, $\ge 32$ GiB RAM | ~1 hr |

See **[`code/README.md`](code/README.md)** and **[`lean/README.md`](lean/README.md)** for complete instructions, `leanchecker` replay commands, escape-hatch checks, and detailed mappings from each theorem and table in the paper to the corresponding source files.

---

## Repository Structure

```text
.
├── README.md                          # This overview
├── LICENSE                            # Apache License, Version 2.0
├── .gitignore
├── code/                              # Numerical, simulation, and interval-certified C/Python code
│   ├── Makefile
│   ├── README.md
│   ├── prelim/                        # Table 2 (eq9.c) and Example 1 / Fig. 2(b) (toy_even_odd.py)
│   ├── estimates/                     # Sections 3–5 Python scripts + precomputed qtable_hqc{1,3,5}.txt
│   ├── certified-bounds/              # Appendix B.5 interval-certified C programs + reference logs
│   └── single-block-sim/              # RM(1,7)^nu single-block calibration harness (calibgen.cpp)
└── lean/                              # Standalone Lean 4.36.0 / Mathlib v4.36.0 formalization
    ├── README.md
    ├── lean-toolchain
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── FourierBounds.lean
    ├── FourierBounds/                 # 88 modules (App. B theory, verifier engines, HQC-1 certificates)
    ├── Audit.lean                     # Axiom audit for the default target (37 theorems)
    ├── AuditFull.lean                 # Exhaustive 88-module environment & axiom audit
    ├── build_full_hqc1.sh             # RAM-budgeted staged build for all 72 optional HQC-1 modules
    └── scripts/gen_hqc1.py            # Untrusted certificate generator (outside TCB)
```

---

## License

This artifact is licensed under the **Apache License, Version 2.0** (`SPDX-License-Identifier: Apache-2.0`). See [LICENSE](LICENSE) for full terms.
