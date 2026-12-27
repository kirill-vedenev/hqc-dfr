# Certified Single-Frequency Fourier Tail Bounds for HQC (Lean 4)

This directory contains the standalone **Lean 4** (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`) formalization and kernel-verified certificates accompanying Appendix B (*Certified single-frequency tail bounds*) of the paper.

It proves the complete non-asymptotic single-frequency Fourier tail theory for arbitrary prime $n \ge 3$ and nonzero frequency $f \in \mathbb{Z}_n \setminus \{0\}$, proves soundness of dyadic certificate checkers, and kernel-verifies the HQC-1 ($n = 17\,669$, $\omega = 67$, $\omega_r = 76$) separation theorems between HQC cyclic noise and Model 2.

---

## Trust Model

- **Zero escape hatches:** No `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` / `implemented_by` declarations.
- **Standard axioms only:** Every theorem across all 88 modules (`69,631` constants, `2,370` theorem declarations) depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Kernel-checked arithmetic:** Every closed numerical certificate is checked by Lean's kernel reducer (`decide +kernel`). The Python generator (`scripts/gen_hqc1.py`) is entirely outside the trusted computing base.
- **Strict compilation and replay:** All modules build with `-DwarningAsError=true` (configured in `lakefile.toml`) and pass independent verification via `lake env leanchecker`.

---

## Paper-to-Lean Map

### 1. Default Target (`FourierBounds`, 16 modules, ~4 min build)

Built by default via `lake build`:

| Paper reference | Lean module | Main theorems |
|---|---|---|
| Core definitions (Sec. 3.3, App. B) | `FourierBounds/Basic.lean` | `R_w`, `fourierCoeff`, `cyclicNoiseCoeff`, `PW`, `probModel2`, `threshA`, `gaussTailPG` |
| Lemma 1 (`lem:phase-shift`) | `FourierBounds/PhaseShift.lean` | `phase_shift_single`, `phase_shift_pair` |
| Lemma 2 (`lem:abel-inversion`) | `FourierBounds/AbelInversion.lean` | `abelKernel_strictMonoOn`, `abelKernel_strictAntiOn`, `abelKernel_eq_abelMax_iff`, `abelKernel_circ_avg`, `abel_midpoint_error`, `abel_upper_bound`, `abel_lower_bound`, `abel_quantized_bounds` |
| Lemma 3 (`lem:quantized-tilt`) | `FourierBounds/QuantizedTilt.lean` | `quantized_envelope_bounds`, `tilted_pmf_identity`, `dp_invariant_step` |
| Lemma 4 (`lem:monotone-kernels`) | `FourierBounds/MonotoneKernel.lean` | `arc_discrete_bounds`, `arcKernel_eq_circ_avg` |
| Proposition 7 (`prop:cyclic-measure-dom`) | `FourierBounds/MeasureDom.lean` | `cyclic_measure_domination_general`, `cyclic_measure_domination`, `radial_grid_measures_dom` |
| Proposition 8 (`prop:model2-ub`) | `FourierBounds/Model2.lean` | `besselI0_scaled_upper`, `besselI0_scaled_lower`, `cos_pow_sum_zmod`, `hypProb_symm`, `PW_pos`, `model2_fourier_upper_bound` |
| Certificate verifier soundness | `FourierBounds/Cert/{ElemBounds,Kronecker,Model2Engine,CyclicEngine}.lean` | `verifyPW_sound`, `verifyModel2Cert_sound`, `verifyCosineBins_sound`, `verifyTiltLo_sound`, `verifyTiltHi_sound`, `verifyCyclic2D_sound`, `verifyGaussLower_sound` |
| HQC-1 base & Model 2 bounds (Table 7) | `FourierBounds/HQC1/{BaseCerts,Model2Cert}.lean` | `hqc1_prime`, `hqc1_pw_lb`, `hqc1_gauss_lb_eta275`, `hqc1_model2_eta40` ($\le 2^{-52.19}$), `hqc1_model2_eta100` ($\le 2^{-138.19}$), `hqc1_model2_eta200` ($\le 2^{-282.80}$), `hqc1_model2_eta275` ($\le 2^{-391.92}$) |

### 2. Full HQC-1 Cyclic & Gap Verification (`FourierBounds.HQC1.Main`, 72 additional modules)

Kept outside the default target so `lake build` stays fast and low-memory. Built with `./build_full_hqc1.sh`:

- **Two-sided cyclic enclosures** (`FourierBounds/HQC1/CyclicCert.lean`): `hqc1_cyclic_eta40`, `hqc1_cyclic_eta100`, `hqc1_cyclic_eta200`, `hqc1_cyclic_eta275`.
- **Cyclic-vs-Model-2 separation gaps** (`FourierBounds/HQC1/Main.lean`), universally over all nonzero $f \in \mathbb{Z}_{17\,669}$:
  - `hqc1_gap_eta40`: $2^{29} \cdot \Pr[|\widehat{N}_{\mathrm{M2}}(f)| \ge A] \le \Pr[|\widehat{N}(f)| \ge A]$
  - `hqc1_gap_eta100`: $2^{100} \cdot \Pr[|\widehat{N}_{\mathrm{M2}}(f)| \ge A] \le \Pr[|\widehat{N}(f)| \ge A]$
  - `hqc1_gap_eta200`: $2^{226} \cdot \Pr[|\widehat{N}_{\mathrm{M2}}(f)| \ge A] \le \Pr[|\widehat{N}(f)| \ge A]$
  - `hqc1_gap_eta275`: $2^{325} \cdot \Pr[|\widehat{N}_{\mathrm{M2}}(f)| \ge A] \le \Pr[|\widehat{N}(f)| \ge A]$
- **Strict Gaussian overestimation at the peak threshold** (`FourierBounds/HQC1/Main.lean`):
  - `hqc1_cyclic_lt_gauss_eta275`: $\Pr[|\widehat{N}(f)| \ge A] < P_{\mathrm{G}}(275)$ for every nonzero $f \in \mathbb{Z}_{17\,669}$.

**Precision note vs. Table 7 of the paper:** Table 7 evaluates the cyclic bounds in IEEE-754 interval arithmetic at cosine resolution $L = 2\,000$ (gaps $\ge 31.0, 102.1, 229.1, 327.6$ bits). To fit inside Lean's kernel memory budget, the Lean cyclic certificates use coarser cosine grids ($L \in \{200, 480\}$), yielding valid, slightly wider cyclic intervals and certified gaps of at least $29, 100, 226, 325$ bits. The Lean Model 2 upper bounds match Table 7 exactly.

---

## Verification Instructions

### Prerequisites

1. Install [elan](https://github.com/leanprover/elan) (the Lean toolchain manager). Reading `lean-toolchain` automatically selects `leanprover/lean4:v4.36.0`.
2. Hardware requirements:
   - **Step 2 (default library + Model 2 HQC-1 bounds):** ~4 min, standard laptop RAM ($\le 8$ GiB).
   - **Step 3 (full HQC-1 cyclic & gap certificates):** ~1 hour, **$\ge 32$ GiB RAM recommended** (the four heaviest tilt modules use up to ~22 GiB RAM each; `build_full_hqc1.sh` batches stages so peak total RSS stays $\le 32$ GiB).

### Step 1: Download Prebuilt Mathlib Cache

From the `lean/` directory, fetch Mathlib's precompiled `.olean` files so you do not compile Mathlib from source:

```bash
lake exe cache get
```

### Step 2: Verify the Default Library and Model 2 Certificates (~4 min)

Build all theory modules, verifier soundness proofs, and HQC-1 base/Model 2 certificates, then audit axioms on all 37 default theorems:

```bash
LEAN_NUM_THREADS=1 lake build
lake env lean -DwarningAsError=true Audit.lean
```

Confirm that every `#print axioms` line prints only a subset of `[propext, Classical.choice, Quot.sound]`.

### Step 3: Verify All 72 Optional HQC-1 Cyclic and Gap Modules (~1 hr, $\ge 32$ GiB RAM)

Run the RAM-budgeted staged build script and then run the full 88-module environment audit (`AuditFull.lean` inspects every constant in every `FourierBounds.*` module, confirms the exact module count `88`, rejects any unexpected axiom or `unsafe` declaration, and prints axioms for all headline cyclic/gap theorems):

```bash
./build_full_hqc1.sh
lake env lean -DwarningAsError=true AuditFull.lean
```

### Step 4: Independent Kernel Replay with `leanchecker`

Replay the compiled `.olean` files with Lean's standalone kernel checker:

```bash
# Default library modules (can be run immediately after Step 2)
for m in \
  FourierBounds.Basic FourierBounds.PhaseShift FourierBounds.QuantizedTilt \
  FourierBounds.MonotoneKernel FourierBounds.MeasureDom FourierBounds.AbelInversion \
  FourierBounds.Model2 FourierBounds.Cert.ElemBounds FourierBounds.Cert.Kronecker \
  FourierBounds.Cert.Model2Engine FourierBounds.Cert.CyclicEngine \
  FourierBounds.HQC1.BaseCerts FourierBounds.HQC1.Model2Cert; do
  lake env leanchecker "$m" || exit 1
done

# Full HQC-1 cyclic and headline assembly modules (run after Step 3)
for m in \
  FourierBounds.HQC1.Replay FourierBounds.HQC1.Replay40 FourierBounds.HQC1.Replay100 \
  FourierBounds.HQC1.Replay200 FourierBounds.HQC1.Replay275 \
  FourierBounds.HQC1.CyclicCert FourierBounds.HQC1.Main; do
  lake env leanchecker "$m" || exit 1
done
```

### Step 5: Check for Forbidden Escape Hatches

Verify directly that no proof uses escape hatches:

```bash
grep -rnE '\bsorry\b|\badmit\b|\baxiom |\bnative_decide\b|\bunsafe\b|implemented_by' \
  FourierBounds.lean FourierBounds/ Audit.lean AuditFull.lean
```

(The only expected match is the string literal `"Unexpected unsafe declaration"` and `ci.isUnsafe` / `ci.isAxiom` checks inside `AuditFull.lean`; zero matches should appear in `FourierBounds.lean`, `FourierBounds/`, or `Audit.lean`.)

---

## Optional: Regenerating Certificate Data

The pre-generated certificate data files live under `FourierBounds/HQC1/Data/` and are already verified in Steps 2–3. The untrusted Python script `scripts/gen_hqc1.py` (requires Python 3, `numpy`, `scipy`, and optionally `python-flint` for faster big-integer convolution) reproduces them from scratch:

```bash
python3 scripts/gen_hqc1.py --dry-run   # compute and self-check certificates in Python
python3 scripts/gen_hqc1.py --emit      # regenerate FourierBounds/HQC1/Data/*.lean
```
