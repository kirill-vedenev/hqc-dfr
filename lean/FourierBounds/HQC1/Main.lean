module

public import FourierBounds.HQC1.Model2Cert
public import FourierBounds.HQC1.CyclicCert

/-!
# HQC-1 Headline Certified Fourier-Tail Theorems

For HQC-1 (`n = 17669, ω = 67, ω_r = 76`), these bounds hold at every nonzero
frequency `f : ZMod 17669`. The cyclic grids are coarser than those of Table 7.
The certified gaps below are therefore weaker than the printed ones.
1. Model 2 upper bounds matching Table 7 to 2 decimals (`η ∈ {40, 100, 200, 275}`).
2. Cyclic-vs-Model-2 separation gaps (`≥ 29, 100, 226, 325` bits).
3. Strict Gaussian overestimation (`probCyclic < gaussTailPG`) at the peak threshold `η = 275`.
-/

@[expose] public section

namespace FourierBounds.HQC1

open FourierBounds.Cert

private lemma gap_from_bounds {pM2 pCyc : ℝ} {d : Dyad} {gap targetQ qDiff : ℕ}
    (hq : qDiff + 100 * gap = targetQ)
    (hM2 : pM2 ≤ (2 : ℝ) ^ (-(targetQ : ℝ) / 100))
    (hCyc : d.val ≤ pCyc)
    (hdyad : d.gePow2Neg100 qDiff = true) :
    (2 : ℝ) ^ gap * pM2 ≤ pCyc := by
  have h1 : (2 : ℝ) ^ gap * (2 : ℝ) ^ (-(targetQ : ℝ) / 100) = (2 : ℝ) ^ (-(qDiff : ℝ) / 100) := by
    rw [← Real.rpow_natCast (2 : ℝ) gap, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hqR : (qDiff : ℝ) + 100 * (gap : ℝ) = (targetQ : ℝ) := by exact_mod_cast hq
    linarith
  calc (2 : ℝ) ^ gap * pM2
      ≤ (2 : ℝ) ^ gap * (2 : ℝ) ^ (-(targetQ : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hM2 (by positivity)
    _ = (2 : ℝ) ^ (-(qDiff : ℝ) / 100) := h1
    _ ≤ d.val := Dyad.pow2_neg100_le_val hdyad
    _ ≤ pCyc := hCyc

/-! ### Cyclic-vs-Model-2 Bit Gaps (`≥ 29, 100, 226, 325` bits) -/

theorem hqc1_gap_eta40 (f : ZMod 17669) (hf : f ≠ 0) :
    (2 : ℝ) ^ 29 * probModel2 17669 67 76 f (threshA 17669 67 76 40) ≤
      probCyclic 17669 67 76 f (threshA 17669 67 76 40) :=
  gap_from_bounds (qDiff := 2319) rfl
    (hqc1_model2_eta40 f hf) (hqc1_cyclic_eta40 f hf).1 (by decide +kernel)

theorem hqc1_gap_eta100 (f : ZMod 17669) (hf : f ≠ 0) :
    (2 : ℝ) ^ 100 * probModel2 17669 67 76 f (threshA 17669 67 76 100) ≤
      probCyclic 17669 67 76 f (threshA 17669 67 76 100) :=
  gap_from_bounds (qDiff := 3819) rfl
    (hqc1_model2_eta100 f hf) (hqc1_cyclic_eta100 f hf).1 (by decide +kernel)

theorem hqc1_gap_eta200 (f : ZMod 17669) (hf : f ≠ 0) :
    (2 : ℝ) ^ 226 * probModel2 17669 67 76 f (threshA 17669 67 76 200) ≤
      probCyclic 17669 67 76 f (threshA 17669 67 76 200) :=
  gap_from_bounds (qDiff := 5680) rfl
    (hqc1_model2_eta200 f hf) (hqc1_cyclic_eta200 f hf).1 (by decide +kernel)

theorem hqc1_gap_eta275 (f : ZMod 17669) (hf : f ≠ 0) :
    (2 : ℝ) ^ 325 * probModel2 17669 67 76 f (threshA 17669 67 76 275) ≤
      probCyclic 17669 67 76 f (threshA 17669 67 76 275) :=
  gap_from_bounds (qDiff := 6692) rfl
    (hqc1_model2_eta275 f hf) (hqc1_cyclic_eta275 f hf).1 (by decide +kernel)

/-! ### Strict Gaussian Overestimation at Peak Threshold (`probCyclic < gaussTailPG` at `η = 275`) -/

theorem hqc1_cyclic_lt_gauss_eta275 (f : ZMod 17669) (hf : f ≠ 0) :
    probCyclic 17669 67 76 f (threshA 17669 67 76 275) < gaussTailPG 275 := by
  have hlt : Data.cyclic2DCert_275.uCycHi.val < Data.gaussCert_275.targetLo.val :=
    Dyad.val_lt_of_lt (by decide +kernel)
  exact lt_of_le_of_lt (hqc1_cyclic_eta275 f hf).2 (lt_of_lt_of_le hlt hqc1_gauss_lb_eta275)

end FourierBounds.HQC1
