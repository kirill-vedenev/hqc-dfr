module

public import FourierBounds.PhaseShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lemma 4: Arc-Count Error and Monotone Comparison Kernels (`lem:monotone-kernels`)

Defines the continuous arc fraction `arcKernel` (`eq:arc-kernel`), the coordinatewise
monotone comparison kernels `psiLo` (`eq:psi-lo`) and `psiUp` (`eq:psi-up`), and the
discrete lattice kernels `psiNMinus`, `psiNPlus`, proving `arc_discrete_bounds` (`eq:arc-discrete`).
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset

/-- Continuous circular arc fraction `Ψ(p₁, p₂; A)` (`eq:arc-kernel`). -/
def arcKernel (A p₁ p₂ : ℝ) : ℝ :=
  if p₁ + p₂ < A then 0
  else if A ≤ |p₁ - p₂| then 1
  else Real.arccos ((A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂)) / Real.pi

/-- Monotone lower comparison kernel `Ψ_lo(p₁, p₂; A)` (`eq:psi-lo`). -/
def psiLo (A p₁ p₂ : ℝ) : ℝ :=
  if p₁ + p₂ < A then 0
  else if p₁ ^ 2 + p₂ ^ 2 < A ^ 2 then arcKernel A p₁ p₂
  else 1 / 2

/-- Monotone upper comparison kernel `Ψ_up(p₁, p₂; A)` (`eq:psi-up`). -/
def psiUp (A p₁ p₂ : ℝ) : ℝ :=
  if p₁ < A ∧ p₂ < A then arcKernel A p₁ p₂
  else 1

/-- Discrete lower comparison kernel `Ψ_n⁻(p₁, p₂; A)`. -/
def psiNMinus (n : ℕ) (A p₁ p₂ : ℝ) : ℝ :=
  if A ≤ p₁ + p₂ then max 0 (psiLo A p₁ p₂ - 1 / (n : ℝ)) else 0

/-- Discrete upper comparison kernel `Ψ_n⁺(p₁, p₂; A)`. -/
def psiNPlus (n : ℕ) (A p₁ p₂ : ℝ) : ℝ :=
  if A ≤ p₁ + p₂ then min 1 (psiUp A p₁ p₂ + 1 / (n : ℝ)) else 0

/-! ### Helper inequalities for `arcKernel` -/

lemma arcKernel_nonneg (A p₁ p₂ : ℝ) : 0 ≤ arcKernel A p₁ p₂ := by
  unfold arcKernel
  split_ifs
  · exact le_rfl
  · norm_num
  · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le

lemma arcKernel_le_one (A p₁ p₂ : ℝ) : arcKernel A p₁ p₂ ≤ 1 := by
  unfold arcKernel
  split_ifs
  · norm_num
  · exact le_rfl
  · rw [div_le_one Real.pi_pos]
    exact Real.arccos_le_pi _

lemma arcKernel_symm (A p₁ p₂ : ℝ) : arcKernel A p₁ p₂ = arcKernel A p₂ p₁ := by
  unfold arcKernel
  have h1 : p₁ + p₂ < A ↔ p₂ + p₁ < A := by rw [add_comm]
  have h2 : A ≤ |p₁ - p₂| ↔ A ≤ |p₂ - p₁| := by rw [abs_sub_comm]
  have h3 : (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂) = (A ^ 2 - p₂ ^ 2 - p₁ ^ 2) / (2 * p₂ * p₁) := by ring
  simp only [h1, h2, h3]

lemma psiLo_symm (A p₁ p₂ : ℝ) : psiLo A p₁ p₂ = psiLo A p₂ p₁ := by
  unfold psiLo
  have h1 : p₁ + p₂ < A ↔ p₂ + p₁ < A := by rw [add_comm]
  have h2 : p₁ ^ 2 + p₂ ^ 2 < A ^ 2 ↔ p₂ ^ 2 + p₁ ^ 2 < A ^ 2 := by rw [add_comm]
  rw [if_congr h1 rfl (if_congr h2 (arcKernel_symm A p₁ p₂) rfl)]

lemma psiUp_symm (A p₁ p₂ : ℝ) : psiUp A p₁ p₂ = psiUp A p₂ p₁ := by
  unfold psiUp
  have h1 : (p₁ < A ∧ p₂ < A) ↔ (p₂ < A ∧ p₁ < A) := and_comm
  rw [if_congr h1 (arcKernel_symm A p₁ p₂) rfl]

lemma psiNMinus_symm (n : ℕ) (A p₁ p₂ : ℝ) : psiNMinus n A p₁ p₂ = psiNMinus n A p₂ p₁ := by
  unfold psiNMinus
  have h1 : A ≤ p₁ + p₂ ↔ A ≤ p₂ + p₁ := by rw [add_comm]
  rw [if_congr h1 (by rw [psiLo_symm]) rfl]

lemma psiNPlus_symm (n : ℕ) (A p₁ p₂ : ℝ) : psiNPlus n A p₁ p₂ = psiNPlus n A p₂ p₁ := by
  unfold psiNPlus
  have h1 : A ≤ p₁ + p₂ ↔ A ≤ p₂ + p₁ := by rw [add_comm]
  rw [if_congr h1 (by rw [psiUp_symm]) rfl]

/-- On the square `0 ≤ p₁ < A, 0 ≤ p₂ < A`, `arcKernel` is nondecreasing in `p₁`. -/
lemma arcKernel_mono_left_square {A p₁ p₁' p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h11 : p₁ ≤ p₁') (hp₁' : p₁' < A) (hp₂ : 0 ≤ p₂) (hp₂A : p₂ < A) :
    arcKernel A p₁ p₂ ≤ arcKernel A p₁' p₂ := by
  by_cases hlt : p₁ + p₂ < A
  · unfold arcKernel
    simp only [hlt, ↓reduceIte]
    exact arcKernel_nonneg A p₁' p₂
  · push Not at hlt
    have hlt' : ¬ p₁' + p₂ < A := by linarith
    have habs : ¬ A ≤ |p₁ - p₂| := by
      rw [not_le, abs_lt]
      constructor <;> linarith
    have habs' : ¬ A ≤ |p₁' - p₂| := by
      rw [not_le, abs_lt]
      constructor <;> linarith
    unfold arcKernel
    simp only [not_lt.mpr hlt, habs, hlt', habs', ↓reduceIte]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply Real.arccos_le_arccos
    have hp₁_pos : 0 < p₁ := by linarith
    have hp₁'_pos : 0 < p₁' := by linarith
    have hp₂_pos : 0 < p₂ := by linarith
    have hden1 : 0 < 2 * p₁ * p₂ := by positivity
    have hden2 : 0 < 2 * p₁' * p₂ := by positivity
    rw [div_le_div_iff₀ hden2 hden1]
    have hdiff : (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) * (2 * p₁' * p₂) -
        (A ^ 2 - p₁' ^ 2 - p₂ ^ 2) * (2 * p₁ * p₂) =
        2 * p₂ * (p₁' - p₁) * ((A ^ 2 - p₂ ^ 2) + p₁ * p₁') := by ring
    have hpos : 0 ≤ 2 * p₂ * (p₁' - p₁) * ((A ^ 2 - p₂ ^ 2) + p₁ * p₁') := by
      have hA2 : 0 < A ^ 2 - p₂ ^ 2 := by nlinarith
      have h12 : 0 ≤ p₁ * p₁' := by positivity
      have hsub : 0 ≤ p₁' - p₁ := sub_nonneg.mpr h11
      positivity
    linarith

/-- On `p₁² + p₂² < A²` (for `A > 0`), `arcKernel A p₁ p₂ ≤ 1/2`. -/
lemma arcKernel_le_half {A p₁ p₂ : ℝ} (hA : 0 < A) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsq : p₁ ^ 2 + p₂ ^ 2 < A ^ 2) : arcKernel A p₁ p₂ ≤ 1 / 2 := by
  unfold arcKernel
  split_ifs with h1 h2
  · norm_num
  · exfalso
    have hsq_abs : A ^ 2 ≤ (p₁ - p₂) ^ 2 := by
      rcases le_or_gt 0 (p₁ - p₂) with h | h
      · rw [abs_of_nonneg h] at h2; nlinarith
      · rw [abs_of_neg h] at h2; nlinarith
    nlinarith [mul_nonneg hp₁ hp₂]
  · rw [div_le_iff₀ Real.pi_pos]
    have hpos_num : 0 ≤ (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂) := by
      apply div_nonneg (by linarith) (by positivity)
    have harc := Real.arccos_le_arccos hpos_num
    rw [Real.arccos_zero] at harc
    linarith

/-- On `p₁² + p₂² ≥ A²`, `1/2 ≤ arcKernel A p₁ p₂`. -/
lemma half_le_arcKernel {A p₁ p₂ : ℝ} (hA : 0 < A) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsq : A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2) : 1 / 2 ≤ arcKernel A p₁ p₂ := by
  unfold arcKernel
  have hsum : ¬ p₁ + p₂ < A := by
    intro hlt
    have : (p₁ + p₂) ^ 2 < A ^ 2 := by nlinarith
    nlinarith [mul_nonneg hp₁ hp₂]
  simp only [hsum, ↓reduceIte]
  split_ifs with h2
  · norm_num
  · rw [le_div_iff₀ Real.pi_pos]
    have hneg_num : (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have harc := Real.arccos_le_arccos hneg_num
    rw [Real.arccos_zero] at harc
    linarith

/-! ### Sandwiching and coordinatewise monotonicity of `psiLo` and `psiUp` -/

theorem psiLo_le_arcKernel {A p₁ p₂ : ℝ} (hA : 0 < A) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    psiLo A p₁ p₂ ≤ arcKernel A p₁ p₂ := by
  unfold psiLo
  split_ifs with h1 h2
  · exact arcKernel_nonneg A p₁ p₂
  · exact le_rfl
  · push Not at h2
    exact half_le_arcKernel hA hp₁ hp₂ h2

theorem arcKernel_le_psiUp (A p₁ p₂ : ℝ) : arcKernel A p₁ p₂ ≤ psiUp A p₁ p₂ := by
  unfold psiUp
  split_ifs
  · exact le_rfl
  · exact arcKernel_le_one A p₁ p₂

theorem psiLo_nonneg (A p₁ p₂ : ℝ) : 0 ≤ psiLo A p₁ p₂ := by
  unfold psiLo
  split_ifs
  · exact le_rfl
  · exact arcKernel_nonneg A p₁ p₂
  · norm_num

theorem psiLo_le_one (A p₁ p₂ : ℝ) : psiLo A p₁ p₂ ≤ 1 := by
  unfold psiLo
  split_ifs
  · norm_num
  · exact arcKernel_le_one A p₁ p₂
  · norm_num

theorem psiUp_nonneg (A p₁ p₂ : ℝ) : 0 ≤ psiUp A p₁ p₂ := by
  unfold psiUp
  split_ifs
  · exact arcKernel_nonneg A p₁ p₂
  · norm_num

theorem psiUp_le_one (A p₁ p₂ : ℝ) : psiUp A p₁ p₂ ≤ 1 := by
  unfold psiUp
  split_ifs
  · exact arcKernel_le_one A p₁ p₂
  · exact le_rfl

theorem psiLo_mono_left {A p₁ p₁' p₂ : ℝ} (hA : 0 < A)
    (hp₁ : 0 ≤ p₁) (h11 : p₁ ≤ p₁') (hp₂ : 0 ≤ p₂) :
    psiLo A p₁ p₂ ≤ psiLo A p₁' p₂ := by
  by_cases h1 : p₁ + p₂ < A
  · unfold psiLo; simp only [h1, ↓reduceIte]; exact psiLo_nonneg A p₁' p₂
  · have h1' : ¬ p₁' + p₂ < A := by linarith
    by_cases h2 : p₁ ^ 2 + p₂ ^ 2 < A ^ 2
    · unfold psiLo; simp only [h1, h1', h2, ↓reduceIte]
      by_cases h2' : p₁' ^ 2 + p₂ ^ 2 < A ^ 2
      · simp only [h2', ↓reduceIte]
        have hp₁'A : p₁' < A := by nlinarith
        have hp₂A : p₂ < A := by nlinarith
        exact arcKernel_mono_left_square hp₁ h11 hp₁'A hp₂ hp₂A
      · simp only [h2', ↓reduceIte]
        exact arcKernel_le_half hA hp₁ hp₂ h2
    · have h2' : ¬ p₁' ^ 2 + p₂ ^ 2 < A ^ 2 := by nlinarith
      unfold psiLo; simp only [h1, h1', h2, h2', ↓reduceIte]; exact le_rfl

theorem psiLo_mono_right {A p₁ p₂ p₂' : ℝ} (hA : 0 < A)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (h22 : p₂ ≤ p₂') :
    psiLo A p₁ p₂ ≤ psiLo A p₁ p₂' := by
  rw [psiLo_symm A p₁ p₂, psiLo_symm A p₁ p₂']
  exact psiLo_mono_left hA hp₂ h22 hp₁

theorem psiUp_mono_left {A p₁ p₁' p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h11 : p₁ ≤ p₁') (hp₂ : 0 ≤ p₂) :
    psiUp A p₁ p₂ ≤ psiUp A p₁' p₂ := by
  by_cases h2 : p₁' < A ∧ p₂ < A
  · have h1 : p₁ < A ∧ p₂ < A := ⟨lt_of_le_of_lt h11 h2.1, h2.2⟩
    unfold psiUp; simp only [h1, h2]
    exact arcKernel_mono_left_square hp₁ h11 h2.1 hp₂ h2.2
  · unfold psiUp; simp only [h2, ite_false]
    split_ifs
    · exact arcKernel_le_one A p₁ p₂
    · exact le_rfl

theorem psiUp_mono_right {A p₁ p₂ p₂' : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (h22 : p₂ ≤ p₂') :
    psiUp A p₁ p₂ ≤ psiUp A p₁ p₂' := by
  rw [psiUp_symm A p₁ p₂, psiUp_symm A p₁ p₂']
  exact psiUp_mono_left hp₂ h22 hp₁

theorem psiNMinus_nonneg (n : ℕ) (A p₁ p₂ : ℝ) : 0 ≤ psiNMinus n A p₁ p₂ := by
  unfold psiNMinus
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem psiNPlus_nonneg (n : ℕ) (A p₁ p₂ : ℝ) : 0 ≤ psiNPlus n A p₁ p₂ := by
  unfold psiNPlus
  split_ifs
  · exact le_min (by norm_num) (add_nonneg (psiUp_nonneg A p₁ p₂) (by positivity))
  · exact le_rfl

theorem psiNMinus_mono_left {n : ℕ} {A p₁ p₁' p₂ : ℝ} (hA : 0 < A)
    (hp₁ : 0 ≤ p₁) (h11 : p₁ ≤ p₁') (hp₂ : 0 ≤ p₂) :
    psiNMinus n A p₁ p₂ ≤ psiNMinus n A p₁' p₂ := by
  unfold psiNMinus
  split_ifs with h1 h2
  · exact max_le_max_left 0 (sub_le_sub_right (psiLo_mono_left hA hp₁ h11 hp₂) _)
  · exfalso; linarith
  · exact le_max_left _ _
  · exact le_rfl

theorem psiNMinus_mono_right {n : ℕ} {A p₁ p₂ p₂' : ℝ} (hA : 0 < A)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (h22 : p₂ ≤ p₂') :
    psiNMinus n A p₁ p₂ ≤ psiNMinus n A p₁ p₂' := by
  rw [psiNMinus_symm n A p₁ p₂, psiNMinus_symm n A p₁ p₂']
  exact psiNMinus_mono_left hA hp₂ h22 hp₁

theorem psiNPlus_mono_left {n : ℕ} {A p₁ p₁' p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h11 : p₁ ≤ p₁') (hp₂ : 0 ≤ p₂) :
    psiNPlus n A p₁ p₂ ≤ psiNPlus n A p₁' p₂ := by
  unfold psiNPlus
  split_ifs with h1 h2
  · exact min_le_min_left 1 (add_le_add (psiUp_mono_left hp₁ h11 hp₂) le_rfl)
  · exfalso; linarith
  · exact le_min (by norm_num) (add_nonneg (psiUp_nonneg A p₁' p₂) (by positivity))
  · exact le_rfl

theorem psiNPlus_mono_right {n : ℕ} {A p₁ p₂ p₂' : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (h22 : p₂ ≤ p₂') :
    psiNPlus n A p₁ p₂ ≤ psiNPlus n A p₁ p₂' := by
  rw [psiNPlus_symm n A p₁ p₂, psiNPlus_symm n A p₁ p₂']
  exact psiNPlus_mono_left hp₂ h22 hp₁

/-! ### Shifted integer-lattice point count and Eq. (`eq:arc-discrete`) -/

/-- Number of integers `m ∈ [a, b]` lies in `(b - a - 1, b - a + 1]`. -/
lemma card_int_Icc_bounds {a b : ℝ} (hab : a ≤ b) :
    (b - a) - 1 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ∧
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ (b - a) + 1 := by
  have hceil : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hceil_lt : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hfloor : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hfloor_gt : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  by_cases hle : ⌈a⌉ ≤ ⌊b⌋
  · have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
      have hc : (Finset.Icc ⌈a⌉ ⌊b⌋).card = (⌊b⌋ + 1 - ⌈a⌉).toNat := Int.card_Icc ⌈a⌉ ⌊b⌋
      rw [hc]
      have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      have : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [this]
      push_cast
      ring
    rw [hcard]
    constructor <;> linarith
  · push Not at hle
    have hcard : (Finset.Icc ⌈a⌉ ⌊b⌋).card = 0 := by
      rw [Finset.card_eq_zero, Finset.Icc_eq_empty_iff]
      omega
    rw [hcard, Nat.cast_zero]
    have hleR : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast hle
    constructor <;> linarith

/-- Helper: `cos θ ≥ cos α` iff `∃ k : ℤ, θ ∈ [2πk - α, 2πk + α]` for `α ∈ [0, π]`. -/
lemma cos_ge_cos_iff_exists_int {θ α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi) :
    Real.cos α ≤ Real.cos θ ↔ ∃ k : ℤ, 2 * Real.pi * (k : ℝ) - α ≤ θ ∧ θ ≤ 2 * Real.pi * (k : ℝ) + α := by
  constructor
  · intro h
    -- Shift θ into `(-π, π]` via `k = ⌊(θ + π) / (2π)⌋`
    let k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hk1 : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hk2 : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    set φ := θ - 2 * Real.pi * (k : ℝ)
    have hφ1 : -Real.pi ≤ φ := by
      have := (le_div_iff₀ h2pi).mp hk1
      linarith
    have hφ2 : φ < Real.pi := by
      have := (div_lt_iff₀ h2pi).mp hk2
      linarith
    have hcos : Real.cos φ = Real.cos θ := by
      have : θ = φ + (k : ℤ) * (2 * Real.pi) := by ring
      conv_rhs => rw [this, Real.cos_add_int_mul_two_pi]
    have habs_le : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ1, hφ2.le⟩
    have hcos_abs : Real.cos α ≤ Real.cos |φ| := by rw [Real.cos_abs, hcos]; exact h
    have hle : |φ| ≤ α := by
      by_contra hgt
      push Not at hgt
      have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hα0, hαπ⟩)
        (Set.mem_Icc.mpr ⟨abs_nonneg φ, habs_le⟩) hgt
      linarith
    refine ⟨k, ?_, ?_⟩
    · have := (abs_le.mp hle).1; linarith
    · have := (abs_le.mp hle).2; linarith
  · rintro ⟨k, h1, h2⟩
    set φ := θ - 2 * Real.pi * (k : ℝ)
    have hcos : Real.cos θ = Real.cos φ := by
      have : θ = φ + (k : ℤ) * (2 * Real.pi) := by ring
      conv_lhs => rw [this, Real.cos_add_int_mul_two_pi]
    rw [hcos, ← Real.cos_abs φ]
    have habs : |φ| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
    exact Real.strictAntiOn_cos.antitoneOn
      (Set.mem_Icc.mpr ⟨abs_nonneg φ, habs.trans hαπ⟩)
      (Set.mem_Icc.mpr ⟨hα0, hαπ⟩) habs

/-- **Lemma 4, Eq. (`eq:arc-discrete`)**: Discrete `n`-point angular average is sandwiched
between `psiNMinus` and `psiNPlus`. -/
theorem arc_discrete_bounds {n : ℕ} (hn : 0 < n) {A p₁ p₂ : ℝ} (hA : 0 < A)
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (Δ₀ : ℝ) :
    psiNMinus n A p₁ p₂ ≤
      (1 / (n : ℝ)) * ∑ c : Fin n,
        (if A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))
         then (1 : ℝ) else 0) ∧
    (1 / (n : ℝ)) * ∑ c : Fin n,
      (if A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))
       then (1 : ℝ) else 0) ≤
      psiNPlus n A p₁ p₂ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Case 1: p₁ + p₂ < A
  by_cases hsum : p₁ + p₂ < A
  · have hzero : ∀ c : Fin n,
        ¬ (A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))) := by
      intro c
      have hcos : Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) ≤ 1 := Real.cos_le_one _
      have h1 : p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) ≤ (p₁ + p₂) ^ 2 := by
        nlinarith [mul_nonneg hp₁ hp₂]
      have h2 : (p₁ + p₂) ^ 2 < A ^ 2 := by nlinarith
      linarith
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    unfold psiNMinus psiNPlus
    simp only [not_le.mpr hsum, ↓reduceIte]
    exact ⟨le_rfl, le_rfl⟩
  push Not at hsum
  -- Case 2: |p₁ - p₂| ≥ A
  by_cases hdiff : A ≤ |p₁ - p₂|
  · have hone : ∀ c : Fin n,
        A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) := by
      intro c
      have hcos : -1 ≤ Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) := Real.neg_one_le_cos _
      have h1 : (p₁ - p₂) ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) := by
        nlinarith [mul_nonneg hp₁ hp₂]
      have h2 : A ^ 2 ≤ (p₁ - p₂) ^ 2 := by
        rcases le_or_gt 0 (p₁ - p₂) with h | h
        · rw [abs_of_nonneg h] at hdiff; nlinarith
        · rw [abs_of_neg h] at hdiff; nlinarith
      linarith
    simp only [hone, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have havg1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hnR.ne']
    rw [havg1]
    have hmax : ¬ (p₁ < A ∧ p₂ < A) := by
      rintro ⟨h1, h2⟩
      have : |p₁ - p₂| < A := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    unfold psiNMinus psiNPlus psiUp
    simp only [hsum, hmax, ↓reduceIte]
    constructor
    · exact max_le (by norm_num) (by linarith [psiLo_le_one A p₁ p₂, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
    · exact le_min le_rfl (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
  -- Case 3: |p₁ - p₂| < A ≤ p₁ + p₂
  push Not at hdiff
  have hp₁_pos : 0 < p₁ := by
    by_contra h0; push Not at h0
    have : p₁ = 0 := le_antisymm h0 hp₁
    subst this; rw [zero_add] at hsum; rw [zero_sub, abs_neg, abs_of_nonneg hp₂] at hdiff; linarith
  have hp₂_pos : 0 < p₂ := by
    by_contra h0; push Not at h0
    have : p₂ = 0 := le_antisymm h0 hp₂
    subst this; rw [add_zero] at hsum; rw [sub_zero, abs_of_nonneg hp₁] at hdiff; linarith
  set t := (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂)
  have hsq_diff : (p₁ - p₂) ^ 2 < A ^ 2 := by
    have h1 := (abs_lt.mp hdiff).1
    have h2 := (abs_lt.mp hdiff).2
    nlinarith
  have ht_ge : -1 ≤ t := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p₁ * p₂)]
    linarith
  have ht_le : t ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p₁ * p₂)]
    have hsq : A ^ 2 ≤ (p₁ + p₂) ^ 2 := by nlinarith
    linarith
  set α := Real.arccos t
  have hα0 : 0 ≤ α := Real.arccos_nonneg t
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi t
  have hcos_α : Real.cos α = t := Real.cos_arccos ht_ge ht_le
  have harc_eq : arcKernel A p₁ p₂ = α / Real.pi := by
    unfold arcKernel
    simp only [not_lt.mpr hsum, not_le.mpr hdiff, ↓reduceIte]
    rfl
  -- Express the indicator condition as `cos α ≤ cos (Δ₀ + 2π c / n)`
  have hcond : ∀ c : Fin n,
      (A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))) ↔
      Real.cos α ≤ Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) := by
    intro c
    rw [hcos_α, show t = (A ^ 2 - p₁ ^ 2 - p₂ ^ 2) / (2 * p₁ * p₂) from rfl,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p₁ * p₂)]
    constructor <;> intro h <;> linarith
  -- Count `c : Fin n` satisfying the condition by rescaling to a shifted integer lattice
  let shift := (n : ℝ) * Δ₀ / (2 * Real.pi)
  let L_arc := (n : ℝ) * (α / Real.pi)
  -- Map `c : Fin n` to the unique integer `m ∈ [⌈-shift - L_arc/2⌉, ⌊-shift + L_arc/2⌋]` (mod n)
  -- More directly: for `s := ⌊shift⌋`, shift `Δ₀` by `-2π s / n` so `Δ₁ := Δ₀ - 2π s / n ∈ [0, 2π/n)`
  -- Even simpler: pick `k₀ := ⌊(Δ₀ + π) / (2π)⌋` so `c ↦ c + n * k` hits the closed interval
  -- `I := [n * (2π * 0 - α - Δ₀) / (2π), n * (2π * 0 + α - Δ₀) / (2π)]` bijectively mod `n`!
  let a_lat := -(shift + L_arc / 2)
  let b_lat := -shift + L_arc / 2
  have hab_lat : a_lat ≤ b_lat := by
    dsimp only [a_lat, b_lat, L_arc]
    have : 0 ≤ (n : ℝ) * (α / Real.pi) := by positivity
    linarith
  have hlen_lat : b_lat - a_lat = L_arc := by dsimp only [a_lat, b_lat]; ring
  have hlen_le_n : b_lat - a_lat ≤ n := by
    rw [hlen_lat]
    dsimp only [L_arc]
    have : α / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hαπ
    nlinarith
  -- Bijection between `{c : Fin n | cond c}` and `Icc ⌈a_lat⌉ ⌊b_lat⌋` (when `L_arc < n`)
  -- Or simpler: every integer `m ∈ Icc ⌈a_lat⌉ ⌊b_lat⌋` maps to `c = (m.emod n).toNat : Fin n`
  -- Wait: if `α = π` (impossible since `|p₁-p₂| < A` gives `t > -1`), handle `t > -1`!
  have ht_gt : -1 < t := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * p₁ * p₂)]
    linarith
  have hα_lt_pi : α < Real.pi := Real.arccos_lt_pi.mpr ht_gt
  have hlen_lt_n : b_lat - a_lat < n := by
    rw [hlen_lat]
    dsimp only [L_arc]
    have : α / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hα_lt_pi
    nlinarith
  -- Now prove the exact cardinality equality:
  -- `#{c : Fin n | cos α ≤ cos (Δ₀ + 2π c / n)} = (Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card`
  have hsum_eq :
      (∑ c : Fin n, if A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))
        then (1 : ℝ) else 0) =
      ((Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card : ℝ) := by
    simp_rw [hcond]
    rw [Finset.sum_boole, Nat.cast_inj]
    symm
    refine Finset.card_bij (fun (m : ℤ) _ => (⟨(m % (n : ℤ)).toNat, ?_⟩ : Fin n)) ?_ ?_ ?_
    · have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
      have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [cos_ge_cos_iff_exists_int hα0 hαπ]
      refine ⟨-(m / (n : ℤ)), ?_, ?_⟩
      · have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have hdiv : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + ((m % (n : ℤ)).toNat : ℝ) := by
          have h1 : m = (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) := (Int.mul_ediv_add_emod m n).symm
          have h2 : ((m % (n : ℤ)).toNat : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
          have h3 : m = (n : ℤ) * (m / (n : ℤ)) + ((m % (n : ℤ)).toNat : ℤ) := by linarith
          exact_mod_cast h3
        have hm1 : a_lat ≤ (m : ℝ) := (Int.le_ceil a_lat).trans (by exact_mod_cast hm.1)
        have h2pi : 0 < 2 * Real.pi := by positivity
        dsimp only [a_lat, shift, L_arc] at hm1
        have hmul := mul_le_mul_of_nonneg_right hm1 (div_nonneg h2pi.le hnR.le)
        rw [hdiv] at hmul
        push_cast
        field_simp [hnR.ne', Real.pi_pos.ne'] at hmul ⊢
        linarith
      · have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have hdiv : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + ((m % (n : ℤ)).toNat : ℝ) := by
          have h1 : m = (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) := (Int.mul_ediv_add_emod m n).symm
          have h2 : ((m % (n : ℤ)).toNat : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
          have h3 : m = (n : ℤ) * (m / (n : ℤ)) + ((m % (n : ℤ)).toNat : ℤ) := by linarith
          exact_mod_cast h3
        have hm2 : (m : ℝ) ≤ b_lat := (by exact_mod_cast hm.2 : (m : ℝ) ≤ ⌊b_lat⌋).trans (Int.floor_le b_lat)
        have h2pi : 0 < 2 * Real.pi := by positivity
        dsimp only [b_lat, shift, L_arc] at hm2
        have hmul := mul_le_mul_of_nonneg_right hm2 (div_nonneg h2pi.le hnR.le)
        rw [hdiv] at hmul
        push_cast
        field_simp [hnR.ne', Real.pi_pos.ne'] at hmul ⊢
        linarith
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      have hmod_eq : m₁ % (n : ℤ) = m₂ % (n : ℤ) := by
        have h1 : (m₁ % (n : ℤ)).toNat = (m₂ % (n : ℤ)).toNat := congrArg Fin.val heq
        have hn1 : 0 ≤ m₁ % (n : ℤ) := Int.emod_nonneg m₁ (by omega)
        have hn2 : 0 ≤ m₂ % (n : ℤ) := Int.emod_nonneg m₂ (by omega)
        omega
      have hdiff_lt : |(m₁ : ℝ) - (m₂ : ℝ)| < n := by
        have h1l : a_lat ≤ (m₁ : ℝ) := (Int.le_ceil a_lat).trans (by exact_mod_cast hm₁.1)
        have h1u : (m₁ : ℝ) ≤ b_lat := (by exact_mod_cast hm₁.2 : (m₁ : ℝ) ≤ ⌊b_lat⌋).trans (Int.floor_le b_lat)
        have h2l : a_lat ≤ (m₂ : ℝ) := (Int.le_ceil a_lat).trans (by exact_mod_cast hm₂.1)
        have h2u : (m₂ : ℝ) ≤ b_lat := (by exact_mod_cast hm₂.2 : (m₂ : ℝ) ≤ ⌊b_lat⌋).trans (Int.floor_le b_lat)
        rw [abs_lt]
        constructor <;> linarith
      have hdvd : (n : ℤ) ∣ (m₁ - m₂) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      rcases hdvd with ⟨q, hq⟩
      have hqR : |(q : ℝ)| < 1 := by
        have hq' : (m₁ : ℝ) - (m₂ : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hq', abs_mul, abs_of_pos hnR] at hdiff_lt
        nlinarith
      have hq0 : q = 0 := by
        have hq_abs : |q| < 1 := by exact_mod_cast hqR
        rw [abs_lt] at hq_abs
        omega
      subst hq0
      omega
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [cos_ge_cos_iff_exists_int hα0 hαπ] at hc
      rcases hc.2 with ⟨k, hk1, hk2⟩
      let m : ℤ := (c.val : ℤ) - (n : ℤ) * k
      refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have h2pi : 0 < 2 * Real.pi := by positivity
        constructor
        · rw [Int.ceil_le]
          dsimp only [a_lat, shift, L_arc, m]
          push_cast
          field_simp [hnR.ne', Real.pi_pos.ne'] at hk1 ⊢
          linarith
        · rw [Int.le_floor]
          dsimp only [b_lat, shift, L_arc, m]
          push_cast
          field_simp [hnR.ne', Real.pi_pos.ne'] at hk2 ⊢
          linarith
      · ext
        dsimp only [m]
        have hmod : ((c.val : ℤ) - (n : ℤ) * k) % (n : ℤ) = (c.val : ℤ) := by
          rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast c.isLt)]
        rw [hmod]
        simp
  -- Combine `hsum_eq` with `card_int_Icc_bounds` and `psiLo ≤ arcKernel ≤ psiUp`
  rw [hsum_eq]
  obtain ⟨hlb, hub⟩ := card_int_Icc_bounds hab_lat
  rw [hlen_lat] at hlb hub
  have havg_nn : 0 ≤ (1 / (n : ℝ)) * ((Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card : ℝ) := by positivity
  have havg_le1 : (1 / (n : ℝ)) * ((Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card : ℝ) ≤ 1 := by
    -- cardinality is at most `n` since it equals the cardinality of a subset of `Fin n`
    rw [← hsum_eq]
    have hle : (∑ c : Fin n, if A ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + 2 * p₁ * p₂ * Real.cos (Δ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))
        then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc
        _ ≤ ∑ _c : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    rw [one_div_mul_eq_div, div_le_one hnR]
    exact hle
  have hlo_arc : arcKernel A p₁ p₂ - 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * ((Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card : ℝ) := by
    rw [harc_eq]
    dsimp only [L_arc] at hlb
    have := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    field_simp [hnR.ne'] at this ⊢
    linarith
  have hhi_arc : (1 / (n : ℝ)) * ((Finset.Icc ⌈a_lat⌉ ⌊b_lat⌋).card : ℝ) ≤ arcKernel A p₁ p₂ + 1 / (n : ℝ) := by
    rw [harc_eq]
    dsimp only [L_arc] at hub
    have := mul_le_mul_of_nonneg_left hub (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    field_simp [hnR.ne'] at this ⊢
    linarith
  unfold psiNMinus psiNPlus
  simp only [hsum, ↓reduceIte]
  constructor
  · exact max_le havg_nn (by linarith [psiLo_le_arcKernel hA hp₁ hp₂])
  · exact le_min havg_le1 (by linarith [arcKernel_le_psiUp A p₁ p₂])

section ArcMean

open MeasureTheory Set

/-- Section B.3: the closed form `arcKernel` equals the angular average over `[-π, π]`. -/
theorem arcKernel_eq_circ_avg {A p q : ℝ} (hA : 0 < A) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    arcKernel A p q = (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi,
        if A ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * p * q * Real.cos θ then (1 : ℝ) else 0 := by
  have hπ := Real.pi_pos
  unfold arcKernel
  by_cases hs : p + q < A
  · have never : ∀ θ, ¬ A ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * p * q * Real.cos θ := by
      intro θ
      have h := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (show 0 ≤ 2 * p * q by positivity)
      nlinarith
    simp [hs, never]
  rw [ite_eq_right hs]
  by_cases hd : A ≤ |p - q|
  · have always : ∀ θ, A ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * p * q * Real.cos θ := by
      intro θ
      have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (show 0 ≤ 2 * p * q by positivity)
      have hd2 := pow_le_pow_left₀ hA.le hd 2
      rw [sq_abs] at hd2
      linarith
    simp only [always, hd, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [ite_eq_right hd]
  have hdiff := abs_lt.mp (not_le.mp hd)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let t := (A ^ 2 - p ^ 2 - q ^ 2) / (2 * p * q)
  have ht0 : -1 ≤ t := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * p * q)]
    nlinarith [hdiff.1, hdiff.2]
  have ht1 : t ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * p * q)]
    nlinarith
  let α := Real.arccos t
  have hα : α ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩
  have harc : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      A ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * p * q * Real.cos θ ↔ θ ∈ Icc (-α) α := by
    intro θ hθ
    have habs : |θ| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.mpr hθ⟩
    rw [Set.mem_Icc, ← abs_le, ← Real.strictAntiOn_cos.le_iff_ge hα habs, Real.cos_abs,
      show Real.cos α = t from Real.cos_arccos ht0 ht1, div_le_iff₀ (by positivity : 0 < 2 * p * q)]
    constructor <;> intro h <;> linarith
  have hsub : Icc (-α) α ⊆ Icc (-Real.pi) Real.pi := Icc_subset_Icc (neg_le_neg hα.2) hα.2
  rw [intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
    setIntegral_congr_set Ioc_ae_eq_Icc,
    setIntegral_congr_fun (g := (Icc (-α) α).indicator (fun _ => (1 : ℝ))) measurableSet_Icc
      (by intro θ hθ; simp only [harc θ hθ, Set.indicator, Set.mem_Icc]),
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith [hα.1] : -α ≤ α), smul_eq_mul]
  change α / Real.pi = _
  field_simp
  ring

end ArcMean

end FourierBounds
