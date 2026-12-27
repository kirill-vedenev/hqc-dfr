module

public import FourierBounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Lemma 1: Phase Randomization by Cyclic Shifts (`lem:phase-shift`)

Proves `phase_shift_single` (`eq:phase-single`) and `phase_shift_pair` (`eq:phase-pair`)
for any prime `n` and nonzero frequency `f : ZMod n`.
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset

/-- Cyclic shift of a support `S ⊆ ZMod n` by `c : ZMod n`. -/
def shiftSupport {n : ℕ} (c : ZMod n) (S : Finset (ZMod n)) : Finset (ZMod n) :=
  S.image (· + c)

lemma shiftSupport_card {n : ℕ} (c : ZMod n) (S : Finset (ZMod n)) :
    (shiftSupport c S).card = S.card :=
  Finset.card_image_of_injective S (add_left_injective c)

lemma shiftSupport_mem_R_w {n w : ℕ} [NeZero n] (c : ZMod n) {S : Finset (ZMod n)}
    (hS : S ∈ R_w n w) : shiftSupport c S ∈ R_w n w := by
  simp only [R_w, mem_powersetCard, subset_univ, true_and] at hS ⊢
  rw [shiftSupport_card, hS]

lemma shiftSupport_add {n : ℕ} (c₁ c₂ : ZMod n) (S : Finset (ZMod n)) :
    shiftSupport c₁ (shiftSupport c₂ S) = shiftSupport (c₁ + c₂) S := by
  simp only [shiftSupport, Finset.image_image]
  congr 1
  funext j
  simp only [Function.comp_apply]
  ring

lemma shiftSupport_zero {n : ℕ} (S : Finset (ZMod n)) :
    shiftSupport 0 S = S := by
  simp [shiftSupport]

lemma expectSingle_shift {n w : ℕ} [NeZero n] (c : ZMod n) (F : Finset (ZMod n) → ℝ) :
    expectSingle n w (fun S => F (shiftSupport c S)) = expectSingle n w F := by
  unfold expectSingle
  congr 1
  refine Finset.sum_bij (fun S _ => shiftSupport c S)
    (fun S hS => shiftSupport_mem_R_w c hS)
    (fun S₁ _ S₂ _ h => ?_)
    (fun T hT => ⟨shiftSupport (-c) T, shiftSupport_mem_R_w (-c) hT, ?_⟩)
    (fun _ _ => rfl)
  · have h' := congrArg (shiftSupport (-c)) h
    simpa [shiftSupport_add, shiftSupport_zero] using h'
  · simp [shiftSupport_add, shiftSupport_zero]

lemma fourierCoeff_shift {n : ℕ} [NeZero n] (f c : ZMod n) (S : Finset (ZMod n)) :
    fourierCoeff n f (shiftSupport c S) = zeta n ^ (f * c).val * fourierCoeff n f S := by
  unfold fourierCoeff shiftSupport
  rw [Finset.sum_image (fun _ _ _ _ h => add_left_injective c h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, zeta_pow_zmod_add, mul_comm (zeta n ^ (f * c).val)]

lemma re_zeta_pow_mul (n : ℕ) (k : ℕ) (z : ℂ) :
    (zeta n ^ k * z).re = ‖z‖ * Real.cos (Complex.arg z + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      exact h.symm
    have hzeta : zeta n ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [zeta_pow_eq_exp]
      congr 1
      push_cast
      ring
    calc
      (zeta n ^ k * z).re
          = ((‖z‖ : ℂ) * Complex.exp ((((Complex.arg z + 2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)).re := by
            conv_lhs => rw [hpolar, hzeta]
            congr 1
            rw [mul_left_comm, ← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = ‖z‖ * Real.cos (Complex.arg z + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
            rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma norm_sq_add_zeta_pow_mul (n : ℕ) (k : ℕ) (z₁ z₂ : ℂ) :
    ‖z₁ + zeta n ^ k * z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 +
      2 * ‖z₁‖ * ‖z₂‖ * Real.cos ((Complex.arg z₂ - Complex.arg z₁) + 2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hnorm : ‖zeta n ^ k * z₂‖ = ‖z₂‖ := by
    rw [norm_mul, norm_zeta_pow, one_mul]
  have hsq : ‖z₁ + zeta n ^ k * z₂‖ ^ 2 =
      ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + 2 * (starRingEnd ℂ z₁ * (zeta n ^ k * z₂)).re := by
    have h1 := Complex.normSq_add z₁ (zeta n ^ k * z₂)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm] at h1
    have hre : (z₁ * starRingEnd ℂ (zeta n ^ k * z₂)).re = (starRingEnd ℂ z₁ * (zeta n ^ k * z₂)).re := by
      rw [← Complex.conj_re (z₁ * starRingEnd ℂ (zeta n ^ k * z₂)), map_mul, Complex.conj_conj]
    linarith
  rw [hsq]
  by_cases h1 : z₁ = 0
  · simp [h1]
  by_cases h2 : z₂ = 0
  · simp [h2]
  have hp1 : z₁ = (‖z₁‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z₁).symm
  have hp2 : z₂ = (‖z₂‖ : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z₂).symm
  have hconj1 : starRingEnd ℂ z₁ = (‖z₁‖ : ℂ) * Complex.exp ((-(Complex.arg z₁) : ℂ) * Complex.I) := by
    conv_lhs => rw [hp1]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    ring
  have hzeta : zeta n ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [zeta_pow_eq_exp]
    congr 1
    push_cast
    ring
  have hprod : starRingEnd ℂ z₁ * (zeta n ^ k * z₂) =
      ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) *
      Complex.exp ((((Complex.arg z₂ - Complex.arg z₁ + 2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hconj1, hzeta, hp2]
    push_cast
    calc
      (‖z₁‖ : ℂ) * Complex.exp (-(Complex.arg z₁ : ℂ) * Complex.I) *
          (Complex.exp ((2 * ↑Real.pi * (k : ℂ) / (n : ℂ)) * Complex.I) *
           ((‖z₂‖ : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I)))
          = (‖z₁‖ : ℂ) * (‖z₂‖ : ℂ) *
            (Complex.exp (-(Complex.arg z₁ : ℂ) * Complex.I) *
             Complex.exp ((2 * ↑Real.pi * (k : ℂ) / (n : ℂ)) * Complex.I) *
             Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I)) := by ring
      _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- Helper: summing a function of `(f * c).val` over `c : ZMod n` equals summing over `c : Fin n`
when `n` is prime and `f ≠ 0`. -/
lemma sum_zmod_mul_eq_sum_fin {n : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    (h : ℕ → ℝ) :
    ∑ c : ZMod n, h (f * c).val = ∑ k : Fin n, h k.val := by
  have hbij : Function.Bijective (fun c : ZMod n => f * c) :=
    mulLeft_bijective₀ f hf
  have h1 : ∑ c : ZMod n, h (f * c).val = ∑ d : ZMod n, h d.val :=
    Fintype.sum_bijective (fun c => f * c) hbij _ _ (fun _ => rfl)
  rw [h1]
  have hn : 0 < n := (Fact.out : Nat.Prime n).pos
  refine Fintype.sum_bijective (fun d : ZMod n => (⟨d.val, ZMod.val_lt d⟩ : Fin n)) ?_ _ _ (fun _ => rfl)
  refine ⟨fun a b hab => ?_, fun k => ⟨(k.val : ZMod n), ?_⟩⟩
  · have hval : a.val = b.val := congrArg Fin.val hab
    exact (ZMod.val_injective n) hval
  · ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]

/-- **Lemma 1, Eq. (`eq:phase-single`)**: Phase randomization for a single uniform weight-`w` factor. -/
theorem phase_shift_single {n w : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    (g : ℝ → ℝ) :
    expectSingle n w (fun S => g (fourierCoeff n f S).re) =
      expectSingle n w (fun S =>
        (1 / (n : ℝ)) * ∑ c : Fin n,
          g (‖fourierCoeff n f S‖ * Real.cos (Complex.arg (fourierCoeff n f S) + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)))) := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime n).ne_zero
  have havg : expectSingle n w (fun S => g (fourierCoeff n f S).re) =
      (1 / (n : ℝ)) * ∑ c : ZMod n, expectSingle n w (fun S => g (fourierCoeff n f (shiftSupport c S)).re) := by
    have hconst : ∀ c : ZMod n,
        expectSingle n w (fun S => g (fourierCoeff n f (shiftSupport c S)).re) =
        expectSingle n w (fun S => g (fourierCoeff n f S).re) :=
      fun c => expectSingle_shift c (fun S => g (fourierCoeff n f S).re)
    simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hn_pos]
  rw [havg]
  unfold expectSingle
  rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  simp only [fourierCoeff_shift, re_zeta_pow_mul]
  exact sum_zmod_mul_eq_sum_fin hf (fun k => g (‖fourierCoeff n f S‖ *
    Real.cos (Complex.arg (fourierCoeff n f S) + 2 * Real.pi * (k : ℝ) / (n : ℝ))))

/-- **Lemma 1, Eq. (`eq:phase-pair`)**: Phase randomization for the cyclic-noise sum `Z₁ + Z₂`. -/
theorem phase_shift_pair {n w wr : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {A : ℝ} (hA : 0 < A) :
    probCyclic n w wr f A =
      expectCyclic n w wr (fun x y r1 r2 =>
        let z₁ := fourierCoeff n f x * fourierCoeff n f r2
        let z₂ := fourierCoeff n f y * fourierCoeff n f r1
        (1 / (n : ℝ)) * ∑ c : Fin n,
          if A ^ 2 ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 +
            2 * ‖z₁‖ * ‖z₂‖ * Real.cos ((Complex.arg z₂ - Complex.arg z₁) + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))
          then (1 : ℝ) else 0) := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime n).ne_zero
  unfold probCyclic expectCyclic
  refine congrArg (expectSingle n w) (funext fun x => ?_)
  have havg :
      (expectSingle n w fun y => expectSingle n wr fun r1 => expectSingle n wr fun r2 =>
          if A ≤ ‖cyclicNoiseCoeff n f x y r1 r2‖ then (1 : ℝ) else 0) =
      (1 / (n : ℝ)) * ∑ c : ZMod n,
        expectSingle n w fun y => expectSingle n wr fun r1 => expectSingle n wr fun r2 =>
          if A ≤ ‖cyclicNoiseCoeff n f x (shiftSupport c y) r1 r2‖ then (1 : ℝ) else 0 := by
    have hconst : ∀ c : ZMod n,
        (expectSingle n w fun y => expectSingle n wr fun r1 => expectSingle n wr fun r2 =>
          if A ≤ ‖cyclicNoiseCoeff n f x (shiftSupport c y) r1 r2‖ then (1 : ℝ) else 0) =
        (expectSingle n w fun y => expectSingle n wr fun r1 => expectSingle n wr fun r2 =>
          if A ≤ ‖cyclicNoiseCoeff n f x y r1 r2‖ then (1 : ℝ) else 0) :=
      fun c => expectSingle_shift c (fun y => expectSingle n wr fun r1 => expectSingle n wr fun r2 =>
          if A ≤ ‖cyclicNoiseCoeff n f x y r1 r2‖ then (1 : ℝ) else 0)
    simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hn_pos]
  rw [havg]
  -- Push `(1/n) * ∑ c` inside the three nested `expectSingle` sums
  have push_sum : ∀ (m : ℕ) (G : ZMod n → Finset (ZMod n) → ℝ),
      ∑ c : ZMod n, expectSingle n m (G c) = expectSingle n m (fun u => ∑ c : ZMod n, G c u) := by
    intro m G
    unfold expectSingle
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [push_sum, ← expectSingle_mul_const]
  refine congrArg (expectSingle n w) (funext fun y => ?_)
  rw [push_sum, ← expectSingle_mul_const]
  refine congrArg (expectSingle n wr) (funext fun r1 => ?_)
  rw [push_sum, ← expectSingle_mul_const]
  refine congrArg (expectSingle n wr) (funext fun r2 => ?_)
  congr 1
  have hterm : ∀ c : ZMod n,
      (if A ≤ ‖cyclicNoiseCoeff n f x (shiftSupport c y) r1 r2‖ then (1 : ℝ) else 0) =
      (if A ^ 2 ≤ ‖fourierCoeff n f x * fourierCoeff n f r2‖ ^ 2 +
          ‖fourierCoeff n f y * fourierCoeff n f r1‖ ^ 2 +
          2 * ‖fourierCoeff n f x * fourierCoeff n f r2‖ * ‖fourierCoeff n f y * fourierCoeff n f r1‖ *
          Real.cos ((Complex.arg (fourierCoeff n f y * fourierCoeff n f r1) -
            Complex.arg (fourierCoeff n f x * fourierCoeff n f r2)) +
            2 * Real.pi * ((f * c).val : ℝ) / (n : ℝ))
       then (1 : ℝ) else 0) := by
    intro c
    have hcoeff : cyclicNoiseCoeff n f x (shiftSupport c y) r1 r2 =
        fourierCoeff n f x * fourierCoeff n f r2 +
        zeta n ^ (f * c).val * (fourierCoeff n f y * fourierCoeff n f r1) := by
      unfold cyclicNoiseCoeff
      rw [fourierCoeff_shift, mul_assoc]
    rw [hcoeff]
    have hiff : A ≤ ‖fourierCoeff n f x * fourierCoeff n f r2 +
        zeta n ^ (f * c).val * (fourierCoeff n f y * fourierCoeff n f r1)‖ ↔
        A ^ 2 ≤ ‖fourierCoeff n f x * fourierCoeff n f r2 +
        zeta n ^ (f * c).val * (fourierCoeff n f y * fourierCoeff n f r1)‖ ^ 2 := by
      constructor
      · intro h; exact pow_le_pow_left₀ hA.le h 2
      · intro h; nlinarith [norm_nonneg (fourierCoeff n f x * fourierCoeff n f r2 +
          zeta n ^ (f * c).val * (fourierCoeff n f y * fourierCoeff n f r1))]
    rw [if_congr hiff rfl rfl, norm_sq_add_zeta_pow_mul]
  simp_rw [hterm]
  exact sum_zmod_mul_eq_sum_fin hf (fun k =>
    if A ^ 2 ≤ ‖fourierCoeff n f x * fourierCoeff n f r2‖ ^ 2 +
        ‖fourierCoeff n f y * fourierCoeff n f r1‖ ^ 2 +
        2 * ‖fourierCoeff n f x * fourierCoeff n f r2‖ * ‖fourierCoeff n f y * fourierCoeff n f r1‖ *
        Real.cos ((Complex.arg (fourierCoeff n f y * fourierCoeff n f r1) -
          Complex.arg (fourierCoeff n f x * fourierCoeff n f r2)) +
          2 * Real.pi * (k : ℝ) / (n : ℝ))
    then (1 : ℝ) else 0)

end FourierBounds
