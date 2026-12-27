module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Certified Single-Frequency Fourier Tail Bounds

This file defines the discrete probability spaces and Fourier coefficients for HQC
cyclic noise and Model 2, along with the Gaussian benchmark `gaussTailPG`, matching
Section 3.3 and Appendix B of the paper.
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset

/-- The uniform space of weight-`w` binary supports in `ZMod n`. -/
def R_w (n w : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  (Finset.univ : Finset (ZMod n)).powersetCard w

/-- The primitive `n`-th root of unity `ζ = exp(2πi / n)`. -/
def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Single-frequency Fourier coefficient `û(f) = ∑_{j ∈ S} ζ^{(f*j).val}`. -/
def fourierCoeff (n : ℕ) (f : ZMod n) (S : Finset (ZMod n)) : ℂ :=
  ∑ j ∈ S, zeta n ^ (f * j).val

/-- Cyclic-noise Fourier coefficient `N̂(f) = x̂(f) r̂_2(f) + ŷ(f) r̂_1(f)`. -/
def cyclicNoiseCoeff (n : ℕ) (f : ZMod n)
    (x y r1 r2 : Finset (ZMod n)) : ℂ :=
  fourierCoeff n f x * fourierCoeff n f r2 +
  fourierCoeff n f y * fourierCoeff n f r1

/-- Expectation over a uniform weight-`w` support `S ∈ R_w n w`. -/
def expectSingle (n w : ℕ) [NeZero n] (F : Finset (ZMod n) → ℝ) : ℝ :=
  (∑ S ∈ R_w n w, F S) / (n.choose w : ℝ)

/-- Probability of a predicate on a uniform weight-`w` support `S ∈ R_w n w`. -/
def probSingle (n w : ℕ) [NeZero n] (P : Finset (ZMod n) → Prop) [DecidablePred P] : ℝ :=
  expectSingle n w (fun S => if P S then 1 else 0)

/-- Expectation over the four independent cyclic-noise supports `(x, y, r1, r2)`. -/
def expectCyclic (n w wr : ℕ) [NeZero n]
    (F : Finset (ZMod n) → Finset (ZMod n) → Finset (ZMod n) → Finset (ZMod n) → ℝ) : ℝ :=
  expectSingle n w fun x =>
    expectSingle n w fun y =>
      expectSingle n wr fun r1 =>
        expectSingle n wr fun r2 => F x y r1 r2

/-- Cyclic-noise Fourier tail probability `Pr[|N̂(f)| ≥ A]`. -/
def probCyclic (n w wr : ℕ) [NeZero n] (f : ZMod n) (A : ℝ) : ℝ :=
  expectCyclic n w wr fun x y r1 r2 =>
    if A ≤ ‖cyclicNoiseCoeff n f x y r1 r2‖ then 1 else 0

/-! ### Model 2 definitions -/

/-- Unnormalized hypergeometric weight `C(wr, k) * C(n - wr, w - k)`. -/
def hypWeight (n w wr k : ℕ) : ℕ :=
  wr.choose k * (n - wr).choose (w - k)

/-- Hypergeometric marginal probability `p_k = Pr[H_c = k]`. -/
def hypProb (n w wr k : ℕ) : ℝ :=
  (hypWeight n w wr k : ℝ) / (n.choose w : ℝ)

/-- Probability generating function `M_H(z) = ∑_{k=0}^d p_k z^k` with `d = min w wr`. -/
def M_H (n w wr : ℕ) (z : ℝ) : ℝ :=
  ∑ k : Fin (min w wr + 1), hypProb n w wr k.val * z ^ k.val

/-- Unconditioned i.i.d. product weight of a coordinate vector `v : ZMod n → Fin (d + 1)`. -/
def m2Weight (n w wr : ℕ) [NeZero n] (v : ZMod n → Fin (min w wr + 1)) : ℝ :=
  ∏ j : ZMod n, hypProb n w wr (v j).val

/-- Conditioning mass `P_W = Pr[∑_{c ∈ ZMod n} H_c = w * wr]`. -/
def PW (n w wr : ℕ) [NeZero n] : ℝ :=
  ∑ v : ZMod n → Fin (min w wr + 1),
    if (∑ j : ZMod n, (v j).val) = w * wr then m2Weight n w wr v else 0

/-- Model 2 Fourier coefficient `N̂_M2(f)` for two vectors `v1, v2`. -/
def fourierModel2 (n : ℕ) [NeZero n] (f : ZMod n) {d : ℕ}
    (v1 v2 : ZMod n → Fin (d + 1)) : ℂ :=
  ∑ j : ZMod n, ((v1 j).val + (v2 j).val : ℂ) * zeta n ^ (f * j).val

/-- Model 2 Fourier tail probability `Pr[|N̂_M2(f)| ≥ A]`. -/
def probModel2 (n w wr : ℕ) [NeZero n] (f : ZMod n) (A : ℝ) : ℝ :=
  (1 / (PW n w wr) ^ 2) *
    ∑ v1 : ZMod n → Fin (min w wr + 1),
      ∑ v2 : ZMod n → Fin (min w wr + 1),
        if (∑ j : ZMod n, (v1 j).val) = w * wr ∧
           (∑ j : ZMod n, (v2 j).val) = w * wr ∧
           A ≤ ‖fourierModel2 n f v1 v2‖
        then m2Weight n w wr v1 * m2Weight n w wr v2
        else 0

/-! ### Gaussian benchmark definitions -/

/-- Per-frequency variance `v_w = w (n - w) / (n - 1)`. -/
def varSingle (n w : ℕ) : ℝ :=
  (w : ℝ) * (n - w : ℝ) / (n - 1 : ℝ)

/-- Threshold `A = √(2 v_w v_{w_r} η)`. -/
def threshA (n w wr : ℕ) (η : ℝ) : ℝ :=
  Real.sqrt (2 * varSingle n w * varSingle n wr * η)

/-- Complex Gaussian inner-product tail `P_G(η) = ∫_0^∞ u exp(-u - 2η/u) du`. -/
def gaussTailPG (η : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u - 2 * η / u)

/-! ### Basic properties of `R_w`, `zeta`, `fourierCoeff`, and `expectSingle` -/

lemma R_w_card (n w : ℕ) [NeZero n] : (R_w n w).card = n.choose w := by
  simp [R_w, ZMod.card]

lemma zeta_pow_eq_exp (n k : ℕ) :
    zeta n ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma zeta_pow_n {n : ℕ} (hn : n ≠ 0) : zeta n ^ n = 1 := by
  rw [zeta_pow_eq_exp]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : 2 * ↑Real.pi * Complex.I * (n : ℂ) / (n : ℂ) = 2 * ↑Real.pi * Complex.I := by
    field_simp [hnC]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

lemma zeta_pow_add_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    zeta n ^ (k % n) = zeta n ^ k := by
  have h := Nat.div_add_mod k n
  conv_rhs => rw [← h, pow_add, pow_mul, zeta_pow_n hn, one_pow, one_mul]

lemma zeta_pow_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    zeta n ^ (a + b).val = zeta n ^ a.val * zeta n ^ b.val := by
  have hn : n ≠ 0 := NeZero.ne n
  rw [ZMod.val_add, zeta_pow_add_mod hn, pow_add]

lemma norm_zeta (n : ℕ) : ‖zeta n‖ = 1 := by
  rw [zeta]
  have harg : (2 * ↑Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_zeta_pow (n k : ℕ) : ‖zeta n ^ k‖ = 1 := by
  rw [norm_pow, norm_zeta, one_pow]

lemma zeta_pow_re (n k : ℕ) :
    (zeta n ^ k).re = Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  rw [zeta_pow_eq_exp]
  have harg : 2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

lemma fourierCoeff_re (n : ℕ) (f : ZMod n) (S : Finset (ZMod n)) :
    (fourierCoeff n f S).re = ∑ j ∈ S, Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)) := by
  simp only [fourierCoeff, Complex.re_sum, zeta_pow_re]

lemma norm_fourierCoeff_le (n : ℕ) (f : ZMod n) (S : Finset (ZMod n)) :
    ‖fourierCoeff n f S‖ ≤ S.card := by
  calc
    ‖fourierCoeff n f S‖ ≤ ∑ j ∈ S, ‖zeta n ^ (f * j).val‖ := norm_sum_le _ _
    _ = ∑ _j ∈ S, (1 : ℝ) := by simp [norm_zeta]
    _ = S.card := by simp

lemma expectSingle_nonneg {n w : ℕ} [NeZero n] {F : Finset (ZMod n) → ℝ}
    (hF : ∀ S ∈ R_w n w, 0 ≤ F S) : 0 ≤ expectSingle n w F :=
  div_nonneg (Finset.sum_nonneg hF) (Nat.cast_nonneg _)

lemma expectSingle_mono {n w : ℕ} [NeZero n] {F G : Finset (ZMod n) → ℝ}
    (h : ∀ S ∈ R_w n w, F S ≤ G S) : expectSingle n w F ≤ expectSingle n w G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

lemma expectSingle_add {n w : ℕ} [NeZero n] (F G : Finset (ZMod n) → ℝ) :
    expectSingle n w (fun S => F S + G S) = expectSingle n w F + expectSingle n w G := by
  simp [expectSingle, Finset.sum_add_distrib, add_div]

lemma expectSingle_mul_const {n w : ℕ} [NeZero n] (c : ℝ) (F : Finset (ZMod n) → ℝ) :
    expectSingle n w (fun S => c * F S) = c * expectSingle n w F := by
  simp [expectSingle, ← Finset.mul_sum, mul_div_assoc]

lemma expectSingle_const {n w : ℕ} [NeZero n] (hw : w ≤ n) (c : ℝ) :
    expectSingle n w (fun _ => c) = c := by
  have hpos : (n.choose w : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hw).ne'
  simp [expectSingle, R_w_card, hpos]

end FourierBounds
