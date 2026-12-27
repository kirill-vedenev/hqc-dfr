module

public import FourierBounds.PhaseShift
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Proposition 8: Upper Bound on the Model 2 Fourier Tail (`prop:model2-ub`)

Defines the modified Bessel function `besselI0`, proves its monotonicity, complex-norm
integral identity, scaled Gaussian-integral upper and lower bounds, the exact cosine
power-sum identity `cos_pow_sum_zmod`, and Proposition 8 (`model2_fourier_upper_bound`).
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset MeasureTheory Set

/-- Modified Bessel function of the first kind of order 0:
`I₀(x) = (1/π) ∫_0^π exp(x cos θ) dθ`. -/
def besselI0 (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ)

lemma besselI0_nonneg (x : ℝ) : 0 ≤ besselI0 x := by
  unfold besselI0
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => (Real.exp_pos _).le

lemma besselI0_pos (x : ℝ) : 0 < besselI0 x := by
  unfold besselI0
  refine mul_pos (by positivity) ?_
  have hcont : Continuous (fun θ => Real.exp (x * Real.cos θ)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  exact intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
    (fun θ _ => (Real.exp_pos _).le) ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.exp_pos _⟩

/-- `I₀` is nondecreasing on `[0, ∞)`. -/
lemma besselI0_mono {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂) :
    besselI0 x₁ ≤ besselI0 x₂ := by
  have hfold : ∀ x : ℝ, (∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.exp (x * Real.cos θ) + Real.exp (-(x * Real.cos θ))) := by
    intro x
    have hcont : Continuous (fun θ => Real.exp (x * Real.cos θ)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have href : (∫ θ in (Real.pi / 2)..Real.pi, Real.exp (x * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(x * Real.cos θ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (f := fun θ => Real.exp (x * Real.cos θ)) Real.pi (a := 0) (b := Real.pi / 2)
      have hsub1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hsub2 : Real.pi - 0 = Real.pi := sub_zero _
      rw [hsub1, hsub2] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun θ _ => by simp [Real.cos_pi_sub]
    rw [hsp, href, ← intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => Real.exp (-(x * Real.cos θ))).intervalIntegrable _ _)]
  unfold besselI0
  rw [hfold x₁, hfold x₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : ∀ x : ℝ, IntervalIntegrable
      (fun θ => Real.exp (x * Real.cos θ) + Real.exp (-(x * Real.cos θ))) volume 0 (Real.pi / 2) := fun x =>
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).add
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos).neg)).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on (by positivity) (hc x₁) (hc x₂) fun θ hθ => ?_
  have hc_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have h1 : Real.exp (x₁ * Real.cos θ) ≤ Real.exp (x₂ * Real.cos θ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h12 hc_nn)
  have h2 : Real.exp (-(x₁ + x₂) * Real.cos θ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : (Real.exp (x₂ * Real.cos θ) + Real.exp (-(x₂ * Real.cos θ))) -
      (Real.exp (x₁ * Real.cos θ) + Real.exp (-(x₁ * Real.cos θ))) =
      (Real.exp (x₂ * Real.cos θ) - Real.exp (x₁ * Real.cos θ)) *
      (1 - Real.exp (-(x₁ + x₂) * Real.cos θ)) := by
    have he1 : Real.exp (x₂ * Real.cos θ) * Real.exp (-(x₁ + x₂) * Real.cos θ) = Real.exp (-(x₁ * Real.cos θ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (x₁ * Real.cos θ) * Real.exp (-(x₁ + x₂) * Real.cos θ) = Real.exp (-(x₂ * Real.cos θ)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp (x₂ * Real.cos θ) - Real.exp (x₁ * Real.cos θ)) *
        (1 - Real.exp (-(x₁ + x₂) * Real.cos θ)) =
        Real.exp (x₂ * Real.cos θ) - Real.exp (x₁ * Real.cos θ) -
        Real.exp (x₂ * Real.cos θ) * Real.exp (-(x₁ + x₂) * Real.cos θ) +
        Real.exp (x₁ * Real.cos θ) * Real.exp (-(x₁ + x₂) * Real.cos θ) by ring]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Integral over `[0, 2π]` equals `2π * I₀(x)`. -/
lemma besselI0_eq_two_pi (x : ℝ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (x * Real.cos θ) = besselI0 x := by
  have hcont : Continuous (fun θ => Real.exp (x * Real.cos θ)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have href : (∫ θ in Real.pi..(2 * Real.pi), Real.exp (x * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (f := fun θ => Real.exp (x * Real.cos θ)) (2 * Real.pi) (a := 0) (b := Real.pi)
    have hsub1 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have hsub2 : 2 * Real.pi - 0 = 2 * Real.pi := sub_zero _
    rw [hsub1, hsub2] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ _ => by simp [Real.cos_two_pi_sub]
  rw [hsp, href]
  unfold besselI0
  ring

/-- Complex-norm identity: `(1/(2π)) ∫_0^{2π} exp(κ Re(e^{-iφ} z)) dφ = I₀(κ ‖z‖)`. -/
lemma besselI0_complex_norm (κ : ℝ) (z : ℂ) :
    (1 / (2 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * (Complex.exp (-(φ : ℂ) * Complex.I) * z).re) =
      besselI0 (κ * ‖z‖) := by
  by_cases hz : z = 0
  · simp [hz, besselI0]
    field_simp [Real.pi_pos.ne']
  · have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hre : ∀ φ : ℝ, (Complex.exp (-(φ : ℂ) * Complex.I) * z).re = ‖z‖ * Real.cos (φ - Complex.arg z) := by
      intro φ
      conv_lhs => rw [hpolar]
      have h1 : Complex.exp (-(φ : ℂ) * Complex.I) * ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) * Complex.exp ((((Complex.arg z - φ) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
      congr 2; ring
    simp_rw [hre, ← mul_assoc]
    have hper : Function.Periodic (fun φ : ℝ => Real.exp (κ * ‖z‖ * Real.cos φ)) (2 * Real.pi) := fun φ => by
      simp [Real.cos_add_two_pi]
    have hshift : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * ‖z‖ * Real.cos (φ - Complex.arg z))) =
        ∫ φ in (-Complex.arg z)..(2 * Real.pi - Complex.arg z), Real.exp (κ * ‖z‖ * Real.cos φ) := by
      have := intervalIntegral.integral_comp_sub_right
        (f := fun φ : ℝ => Real.exp (κ * ‖z‖ * Real.cos φ)) (Complex.arg z) (a := 0) (b := 2 * Real.pi)
      simpa using this
    rw [hshift]
    have hper_eq := Function.Periodic.intervalIntegral_add_eq hper (-Complex.arg z) 0
    have h1 : -Complex.arg z + 2 * Real.pi = 2 * Real.pi - Complex.arg z := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [h1, h2] at hper_eq
    rw [hper_eq, besselI0_eq_two_pi]

/-- `x ↦ exp(-x) * I₀(x)` is antitone on `[0, ∞)`. -/
lemma besselI0_scaled_antitone {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) :
    Real.exp (-x₂) * besselI0 x₂ ≤ Real.exp (-x₁) * besselI0 x₁ := by
  have hrew : ∀ x : ℝ, Real.exp (-x) * besselI0 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) := by
    intro x
    unfold besselI0
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hrew x₁, hrew x₂]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : ∀ x : ℝ, IntervalIntegrable (fun θ => Real.exp (-x * (1 - Real.cos θ))) volume 0 Real.pi := fun x =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos))).intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on Real.pi_pos.le (hc x₂) (hc x₁) fun θ _ => ?_
  exact Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ])

/-! ### Elementary cosine Taylor bounds and Gaussian-integral bounds on `e^{-x} I₀(x)` -/

lemma one_sub_cos_le_sq_div_two {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
  have hg_deriv : ∀ t ∈ Icc 0 θ, HasDerivAt g (t - Real.sin t) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hg_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
    linarith [Real.sin_le ht.1.le]
  have h0 : g 0 ≤ g θ := hg_mono (left_mem_Icc.mpr hθ) (right_mem_Icc.mpr hθ) hθ
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cos_zero, sub_self] at h0
  linarith

lemma one_sub_cos_ge_sq_sub_pow4 {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  -- First show `0 ≤ sin t - (t - t^3 / 6)` for `t ≥ 0`
  have hsin_ge : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
    have hf_d : ∀ u ∈ Icc 0 t, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u _ => by
      have h1 := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - u ^ 2 / 2) u := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (u ^ 2 / 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 6 using 1; ring
        exact (hasDerivAt_id u).sub hp
      exact h1.sub h2
    have hf_mono : MonotoneOn f (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu => (hf_d u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hf_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_)
      rw [interior_Icc] at hu
      rw [(hf_d u (Set.Ioo_subset_Icc_self hu)).deriv]
      linarith [one_sub_cos_le_sq_div_two hu.1.le]
    have h0 := hf_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simp only [f, Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
    linarith
  let g : ℝ → ℝ := fun t => (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24)
  have hg_d : ∀ t ∈ Icc 0 θ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - t ^ 4 / 24) (t - t ^ 3 / 6) t := by
        have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (t ^ 3 / 6) t := by
          convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
        exact ha.sub hb
      exact h1.sub h2
  have hg_mono : MonotoneOn g (Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun t ht => (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hg_d t (Set.Ioo_subset_Icc_self ht)).deriv]
    linarith [hsin_ge t ht.1.le]
  have h0 := hg_mono (left_mem_Icc.mpr hθ) (right_mem_Icc.mpr hθ) hθ
  simp only [g, Real.cos_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_div] at h0
  linarith

/-- Gaussian-integral upper bound on `e^{-x} I₀(x)` (accurate to `0.002` bits for `x ≥ 500`). -/
theorem besselI0_scaled_upper {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * besselI0 x ≤
      1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * x) + Real.exp (-(1199 / 240000 : ℝ) * x) := by
  have hrew : Real.exp (-x) * besselI0 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) := by
    unfold besselI0
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  have hcont : Continuous (fun θ => Real.exp (-x * (1 - Real.cos θ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos))
  have h15_le : (1 / 10 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 10))
    (hcont.intervalIntegrable (μ := volume) (1 / 10) Real.pi)).symm
  rw [hsplit, mul_add]
  refine add_le_add ?_ ?_
  · -- First piece `[0, 1/5]` bounded by Gaussian integral `∫_{Ioi 0} exp(-(299/600) x θ²)`
    set b : ℝ := (1199 / 2400 : ℝ) * x
    have hb : 0 < b := by positivity
    have hle1 : (∫ θ in (0 : ℝ)..(1 / 10 : ℝ), Real.exp (-x * (1 - Real.cos θ))) ≤
        ∫ θ in (0 : ℝ)..(1 / 10 : ℝ), Real.exp (-b * θ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable _ _)
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _)
        fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hcos := one_sub_cos_ge_sq_sub_pow4 hθ.1
      have hsq : θ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hθ.1, hθ.2]
      have hlb : (1199 / 2400 : ℝ) * θ ^ 2 ≤ θ ^ 2 / 2 - θ ^ 4 / 24 := by
        have h1 : 0 ≤ θ ^ 2 * (1 / 2 - θ ^ 2 / 24 - 1199 / 2400) := mul_nonneg (sq_nonneg θ) (by linarith)
        have h2 : θ ^ 2 / 2 - θ ^ 4 / 24 - (1199 / 2400 : ℝ) * θ ^ 2 = θ ^ 2 * (1 / 2 - θ ^ 2 / 24 - 1199 / 2400) := by ring
        linarith
      dsimp only [b]; nlinarith
    have hle2 : (∫ θ in (0 : ℝ)..(1 / 10 : ℝ), Real.exp (-b * θ ^ 2)) ≤
        ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
        (ae_of_all _ fun θ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun θ hθ => hθ.1)
    have hgauss := integral_gaussian_Ioi b
    have halg : (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
        1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * x) := by
      have hsq : ((1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2)) ^ 2 =
          (1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * x)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        dsimp only [b]
        field_simp [Real.pi_pos.ne', hx.ne']
        ring
      nlinarith [show 0 ≤ (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) by positivity,
        show 0 ≤ 1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * x) by positivity]
    calc
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(1 / 10 : ℝ), Real.exp (-x * (1 - Real.cos θ))
          ≤ (1 / Real.pi) * ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
      _ = (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) := by rw [hgauss]
      _ = 1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * x) := halg
  · -- Second piece `[1/5, π]` bounded by `exp(-(299/15000) x)`
    have hcos15 : (1199 / 240000 : ℝ) ≤ 1 - Real.cos (1 / 10) := by
      have h := one_sub_cos_ge_sq_sub_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      linarith
    have hle : (∫ θ in (1 / 10 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ))) ≤
        ∫ _θ in (1 / 10 : ℝ)..Real.pi, Real.exp (-(1199 / 240000 : ℝ) * x) := by
      refine intervalIntegral.integral_mono_on h15_le
        (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hcos_le : Real.cos θ ≤ Real.cos (1 / 10) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hθ.2 hθ.1
      nlinarith
    calc
      (1 / Real.pi) * ∫ θ in (1 / 10 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ))
          ≤ (1 / Real.pi) * ((Real.pi - 1 / 10) * Real.exp (-(1199 / 240000 : ℝ) * x)) := by
            have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
            simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      _ ≤ Real.exp (-(1199 / 240000 : ℝ) * x) := by
            have h1 : (1 / Real.pi) * (Real.pi - 1 / 10) ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one Real.pi_pos]; linarith
            nlinarith [Real.exp_pos (-(1199 / 240000 : ℝ) * x)]

/-- Gaussian-integral lower bound on `e^{-x} I₀(x)` (exact to `16+` digits for `x ≥ 80`). -/
theorem besselI0_scaled_lower {x : ℝ} (hx : 0 < x) :
    1 / Real.sqrt (2 * Real.pi * x) - (2 / (Real.pi * x)) * Real.exp (-x / 2) ≤
      Real.exp (-x) * besselI0 x := by
  have hrew : Real.exp (-x) * besselI0 x =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) := by
    unfold besselI0
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  have hcont : Continuous (fun θ => Real.exp (-x * (1 - Real.cos θ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos))
  have h1_le_pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  -- Drop `[1, π]`
  have hge1 : (∫ θ in (0 : ℝ)..(1 : ℝ), Real.exp (-x * (1 - Real.cos θ))) ≤
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 Real.pi)]
    have hnn : 0 ≤ ∫ θ in (1 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) :=
      intervalIntegral.integral_nonneg h1_le_pi fun θ _ => (Real.exp_pos _).le
    linarith
  -- Compare `1 - cos θ ≤ θ^2 / 2` on `[0, 1]`
  set b : ℝ := x / 2
  have hb : 0 < b := by positivity
  have hge2 : (∫ θ in (0 : ℝ)..(1 : ℝ), Real.exp (-b * θ ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(1 : ℝ), Real.exp (-x * (1 - Real.cos θ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun θ hθ => ?_
    apply Real.exp_le_exp.mpr
    have hcos := one_sub_cos_le_sq_div_two hθ.1
    dsimp only [b]; nlinarith
  -- Express `∫_0^1 exp(-b θ^2)` as `∫_{Ioi 0} - ∫_{Ioi 1}`
  have hint_g : IntegrableOn (fun θ : ℝ => Real.exp (-b * θ ^ 2)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hsplit_g : (∫ θ in (0 : ℝ)..(1 : ℝ), Real.exp (-b * θ ^ 2)) +
      (∫ θ in Ioi (1 : ℝ), Real.exp (-b * θ ^ 2)) =
      ∫ θ in Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_union (disjoint_left.mpr fun t ht1 ht2 => by linarith [(Set.mem_Ioc.mp ht1).2, Set.mem_Ioi.mp ht2])
        measurableSet_Ioi (hint_g.mono_set (fun t ht => (Set.mem_Ioc.mp ht).1))
        (hint_g.mono_set (fun t ht => by
          have h1 : 1 < t := Set.mem_Ioi.mp ht
          exact Set.mem_Ioi.mpr (by linarith)))]
    congr 1; congr 1; ext t; rw [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi, Set.mem_Ioi]
    exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => by linarith),
      fun ht => if h1 : t ≤ 1 then Or.inl ⟨ht, h1⟩ else Or.inr (lt_of_not_ge h1)⟩
  -- Bound tail `∫_{Ioi 1} exp(-b θ^2) ≤ ∫_{Ioi 1} exp(-b θ) = (1/b) exp(-b)`
  have htail_exp : (∫ θ in Ioi (1 : ℝ), Real.exp (-b * θ)) = (1 / b) * Real.exp (-b) := by
    have hderiv : ∀ θ ∈ Ici (1 : ℝ),
        HasDerivAt (fun t => -(1 / b) * Real.exp (-b * t)) (Real.exp (-b * θ)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => -b * t) (-b) θ := by simpa using (hasDerivAt_id θ).const_mul (-b)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t)) (Real.exp (-b * θ) * (-b)) θ :=
        (Real.hasDerivAt_exp (-b * θ)).comp θ h1
      convert h2.const_mul (-(1 / b)) using 1
      field_simp [hb.ne']
    have htend : Filter.Tendsto (fun t : ℝ => -(1 / b) * Real.exp (-b * t)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => -b * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / b))
    have hint_lin : IntegrableOn (fun θ : ℝ => Real.exp (-b * θ)) (Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -b < 0) 1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_lin htend
    simpa [mul_one] using hftc
  have htail_le : (∫ θ in Ioi (1 : ℝ), Real.exp (-b * θ ^ 2)) ≤ (1 / b) * Real.exp (-b) := by
    rw [← htail_exp]
    refine setIntegral_mono_on
      (hint_g.mono_set (fun t ht => Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])))
      (integrableOn_exp_mul_Ioi (by linarith : -b < 0) 1) measurableSet_Ioi fun θ hθ => ?_
    apply Real.exp_le_exp.mpr
    have h1 : 1 < θ := Set.mem_Ioi.mp hθ
    nlinarith [mul_pos hb (show 0 < θ * (θ - 1) by nlinarith)]
  have hgauss := integral_gaussian_Ioi b
  have halg : (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) = 1 / Real.sqrt (2 * Real.pi * x) := by
    have hsq : ((1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2)) ^ 2 =
        (1 / Real.sqrt (2 * Real.pi * x)) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp only [b]; field_simp [Real.pi_pos.ne', hx.ne']
    nlinarith [show 0 ≤ (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) by positivity,
      show 0 ≤ 1 / Real.sqrt (2 * Real.pi * x) by positivity]
  have halg2 : (1 / Real.pi) * ((1 / b) * Real.exp (-b)) = (2 / (Real.pi * x)) * Real.exp (-x / 2) := by
    dsimp only [b]
    have hneg : -(x / 2) = -x / 2 := by ring
    rw [hneg]
    field_simp [Real.pi_pos.ne', hx.ne']
  calc
    1 / Real.sqrt (2 * Real.pi * x) - (2 / (Real.pi * x)) * Real.exp (-x / 2)
        = (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2 - (1 / b) * Real.exp (-b)) := by
          rw [mul_sub, halg, halg2]
    _ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..(1 : ℝ), Real.exp (-b * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hgauss, hsplit_g, htail_le]) (by positivity)
    _ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-x * (1 - Real.cos θ)) :=
          mul_le_mul_of_nonneg_left (hge2.trans hge1) (by positivity)

/-! ### Exact cosine power-sum identity over `ZMod n` -/

/-- For prime `n`, nonzero `f : ZMod n`, and `r < n`, the exact sum of `r`-th powers of
`cos(2π(f*j)/n)` over `j ∈ ZMod n` equals `n * C(r, r/2) / 4^(r/2)` for even `r` and `0` for odd `r`. -/
theorem cos_pow_sum_zmod {n : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {r : ℕ} (hr : r < n) :
    (∑ j : ZMod n, (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))) ^ r) =
      if Even r then (n : ℝ) * (r.choose (r / 2) : ℝ) / (4 : ℝ) ^ (r / 2) else 0 := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hn_ne : (n : ℕ) ≠ 0 := hn_pos.ne'
  rw [sum_zmod_mul_eq_sum_fin hf (fun k => (Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) ^ r)]
  -- Lift to `ℂ` using `cos θ = (ζ^k + (ζ^k)⁻¹) / 2`
  have hcos_C : ∀ k : ℕ, ((Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      (zeta n ^ k + (zeta n ^ k)⁻¹) / 2 := by
    intro k
    rw [zeta_pow_eq_exp, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    have harg : 2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg]
    have hneg : -(((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by ring
    rw [hneg]
  have hsum_C : (∑ k : Fin n, (((Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ r)) =
      if Even r then ((n : ℝ) * (r.choose (r / 2) : ℝ) / (4 : ℝ) ^ (r / 2) : ℂ) else 0 := by
    simp_rw [hcos_C, div_pow, ← Finset.sum_div]
    have hexp : ∀ k : Fin n, (zeta n ^ k.val + (zeta n ^ k.val)⁻¹) ^ r =
        ∑ m ∈ Finset.range (r + 1), (r.choose m : ℂ) *
          (zeta n ^ m * (zeta n)⁻¹ ^ (r - m)) ^ k.val := by
      intro k
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow, ← pow_mul,
        mul_comm k.val m, mul_comm k.val (r - m), ← inv_pow]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    -- Geometric sum for each `m ∈ range (r + 1)`
    have hgeom : ∀ m ∈ Finset.range (r + 1),
        (∑ k : Fin n, (r.choose m : ℂ) * (zeta n ^ m * (zeta n)⁻¹ ^ (r - m)) ^ k.val) =
        if 2 * m = r then (n : ℂ) * (r.choose m : ℂ) else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [← Finset.mul_sum]
      set w : ℂ := zeta n ^ m * (zeta n)⁻¹ ^ (r - m)
      by_cases h2m : 2 * m = r
      · simp only [h2m, ↓reduceIte]
        have hw1 : w = 1 := by
          have hm_eq : r - m = m := by omega
          dsimp only [w]
          rw [hm_eq, ← mul_pow, mul_inv_cancel₀ (by rw [zeta]; exact Complex.exp_ne_zero _), one_pow]
        simp [hw1, mul_comm]
      · simp only [h2m, ↓reduceIte]
        have hw_ne : w ≠ 1 := by
          intro hw1
          have hexp_w : w = Complex.exp (2 * Real.pi * Complex.I * (((2 * (m : ℤ) - (r : ℤ)) : ℤ) : ℂ) / (n : ℂ)) := by
            dsimp only [w]
            rw [inv_pow, zeta_pow_eq_exp, zeta_pow_eq_exp, ← Complex.exp_neg, ← Complex.exp_add]
            congr 1; push_cast
            have hm_le : m ≤ r := by omega
            rw [Nat.cast_sub hm_le]
            ring
          rw [hexp_w, Complex.exp_eq_one_iff] at hw1
          obtain ⟨q, hq⟩ := hw1
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
          have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
          have hq_eq : ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℂ) = ((q * (n : ℤ) : ℤ) : ℂ) := by
            have h1 : 2 * ↑Real.pi * Complex.I * ((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℂ) =
                (q : ℂ) * (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by
              have hdiv := congrArg (· * (n : ℂ)) hq
              simpa [div_mul_cancel₀ _ hnC] using hdiv
            have h2 : (2 * ↑Real.pi * Complex.I) * (((2 * (m : ℤ) - (r : ℤ) : ℤ) : ℂ) - ((q * (n : ℤ) : ℤ) : ℂ)) = 0 := by
              push_cast at h1 ⊢; linear_combination h1
            have hne : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)
          have hq_int : 2 * (m : ℤ) - (r : ℤ) = q * (n : ℤ) := by exact_mod_cast hq_eq
          have hlt_abs : |2 * (m : ℤ) - (r : ℤ)| < (n : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          have hq0 : q = 0 := by
            by_contra hq_ne
            have h1 : 1 ≤ |q| := Int.one_le_abs hq_ne
            have h2 : (n : ℤ) ≤ |q * (n : ℤ)| := by
              rw [abs_mul, abs_of_pos (by exact_mod_cast hn_pos : (0 : ℤ) < n)]
              nlinarith
            rw [← hq_int] at h2; linarith
          rw [hq0, zero_mul] at hq_int
          omega
        have hw_n : w ^ n = 1 := by
          dsimp only [w]
          rw [mul_pow, ← pow_mul, mul_comm m n, pow_mul, zeta_pow_n hn_ne, one_pow, one_mul,
            inv_pow, inv_pow, ← pow_mul, mul_comm (r - m) n, pow_mul, zeta_pow_n hn_ne, one_pow, inv_one]
        have hsum0 : (∑ k : Fin n, w ^ k.val) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k) n]
          have hmul : (w - 1) * ∑ k ∈ Finset.range n, w ^ k = w ^ n - 1 := by
            rw [mul_comm]; exact geom_sum_mul w n
          rw [hw_n, sub_self] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne)
        rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl hgeom]
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      have hhalf : r / 2 = k := by omega
      have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hite : ∀ m ∈ Finset.range (r + 1),
          (if 2 * m = r then (n : ℂ) * (r.choose m : ℂ) else 0) =
          (if m = k then (n : ℂ) * (r.choose k : ℂ) else 0) := fun m _ => by
        by_cases hm : m = k
        · subst hm; simp [hk, two_mul]
        · have hne : 2 * m ≠ r := by omega
          simp [hm, hne]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', ite_eq_left hmem, hhalf]
      have h2r : (2 : ℂ) ^ r = (4 : ℂ) ^ k := by
        rw [hk, ← two_mul, pow_mul]; norm_num
      rw [h2r]; push_cast; ring
    · have hzero : ∀ m ∈ Finset.range (r + 1),
          (if 2 * m = r then (n : ℂ) * (r.choose m : ℂ) else 0) = 0 := fun m _ => by
        have hne : 2 * m ≠ r := fun h => hev ⟨m, by omega⟩
        simp [hne]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_div]
  have hre := congrArg Complex.re hsum_C
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  split_ifs at hre ⊢
  · have hrhs : (((n : ℝ) * (r.choose (r / 2) : ℝ) / (4 : ℝ) ^ (r / 2) : ℝ) : ℂ) =
        ((n : ℝ) : ℂ) * ((r.choose (r / 2) : ℝ) : ℂ) / (((4 : ℝ) ^ (r / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← hrhs, Complex.ofReal_re] at hre
    exact hre
  · simpa using hre

/-! ### Proposition 8 (`prop:model2-ub`): Model 2 Fourier tail upper bound -/

/-- Helper: finite sum of interval integrals equals integral of finite sum. -/
lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hsum_int : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert k t hk iht =>
      intro ht
      have hk' := ht k (Finset.mem_insert_self k t)
      have ht' := iht (fun j hj => ht j (Finset.mem_insert_of_mem hj))
      simpa [Finset.sum_insert hk] using hk'.add ht'
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := h i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 (hsum_int s h2), ih h2]

/-- Orthogonality of complex exponentials on `[-π, π]`. -/
lemma complex_exp_orthog (m : ℤ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsub : (Real.pi - -Real.pi : ℝ) = 2 * Real.pi := by ring
    rw [hsub]; push_cast; field_simp [hpi]
  · simp only [hm, ↓reduceIte]
    have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * Complex.I * (t : ℂ)) ((m : ℂ) * Complex.I) θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)))
          (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) * ((m : ℂ) * Complex.I)) θ :=
        (Complex.hasDerivAt_exp _).comp θ h1
      convert h2.div_const ((m : ℂ) * Complex.I) using 1
      field_simp [hmI]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : (m : ℂ) * Complex.I * (Real.pi : ℂ) =
          (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

/-- **Proposition 8, Eq. (`eq:model2-ub`)**: Non-asymptotic upper bound on the Model 2 Fourier tail. -/
theorem model2_fourier_upper_bound {n w wr : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {A κ T : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hT : 0 < T) (hPW : 0 < PW n w wr)
    (hw_le : w ≤ n) (hwr_le : wr ≤ n) :
    let d : ℕ := min w wr
    let W : ℕ := w * wr
    let c : ZMod n → ℝ := fun j => Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))
    let ptilde : ZMod n → Fin (d + 1) → ℝ := fun j k =>
      hypProb n w wr k.val * (T * Real.exp (κ * c j)) ^ k.val / M_H n w wr (T * Real.exp (κ * c j))
    let S0 : ℝ := ∑ j : ZMod n, ∑ k : Fin d, ptilde j ⟨k.val, by omega⟩ * ptilde j ⟨k.val + 1, by omega⟩
    probModel2 n w wr f A ≤
      (Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) / besselI0 (κ * A)) *
      (Real.exp (-S0) * besselI0 S0 / PW n w wr) ^ 2 *
      (T⁻¹ ^ (2 * W)) *
      ∏ j : ZMod n, (M_H n w wr (T * Real.exp (κ * c j))) ^ 2 := by
  intro d W c ptilde S0
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_nn : ∀ k : ℕ, 0 ≤ hypProb n w wr k := fun k => by unfold hypProb; positivity
  have hp0_pos : 0 < hypProb n w wr 0 ∨ ∃ k : Fin (d + 1), 0 < hypProb n w wr k.val := by
    by_cases h0 : w ≤ n - wr
    · left
      unfold hypProb hypWeight
      have h1 : 0 < (n - wr).choose w := Nat.choose_pos h0
      have h2 : 0 < n.choose w := Nat.choose_pos hw_le
      simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
      positivity
    · right
      have h1 : w + wr - n ≤ d := by dsimp only [d]; omega
      refine ⟨⟨w + wr - n, by omega⟩, ?_⟩
      unfold hypProb hypWeight
      have hc1 : 0 < wr.choose (w + wr - n) := Nat.choose_pos (by omega)
      have hc2 : 0 < (n - wr).choose (w - (w + wr - n)) := Nat.choose_pos (by omega)
      have hc3 : 0 < n.choose w := Nat.choose_pos hw_le
      positivity
  have hMH_pos : ∀ z : ℝ, 0 < z → 0 < M_H n w wr z := by
    intro z hz
    unfold M_H
    rcases hp0_pos with h0 | ⟨k0, hk0⟩
    · exact Finset.sum_pos' (fun k _ => mul_nonneg (hp_nn k.val) (pow_nonneg hz.le _))
        ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, by simpa using h0⟩
    · exact Finset.sum_pos' (fun k _ => mul_nonneg (hp_nn k.val) (pow_nonneg hz.le _))
        ⟨k0, Finset.mem_univ _, mul_pos hk0 (pow_pos hz _)⟩
  have hptilde_nn : ∀ j k, 0 ≤ ptilde j k := fun j k => by
    dsimp only [ptilde]
    exact div_nonneg (mul_nonneg (hp_nn k.val) (pow_nonneg (by positivity) _))
      (hMH_pos _ (by positivity)).le
  have hptilde_sum : ∀ j : ZMod n, ∑ k : Fin (d + 1), ptilde j k = 1 := fun j => by
    dsimp only [ptilde]
    rw [← Finset.sum_div]
    exact div_self (hMH_pos _ (by positivity)).ne'
  -- Step 1: `I₀`-Markov + Tonelli (finite sum over `(v1, v2)` swapped with `∫_0^{2π}`)
  let V_W : Finset (ZMod n → Fin (d + 1)) :=
    Finset.univ.filter (fun v => (∑ j : ZMod n, (v j).val) = W)
  have hI0_pos : 0 < besselI0 (κ * A) := besselI0_pos _
  have hm2_nn : ∀ v, 0 ≤ m2Weight n w wr v := fun v =>
    Finset.prod_nonneg fun j _ => hp_nn _
  have hmarkov : probModel2 n w wr f A ≤
      (1 / (PW n w wr) ^ 2) * (1 / besselI0 (κ * A)) *
      (1 / (2 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ v ∈ V_W, m2Weight n w wr v *
          Real.exp (κ * ∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) ^ 2 := by
    have h1 : probModel2 n w wr f A ≤
        (1 / (PW n w wr) ^ 2) * (1 / besselI0 (κ * A)) *
        ∑ v1 ∈ V_W, ∑ v2 ∈ V_W,
          m2Weight n w wr v1 * m2Weight n w wr v2 * besselI0 (κ * ‖fourierModel2 n f v1 v2‖) := by
      unfold probModel2
      rw [mul_assoc (1 / (PW n w wr) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      have hfilter :
          (∑ v1 : ZMod n → Fin (d + 1), ∑ v2 : ZMod n → Fin (d + 1),
            if (∑ j, (v1 j).val) = W ∧ (∑ j, (v2 j).val) = W ∧ A ≤ ‖fourierModel2 n f v1 v2‖
            then m2Weight n w wr v1 * m2Weight n w wr v2 else 0) =
          ∑ v1 ∈ V_W, ∑ v2 ∈ V_W,
            if A ≤ ‖fourierModel2 n f v1 v2‖ then m2Weight n w wr v1 * m2Weight n w wr v2 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v1 _ => ?_
        by_cases hv1 : (∑ j, (v1 j).val) = W
        · simp only [hv1, true_and, ↓reduceIte]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v2 _ => ?_
          by_cases hv2 : (∑ j, (v2 j).val) = W <;> simp [hv2]
        · simp [hv1]
      rw [hfilter]
      refine Finset.sum_le_sum fun v1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v2 _ => ?_
      split_ifs with hge
      · have hmono := besselI0_mono (by positivity) (mul_le_mul_of_nonneg_left hge hκ.le)
        have hle1 : 1 ≤ (1 / besselI0 (κ * A)) * besselI0 (κ * ‖fourierModel2 n f v1 v2‖) := by
          rw [one_div_mul_eq_div, one_le_div hI0_pos]; exact hmono
        nlinarith [mul_nonneg (hm2_nn v1) (hm2_nn v2)]
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hm2_nn v1) (hm2_nn v2)) (besselI0_nonneg _))
    refine h1.trans (le_of_eq ?_)
    -- Replace `besselI0 (κ * ‖fourierModel2 n f v1 v2‖)` by its integral over `φ ∈ [0, 2π]`
    have hre_m2 : ∀ (v1 v2 : ZMod n → Fin (d + 1)) (φ : ℝ),
        (Complex.exp (-(φ : ℂ) * Complex.I) * fourierModel2 n f v1 v2).re =
        (∑ j : ZMod n, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) +
        (∑ j : ZMod n, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) := by
      intro v1 v2 φ
      unfold fourierModel2
      rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : Complex.exp (-(φ : ℂ) * Complex.I) * (((v1 j).val + (v2 j).val : ℂ) * zeta n ^ (f * j).val) =
          Complex.ofReal (((v1 j).val : ℝ) + ((v2 j).val : ℝ)) *
          Complex.exp (Complex.ofReal (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ) * Complex.I) := by
        rw [zeta_pow_eq_exp, mul_left_comm, ← Complex.exp_add]
        congr 1
        · push_cast; rfl
        · congr 1; push_cast; ring
      rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      ring
    simp_rw [← besselI0_complex_norm, hre_m2, mul_add, Real.exp_add]
    have hint_term : ∀ v1 v2,
        IntervalIntegrable (fun φ => m2Weight n w wr v1 * m2Weight n w wr v2 *
          (Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
           Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))))
          volume 0 (2 * Real.pi) := fun v1 v2 => by
      have hc : ∀ v : ZMod n → Fin (d + 1), Continuous (fun φ : ℝ =>
          Real.exp (κ * ∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) := fun v => by
        fun_prop
      exact (continuous_const.mul ((hc v1).mul (hc v2))).intervalIntegrable _ _
    have hswap :
        (∑ v1 ∈ V_W, ∑ v2 ∈ V_W, m2Weight n w wr v1 * m2Weight n w wr v2 *
          ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
            Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)))) =
        (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑ v ∈ V_W, m2Weight n w wr v *
            Real.exp (κ * ∑ j, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) ^ 2 := by
      have hpull : ∀ v1 v2,
          m2Weight n w wr v1 * m2Weight n w wr v2 *
            ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
              Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) =
          (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            m2Weight n w wr v1 * m2Weight n w wr v2 *
              (Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
               Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) := fun v1 v2 => by
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      congr 1
      have hinner_sum : ∀ v1 ∈ V_W,
          (∑ v2 ∈ V_W, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            m2Weight n w wr v1 * m2Weight n w wr v2 *
              (Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
               Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)))) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ v2 ∈ V_W,
            m2Weight n w wr v1 * m2Weight n w wr v2 *
              (Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
               Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))) :=
        fun v1 _ => (intervalIntegral_finset_sum fun v2 _ => hint_term v1 v2).symm
      rw [Finset.sum_congr rfl hinner_sum,
        ← intervalIntegral_finset_sum fun v1 _ =>
          (by fun_prop : Continuous fun φ => ∑ v2 ∈ V_W,
            m2Weight n w wr v1 * m2Weight n w wr v2 *
              (Real.exp (κ * ∑ j, ((v1 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)) *
               Real.exp (κ * ∑ j, ((v2 j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ)))).intervalIntegrable _ _]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v1 _ => ?_
      rw [Finset.mul_sum V_W]
      refine Finset.sum_congr rfl fun v2 _ => by ring
    rw [hswap]; ring
  -- Step 2: Phase elimination (`(2π/n)`-periodicity + Lipschitz `|cos(θ-φ) - cos θ| ≤ |φ| ≤ π/n`)
  let G : ℝ → ℝ := fun φ =>
    ∑ v ∈ V_W, m2Weight n w wr v *
      Real.exp (κ * ∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - φ))
  have hG_nn : ∀ φ, 0 ≤ G φ := fun φ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hm2_nn v) (Real.exp_pos _).le
  have hG_cont : Continuous G := by
    dsimp only [G]; fun_prop
  have hG_shift : ∀ (ℓ : ℤ) (φ : ℝ), G (φ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ)) = G φ := by
    intro ℓ φ
    let shift : ZMod n := -(f⁻¹ * (ℓ : ZMod n))
    let perm : (ZMod n → Fin (d + 1)) ≃ (ZMod n → Fin (d + 1)) :=
      Equiv.arrowCongr (Equiv.addRight shift) (Equiv.refl _)
    have hperm_V : ∀ v, perm v ∈ V_W ↔ v ∈ V_W := by
      intro v
      simp only [V_W, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : (∑ j : ZMod n, (perm v j).val) = ∑ j : ZMod n, (v j).val :=
        Fintype.sum_equiv (Equiv.addRight (-shift)) _ _ (fun j => by simp [perm, Equiv.arrowCongr])
      rw [hsum]
    have hperm_m2 : ∀ v, m2Weight n w wr (perm v) = m2Weight n w wr v := by
      intro v
      unfold m2Weight
      exact Fintype.prod_equiv (Equiv.addRight (-shift)) _ _ (fun j => by simp [perm, Equiv.arrowCongr])
    have hcos_shift : ∀ j : ZMod n,
        Real.cos (2 * Real.pi * ((f * (j + shift)).val : ℝ) / (n : ℝ) - φ) =
        Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - (φ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ))) := by
      intro j
      have hfz : f * (j + shift) = f * j - (ℓ : ZMod n) := by
        dsimp only [shift]
        rw [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hf, one_mul, sub_eq_add_neg]
      rw [hfz]
      have hdvd : (n : ℤ) ∣ (((f * j - (ℓ : ZMod n)).val : ℤ) - ((f * j).val : ℤ) + ℓ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      obtain ⟨q, hq⟩ := hdvd
      have harg : (2 * Real.pi * ((f * j - (ℓ : ZMod n)).val : ℝ) / (n : ℝ) - φ) =
          (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - (φ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ))) + (q : ℝ) * (2 * Real.pi) := by
        have hqR : ((f * j - (ℓ : ZMod n)).val : ℝ) - ((f * j).val : ℝ) + (ℓ : ℝ) = (n : ℝ) * (q : ℝ) := by
          exact_mod_cast hq
        field_simp [hnR.ne']
        nlinarith [hqR, Real.pi_pos]
      rw [harg]
      simpa [mul_comm] using Real.cos_add_int_mul_two_pi
        (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - (φ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ))) q
    dsimp only [G]
    refine Finset.sum_bij (fun v _ => perm v)
      (fun v hv => (hperm_V v).mpr hv)
      (fun v1 _ v2 _ h => perm.injective h)
      (fun v hv => ⟨perm.symm v, (hperm_V (perm.symm v)).mp (by simpa using hv), by simp⟩)
      (fun v _ => ?_)
    rw [hperm_m2]
    congr 1; congr 1; congr 1
    refine Fintype.sum_equiv (Equiv.addRight shift) _ _ fun j => ?_
    change ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - (φ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ))) =
      ((v ((j + shift) + -shift)).val : ℝ) *
        Real.cos (2 * Real.pi * ((f * (j + shift)).val : ℝ) / (n : ℝ) - φ)
    rw [add_neg_cancel_right, hcos_shift]
  have hG_bound : ∀ φ : ℝ, G φ ≤ Real.exp (κ * Real.pi * (W : ℝ) / (n : ℝ)) * G 0 := by
    intro φ
    let ℓ : ℤ := ⌊φ * (n : ℝ) / (2 * Real.pi) + 1 / 2⌋
    let ψ : ℝ := φ - 2 * Real.pi * (ℓ : ℝ) / (n : ℝ)
    have hφ_eq : φ = ψ + 2 * Real.pi * (ℓ : ℝ) / (n : ℝ) := by dsimp only [ψ]; ring
    have hψ_abs : |ψ| ≤ Real.pi / (n : ℝ) := by
      have h1 := Int.floor_le (φ * (n : ℝ) / (2 * Real.pi) + 1 / 2)
      have h2 := Int.lt_floor_add_one (φ * (n : ℝ) / (2 * Real.pi) + 1 / 2)
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hlin : (φ * (n : ℝ) / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = φ * (n : ℝ) + Real.pi := by
        field_simp [Real.pi_pos.ne']
      have hmul1 : (ℓ : ℝ) * (2 * Real.pi) ≤ φ * (n : ℝ) + Real.pi := by
        linarith [mul_le_mul_of_nonneg_right h1 h2pi.le, hlin]
      have hmul2 : φ * (n : ℝ) + Real.pi ≤ ((ℓ : ℝ) + 1) * (2 * Real.pi) := by
        linarith [mul_le_mul_of_nonneg_right h2.le h2pi.le, hlin]
      have hψn : ψ * (n : ℝ) = φ * (n : ℝ) - 2 * Real.pi * (ℓ : ℝ) := by
        dsimp only [ψ]; field_simp [hnR.ne']
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ hnR]; linarith
      · rw [le_div_iff₀ hnR]; linarith
    rw [hφ_eq, hG_shift ℓ ψ]
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvW : (∑ j : ZMod n, ((v j).val : ℝ)) = (W : ℝ) := by
      have h := (Finset.mem_filter.mp hv).2
      exact_mod_cast h
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hm2_nn v)
    have hcos_lip : ∀ j : ZMod n,
        Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - ψ) ≤
        Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - 0) + Real.pi / (n : ℝ) := by
      intro j
      have hlip := Real.lipschitzWith_cos.dist_le_mul
        (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - ψ)
        (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_cancel_left, abs_neg] at hlip
      simp only [sub_zero]
      linarith [(abs_le.mp hlip).2, hψ_abs]
    have hsum_le :
        (∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - ψ)) ≤
        (∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - 0)) +
          (W : ℝ) * (Real.pi / (n : ℝ)) := by
      calc
        _ ≤ ∑ j : ZMod n, ((v j).val : ℝ) * (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - 0) + Real.pi / (n : ℝ)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcos_lip j) (Nat.cast_nonneg _)
        _ = (∑ j : ZMod n, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ) - 0)) +
            (∑ j : ZMod n, ((v j).val : ℝ)) * (Real.pi / (n : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = _ := by rw [hvW]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hκ.le
    linarith [show κ * ((W : ℝ) * (Real.pi / (n : ℝ))) = κ * Real.pi * (W : ℝ) / (n : ℝ) by ring]
  have hint_G_le : (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (G φ) ^ 2 ≤
      Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) * (G 0) ^ 2 := by
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), (G φ) ^ 2) ≤
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), (Real.exp (κ * Real.pi * (W : ℝ) / (n : ℝ)) * G 0) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((hG_cont.pow 2).intervalIntegrable _ _) intervalIntegrable_const fun φ _ => ?_
      exact pow_le_pow_left₀ (hG_nn φ) (hG_bound φ) 2
    calc
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (G φ) ^ 2
          ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (Real.exp (κ * Real.pi * (W : ℝ) / (n : ℝ)) * G 0) ^ 2) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
            simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      _ = Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) * (G 0) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            have hexp2 : Real.exp ((2 : ℕ) * (κ * Real.pi * (W : ℝ) / (n : ℝ))) =
                Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) := by
              congr 1; push_cast; ring
            rw [hexp2]
            field_simp [Real.pi_pos.ne']
  -- Step 3: Exact bivariate tilt identity (`eq:m2-tilt-id`) for `G 0`
  let P_tilde_W : ℝ := ∑ v ∈ V_W, ∏ j : ZMod n, ptilde j (v j)
  have hG0_eq : G 0 = T⁻¹ ^ W * (∏ j : ZMod n, M_H n w wr (T * Real.exp (κ * c j))) * P_tilde_W := by
    dsimp only [G, P_tilde_W]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvW : (∑ j : ZMod n, (v j).val) = W := (Finset.mem_filter.mp hv).2
    have hprod_ptilde :
        (∏ j : ZMod n, M_H n w wr (T * Real.exp (κ * c j))) * (∏ j : ZMod n, ptilde j (v j)) =
        m2Weight n w wr v * T ^ W * Real.exp (κ * ∑ j : ZMod n, ((v j).val : ℝ) * c j) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ j : ZMod n,
          M_H n w wr (T * Real.exp (κ * c j)) * ptilde j (v j) =
          hypProb n w wr (v j).val * T ^ (v j).val * Real.exp (κ * ((v j).val : ℝ) * c j) := by
        intro j
        dsimp only [ptilde]
        rw [mul_div_cancel₀ _ (hMH_pos _ (by positivity)).ne', mul_pow, ← Real.exp_nat_mul]
        ring_nf
      simp_rw [hterm, Finset.prod_mul_distrib]
      unfold m2Weight
      congr 1
      · congr 1
        rw [Finset.prod_pow_eq_pow_sum, hvW]
      · rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hTw : T⁻¹ ^ W * T ^ W = 1 := by rw [← mul_pow, inv_mul_cancel₀ hT.ne', one_pow]
    rw [mul_assoc (T⁻¹ ^ W), hprod_ptilde]
    simp only [sub_zero, c]
    calc
      m2Weight n w wr v * Real.exp (κ * ∑ j, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))
          = (T⁻¹ ^ W * T ^ W) * (m2Weight n w wr v *
              Real.exp (κ * ∑ j, ((v j).val : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) := by
            rw [hTw, one_mul]
      _ = _ := by ring
  -- Step 4: Fourier inversion + characteristic-function bound `P_tilde_W ≤ exp(-S0) * I₀(S0)`
  have hPtilde_le : P_tilde_W ≤ Real.exp (-S0) * besselI0 S0 := by
    -- Express `P_tilde_W` via Fourier inversion
    let φ_j : ZMod n → ℝ → ℂ := fun j θ =>
      ∑ k : Fin (d + 1), (ptilde j k : ℂ) * Complex.exp ((k.val : ℂ) * Complex.I * (θ : ℂ))
    have hfourier : (P_tilde_W : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ := by
      have hexp_prod : ∀ θ : ℝ,
          Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ =
          ∑ v : ZMod n → Fin (d + 1),
            (∏ j : ZMod n, (ptilde j (v j) : ℂ)) *
            Complex.exp ((((∑ j : ZMod n, (v j).val : ℤ) - (W : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
        intro θ
        dsimp only [φ_j]
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
        have hsum_exp : (∑ j : ZMod n, ((v j).val : ℂ) * Complex.I * (θ : ℂ)) =
            ((∑ j : ZMod n, (v j).val : ℕ) : ℂ) * Complex.I * (θ : ℂ) := by
          rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
        rw [hsum_exp, mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hexp_prod]
      have hint_v : ∀ v : ZMod n → Fin (d + 1),
          IntervalIntegrable (fun θ : ℝ => (∏ j : ZMod n, (ptilde j (v j) : ℂ)) *
            Complex.exp ((((∑ j : ZMod n, (v j).val : ℤ) - (W : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
            volume (-Real.pi) Real.pi := fun v =>
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      rw [intervalIntegral_finset_sum fun v _ => hint_v v, Finset.mul_sum]
      have hterm_v : ∀ v : ZMod n → Fin (d + 1),
          (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
            (∏ j : ZMod n, (ptilde j (v j) : ℂ)) *
            Complex.exp ((((∑ j : ZMod n, (v j).val : ℤ) - (W : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
          if (∑ j : ZMod n, (v j).val) = W then ∏ j : ZMod n, (ptilde j (v j) : ℂ) else 0 := by
        intro v
        rw [intervalIntegral.integral_const_mul, mul_left_comm, complex_exp_orthog]
        have hiff : ((∑ j : ZMod n, (v j).val : ℤ) - (W : ℤ)) = 0 ↔ (∑ j : ZMod n, (v j).val) = W := by
          rw [sub_eq_zero, ← Nat.cast_sum]
          exact Int.ofNat_inj
        simp [hiff]
      simp_rw [hterm_v, ← Finset.sum_filter]
      dsimp only [P_tilde_W, V_W]
      push_cast; rfl
    -- Characteristic-function norm bound `‖φ_j j θ‖ ≤ exp(-s_j * (1 - cos θ))`
    let sj : ZMod n → ℝ := fun j =>
      ∑ k : Fin d, ptilde j ⟨k.val, by omega⟩ * ptilde j ⟨k.val + 1, by omega⟩
    have hcf_bound : ∀ (j : ZMod n) (θ : ℝ), ‖φ_j j θ‖ ≤ Real.exp (-sj j * (1 - Real.cos θ)) := by
      intro j θ
      have hsq : ‖φ_j j θ‖ ^ 2 =
          ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ptilde j a * ptilde j b * Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ) := by
        have hre_eq : (Complex.normSq (φ_j j θ) : ℝ) = (φ_j j θ * starRingEnd ℂ (φ_j j θ)).re := by
          rw [Complex.mul_conj, Complex.ofReal_re]
        rw [← Complex.normSq_eq_norm_sq, hre_eq]
        dsimp only [φ_j]
        rw [map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
          Complex.conj_natCast, Complex.conj_I, Complex.conj_ofReal]
        have hprod : ((ptilde j a : ℂ) * Complex.exp ((a.val : ℂ) * Complex.I * (θ : ℂ))) *
            ((ptilde j b : ℂ) * Complex.exp ((b.val : ℂ) * -Complex.I * (θ : ℂ))) =
            ((ptilde j a * ptilde j b : ℝ) : ℂ) *
            Complex.exp (((((a.val : ℝ) - (b.val : ℝ)) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast
          calc
            _ = (ptilde j a : ℂ) * (ptilde j b : ℂ) *
                (Complex.exp ((a.val : ℂ) * Complex.I * (θ : ℂ)) * Complex.exp ((b.val : ℂ) * -Complex.I * (θ : ℂ))) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; ring
        rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have h1_eq : (1 : ℝ) = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), ptilde j a * ptilde j b := by
        have h := hptilde_sum j
        calc
          (1 : ℝ) = (∑ a : Fin (d + 1), ptilde j a) * (∑ b : Fin (d + 1), ptilde j b) := by rw [h, one_mul]
          _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      have hsub : 1 - ‖φ_j j θ‖ ^ 2 =
          ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            ptilde j a * ptilde j b * (1 - Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ)) := by
        conv_lhs => rw [h1_eq, hsq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      -- Drop all terms except `b = a + 1` and `a = b + 1`
      have hge_2s : 2 * sj j * (1 - Real.cos θ) ≤ 1 - ‖φ_j j θ‖ ^ 2 := by
        rw [hsub]
        have hterm_nn : ∀ a b : Fin (d + 1),
            0 ≤ ptilde j a * ptilde j b * (1 - Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ)) := fun a b =>
          mul_nonneg (mul_nonneg (hptilde_nn j a) (hptilde_nn j b)) (sub_nonneg.mpr (Real.cos_le_one _))
        have hkeep : ∀ a : Fin (d + 1),
            (if ha : a.val < d then ptilde j a * ptilde j ⟨a.val + 1, by omega⟩ * (1 - Real.cos θ) else 0) +
            (if ha0 : 0 < a.val then ptilde j a * ptilde j ⟨a.val - 1, by omega⟩ * (1 - Real.cos θ) else 0) ≤
            ∑ b : Fin (d + 1), ptilde j a * ptilde j b * (1 - Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ)) := by
          intro a
          let T : Finset (Fin (d + 1)) :=
            (if ha : a.val < d then {⟨a.val + 1, by omega⟩} else ∅) ∪
            (if ha0 : 0 < a.val then {⟨a.val - 1, by omega⟩} else ∅)
          have hdisj : Disjoint
              (if ha : a.val < d then ({⟨a.val + 1, by omega⟩} : Finset (Fin (d + 1))) else ∅)
              (if ha0 : 0 < a.val then ({⟨a.val - 1, by omega⟩} : Finset (Fin (d + 1))) else ∅) := by
            split_ifs with h1 h2
            · rw [Finset.disjoint_singleton]
              intro heq
              simp only [Fin.mk.injEq] at heq
              omega
            · exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _
          have hsub_le : (∑ b ∈ T, ptilde j a * ptilde j b * (1 - Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ))) ≤
              ∑ b : Fin (d + 1), ptilde j a * ptilde j b * (1 - Real.cos (((a.val : ℝ) - (b.val : ℝ)) * θ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun b => hterm_nn a b
          refine le_trans (le_of_eq ?_) hsub_le
          dsimp only [T]
          rw [Finset.sum_union hdisj]
          congr 1
          · split_ifs with ha
            · simp only [Finset.sum_singleton]
              have hdiff : ((a.val : ℝ) - ((a.val + 1 : ℕ) : ℝ)) * θ = -θ := by push_cast; ring
              rw [hdiff, Real.cos_neg]
            · simp
          · split_ifs with ha0
            · simp only [Finset.sum_singleton]
              have hdiff : ((a.val : ℝ) - ((a.val - 1 : ℕ) : ℝ)) * θ = θ := by
                rw [Nat.cast_sub ha0, Nat.cast_one]; ring
              rw [hdiff]
            · simp
        have hsum_k :
            (∑ a : Fin (d + 1),
              ((if ha : a.val < d then ptilde j a * ptilde j ⟨a.val + 1, by omega⟩ * (1 - Real.cos θ) else 0) +
               (if ha0 : 0 < a.val then ptilde j a * ptilde j ⟨a.val - 1, by omega⟩ * (1 - Real.cos θ) else 0))) =
            2 * sj j * (1 - Real.cos θ) := by
          rw [Finset.sum_add_distrib]
          have h1 : (∑ a : Fin (d + 1), if ha : a.val < d then ptilde j a * ptilde j ⟨a.val + 1, by omega⟩ * (1 - Real.cos θ) else 0) =
              sj j * (1 - Real.cos θ) := by
            rw [Fin.sum_univ_castSucc]
            have hlast : ¬ (Fin.last d).val < d := by simp
            simp only [hlast, ↓reduceDIte, add_zero]
            dsimp only [sj]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by
              simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
              rfl
          have h2 : (∑ a : Fin (d + 1), if ha0 : 0 < a.val then ptilde j a * ptilde j ⟨a.val - 1, by omega⟩ * (1 - Real.cos θ) else 0) =
              sj j * (1 - Real.cos θ) := by
            rw [Fin.sum_univ_succ]
            have hzero : ¬ 0 < (0 : Fin (d + 1)).val := by simp
            simp only [hzero, ↓reduceDIte, zero_add]
            dsimp only [sj]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by
              have hsucc : (⟨k.val + 1, by omega⟩ : Fin (d + 1)) = k.succ := rfl
              simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hsucc]
              ring
          rw [h1, h2]; ring
        rw [← hsum_k]
        exact Finset.sum_le_sum fun a _ => hkeep a
      have hle_exp : ‖φ_j j θ‖ ^ 2 ≤ Real.exp (-2 * sj j * (1 - Real.cos θ)) := by
        have h1 : ‖φ_j j θ‖ ^ 2 ≤ 1 - 2 * sj j * (1 - Real.cos θ) := by linarith
        have h2 := Real.add_one_le_exp (-2 * sj j * (1 - Real.cos θ))
        linarith
      have hsq_exp : Real.exp (-sj j * (1 - Real.cos θ)) ^ 2 = Real.exp (-2 * sj j * (1 - Real.cos θ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [norm_nonneg (φ_j j θ), Real.exp_pos (-sj j * (1 - Real.cos θ))]
    -- Take norm of the Fourier integral and bound by `exp(-S0) * I₀(S0)`
    have hP_nn : 0 ≤ P_tilde_W :=
      Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun j _ => hptilde_nn j (v j)
    have hnorm_P : P_tilde_W = ‖(P_tilde_W : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP_nn]
    rw [hnorm_P, hfourier, norm_mul, norm_div, norm_one,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    have hnorm_int :
        ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (-S0 * (1 - Real.cos θ)) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -Real.pi) (b := Real.pi)
        (f := fun θ : ℝ => Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ)
        (by linarith [Real.pi_pos])
      refine h1.trans ?_
      have hcont_l : Continuous (fun θ : ℝ => ‖Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ‖) := by
        dsimp only [φ_j]; fun_prop
      have hcont_r : Continuous (fun θ : ℝ => Real.exp (-S0 * (1 - Real.cos θ))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub Real.continuous_cos))
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_l.intervalIntegrable _ _) (hcont_r.intervalIntegrable _ _) fun θ _ => ?_
      rw [norm_mul, show (-(W : ℂ) * Complex.I * (θ : ℂ)) = ((-(W : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
      calc
        ∏ j : ZMod n, ‖φ_j j θ‖ ≤ ∏ j : ZMod n, Real.exp (-sj j * (1 - Real.cos θ)) := by
          gcongr with j _
          exact hcf_bound j θ
        _ = Real.exp (∑ j : ZMod n, -sj j * (1 - Real.cos θ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-S0 * (1 - Real.cos θ)) := by
          congr 1
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    have hbessel_symm : (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.exp (-S0 * (1 - Real.cos θ)) =
        Real.exp (-S0) * besselI0 S0 := by
      have hrew : ∀ θ : ℝ, Real.exp (-S0 * (1 - Real.cos θ)) = Real.exp (-S0) * Real.exp (S0 * Real.cos θ) := fun θ => by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      have hper : Function.Periodic (fun θ : ℝ => Real.exp (S0 * Real.cos θ)) (2 * Real.pi) := fun θ => by
        simp [Real.cos_add_two_pi]
      have hper_eq := Function.Periodic.intervalIntegral_add_eq hper (-Real.pi) 0
      have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
      rw [h1, h2] at hper_eq
      rw [hper_eq, ← mul_left_comm, besselI0_eq_two_pi]
    calc
      1 / (2 * Real.pi) * ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(W : ℂ) * Complex.I * (θ : ℂ)) * ∏ j : ZMod n, φ_j j θ‖
          ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.exp (-S0 * (1 - Real.cos θ)) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = Real.exp (-S0) * besselI0 S0 := hbessel_symm
  -- Combine Steps 1–4
  have hP_nn : 0 ≤ P_tilde_W :=
    Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun j _ => hptilde_nn j (v j)
  have hG0_le : (G 0) ^ 2 ≤
      (T⁻¹ ^ (2 * W)) * (∏ j : ZMod n, (M_H n w wr (T * Real.exp (κ * c j))) ^ 2) *
      (Real.exp (-S0) * besselI0 S0) ^ 2 := by
    rw [hG0_eq, mul_pow, mul_pow, ← pow_mul, mul_comm W 2, Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP_nn hPtilde_le 2) ?_
    exact mul_nonneg (by positivity) (sq_nonneg _)
  calc
    probModel2 n w wr f A
        ≤ (1 / (PW n w wr) ^ 2) * (1 / besselI0 (κ * A)) *
          ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), (G φ) ^ 2) := by
            have := hmarkov; linarith
    _ ≤ (1 / (PW n w wr) ^ 2) * (1 / besselI0 (κ * A)) *
        (Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) * (G 0) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_G_le (by positivity)
    _ ≤ (1 / (PW n w wr) ^ 2) * (1 / besselI0 (κ * A)) *
        (Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) *
          ((T⁻¹ ^ (2 * W)) * (∏ j : ZMod n, (M_H n w wr (T * Real.exp (κ * c j))) ^ 2) *
           (Real.exp (-S0) * besselI0 S0) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG0_le (Real.exp_pos _).le) (by positivity)
    _ = (Real.exp (2 * κ * Real.pi * (W : ℝ) / (n : ℝ)) / besselI0 (κ * A)) *
        (Real.exp (-S0) * besselI0 S0 / PW n w wr) ^ 2 *
        (T⁻¹ ^ (2 * W)) *
        ∏ j : ZMod n, (M_H n w wr (T * Real.exp (κ * c j))) ^ 2 := by
          rw [div_pow]; ring

private lemma choose_disjoint (n a b : ℕ) :
    n.choose a * (n - a).choose b = n.choose b * (n - b).choose a := by
  calc
    _ = n.choose (a + b) * (a + b).choose a := by
      rw [Nat.choose_mul (Nat.le_add_right a b), Nat.add_sub_cancel_left]
    _ = n.choose (a + b) * (a + b).choose b := by rw [Nat.choose_symm_add]
    _ = _ := by rw [Nat.choose_mul (Nat.le_add_left b a), Nat.add_sub_cancel]

/-- Symmetry of the hypergeometric marginal matching the paper's formula. -/
theorem hypProb_symm {n w v j : ℕ} (hw : w ≤ n) (hv : v ≤ n) (hj : j ≤ min w v) :
    hypProb n w v j =
      ((w.choose j * (n - w).choose (v - j) : ℕ) : ℝ) / (n.choose v : ℝ) := by
  have hwj := (le_min_iff.mp hj).1
  have hvj := (le_min_iff.mp hj).2
  have h := choose_disjoint (n - j) (v - j) (w - j)
  rw [show n - j - (v - j) = n - v by omega, show n - j - (w - j) = n - w by omega] at h
  unfold hypProb hypWeight
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hv).ne')]
  norm_cast
  calc
    _ = n.choose v * v.choose j * (n - v).choose (w - j) := by ac_rfl
    _ = n.choose w * w.choose j * (n - w).choose (v - j) := by
      rw [Nat.choose_mul hvj, Nat.choose_mul hwj, mul_assoc, h, ← mul_assoc]
    _ = _ := by ac_rfl

/-- Section B.4: the Model 2 conditioning probability `PW n w v` is strictly positive
for all valid weights `w ≤ n`, `v ≤ n` (`n ≠ 0`). -/
theorem PW_pos {n w v : ℕ} [NeZero n] (hw : w ≤ n) (hv : v ≤ n) :
    0 < PW n w v := by
  have hn := NeZero.pos n
  let b := w * v / n
  let d := w * v % n
  have htotal : n * b + d = w * v := Nat.div_add_mod _ _
  have hmax : w * v ≤ n * min w v := by
    rcases le_total w v with h | h
    · rw [min_eq_left h, Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ hv
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right _ hw
  have hmin : w - (n - v) ≤ b := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    by_cases hwv : w ≤ n - v
    · simp [Nat.sub_eq_zero_of_le hwv]
    have ha : (w - (n - v)) * n + (n - v) * n = w * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : n - v ≤ w)]
    have hb : w * v + w * (n - v) = w * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hv]
    have hc : w * (n - v) ≤ (n - v) * n := by
      rw [Nat.mul_comm (n - v)]; exact Nat.mul_le_mul_right _ hw
    omega
  obtain ⟨s, hs⟩ : (R_w n d).Nonempty := by
    rw [← Finset.card_pos, R_w_card]
    exact Nat.choose_pos (Nat.mod_lt _ hn).le
  have hc : s.card = d := (Finset.mem_powersetCard.mp hs).2
  let k := fun j : ZMod n => b + (if j ∈ s then 1 else 0)
  have hk : ∀ j, k j ≤ min w v := by
    intro j
    by_cases hj : j ∈ s
    · simp only [k, hj, ↓reduceIte]
      have hpos : 0 < d := hc ▸ Finset.card_pos.mpr ⟨j, hj⟩
      by_contra! h
      have hle : n * min w v ≤ n * b := Nat.mul_le_mul_left _ (by omega)
      omega
    · simp only [k, hj, ↓reduceIte, Nat.add_zero]
      by_contra! h
      have hmul := Nat.mul_lt_mul_of_pos_left h hn
      omega
  let a := fun j => (⟨k j, Nat.lt_succ_of_le (hk j)⟩ : Fin (min w v + 1))
  have ha : (∑ j : ZMod n, (a j).val) = w * v := by
    simpa [a, k, Finset.sum_add_distrib, ZMod.card, hc] using htotal
  unfold PW
  refine Finset.sum_pos' (fun u _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact Finset.prod_nonneg fun _ _ => by unfold hypProb; positivity
    · exact le_rfl
  · rw [ite_eq_left ha]
    refine Finset.prod_pos fun j _ => ?_
    have h₁ : k j ≤ v := le_trans (hk j) (min_le_right _ _)
    have h₂ : w - k j ≤ n - v := by
      have hkj : b ≤ k j := Nat.le_add_right _ _
      omega
    exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos h₁) (Nat.choose_pos h₂)))
      (Nat.cast_pos.mpr (Nat.choose_pos hw))

end FourierBounds
