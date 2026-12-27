module

public import FourierBounds.PhaseShift
public import FourierBounds.QuantizedTilt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Lemma 2: Smoothed Abel Inversion with Discrete-Angle Error (`lem:abel-inversion`)

Defines the bounded unimodal Abel kernel `abelKernel` (`eq:abel-kernel`), its peak
`abelMax` (`eq:abel-max`), and its continuous circular average `abelRamp` (`eq:abel-cont-avg`).
Proves Parts (1)–(3) of Lemma 2, yielding `abel_upper_bound` (`eq:abel-ub`),
`abel_lower_bound` (`eq:abel-lb`), and the combined quantized envelope corollary.
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset MeasureTheory Set

/-- Smoothed Abel kernel `Φ_{r,δ}(y)` (`eq:abel-kernel`). -/
def abelKernel (r δ y : ℝ) : ℝ :=
  if y ≤ r - δ then 0
  else (2 * y / δ) * (Real.arcsin (min r y / y) - Real.arcsin ((r - δ) / y))

/-- Peak value `M_{r,δ} = (2r / δ) arccos((r - δ) / r)` (`eq:abel-max`). -/
def abelMax (r δ : ℝ) : ℝ :=
  (2 * r / δ) * Real.arccos ((r - δ) / r)

/-- Continuous circular average ramp `Λ_{r,δ}(r₀)` (`eq:abel-cont-avg`). -/
def abelRamp (r δ r₀ : ℝ) : ℝ :=
  if r₀ ≤ r - δ then 0
  else if r₀ ≤ r then (r₀ - (r - δ)) / δ
  else 1

/-! ### Part 1: Continuity, integral representation, unimodality, and peak value -/

lemma abelKernel_of_le {r δ y : ℝ} (hy : y ≤ r - δ) : abelKernel r δ y = 0 := by
  simp [abelKernel, hy]

lemma abelKernel_nonneg {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (y : ℝ) :
    0 ≤ abelKernel r δ y := by
  unfold abelKernel
  split_ifs with hy
  · exact le_rfl
  · push Not at hy
    have hy_pos : 0 < y := by linarith
    have h1 : (r - δ) / y ≤ min r y / y :=
      div_le_div_of_nonneg_right (le_min (by linarith) hy.le) hy_pos.le
    have h2 : 0 ≤ Real.arcsin (min r y / y) - Real.arcsin ((r - δ) / y) :=
      sub_nonneg.mpr (Real.arcsin_le_arcsin h1)
    exact mul_nonneg (by positivity) h2

lemma abelKernel_eq_arccos {r δ y : ℝ} (hδr : δ < r) (hy1 : r - δ < y) (hy2 : y ≤ r) :
    abelKernel r δ y = (2 * y / δ) * Real.arccos ((r - δ) / y) := by
  have hy_pos : 0 < y := by linarith
  unfold abelKernel
  simp only [not_le.mpr hy1, ↓reduceIte, min_eq_right hy2, div_self hy_pos.ne', Real.arcsin_one,
    Real.arccos_eq_pi_div_two_sub_arcsin]

lemma abelKernel_at_r {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    abelKernel r δ r = abelMax r δ := by
  rw [abelKernel_eq_arccos hδr (by linarith) le_rfl, abelMax]

lemma abelMax_pos {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) : 0 < abelMax r δ := by
  unfold abelMax
  have hr : 0 < r := by linarith
  have hlt : (r - δ) / r < 1 := by rw [div_lt_one hr]; linarith
  have harc : 0 < Real.arccos ((r - δ) / r) := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by rw [le_div_iff₀ hr]; linarith) hlt le_rfl
  positivity

lemma abelKernel_continuous {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    Continuous (abelKernel r δ) := by
  rw [← continuousOn_univ]
  have hunion : (Set.univ : Set ℝ) = Iic (r - δ) ∪ Ici (r - δ) := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ici, true_iff]; exact le_total x (r - δ)
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
  · exact (continuousOn_const (c := (0 : ℝ))).congr (fun y hy => abelKernel_of_le hy)
  · have hpos : ∀ y ∈ Ici (r - δ), y ≠ 0 := fun y hy => by
      have : 0 < r - δ := by linarith
      linarith [mem_Ici.mp hy]
    have hcont_rhs : ContinuousOn
        (fun y => (2 * y / δ) * (Real.arcsin (min r y / y) - Real.arcsin ((r - δ) / y)))
        (Ici (r - δ)) := by
      refine ContinuousOn.mul ?_ (ContinuousOn.sub ?_ ?_)
      · exact ((continuousOn_const.mul continuousOn_id).div_const δ)
      · exact Real.continuous_arcsin.comp_continuousOn
          (((continuous_const.min continuous_id).continuousOn).div continuousOn_id hpos)
      · exact Real.continuous_arcsin.comp_continuousOn
          (continuousOn_const.div continuousOn_id hpos)
    refine hcont_rhs.congr fun y hy => ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
    · have hmin : min r (r - δ) = r - δ := min_eq_right (by linarith)
      dsimp only
      rw [abelKernel_of_le le_rfl, hmin, sub_self, mul_zero]
    · simp [abelKernel, not_le.mpr hlt]

/-- Integral representation (`eq:abel-int-rep`): for `0 < δ < r` and `y > r - δ`,
`Φ_{r,δ}(y) = (2/δ) ∫_{r-δ}^{min(r,y)} y / √(y² - s²) ds`, and the integrand is integrable. -/
lemma abelKernel_eq_integral {r δ y : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hy : r - δ < y) :
    abelKernel r δ y = (2 / δ) * ∫ s in (r - δ)..(min r y), y / Real.sqrt (y ^ 2 - s ^ 2) ∧
    IntervalIntegrable (fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) volume (r - δ) (min r y) := by
  have hy_pos : 0 < y := by linarith
  set u₀ : ℝ := Real.arcsin ((r - δ) / y)
  set u₁ : ℝ := Real.arcsin (min r y / y)
  have h1 : (r - δ) / y ≤ min r y / y :=
    div_le_div_of_nonneg_right (le_min (by linarith) hy.le) hy_pos.le
  have h0_lt : 0 < (r - δ) / y := div_pos (by linarith) hy_pos
  have h1_le : min r y / y ≤ 1 := by rw [div_le_one hy_pos]; exact min_le_right r y
  have hu0_pos : 0 < u₀ := Real.arcsin_pos.mpr h0_lt
  have hu_le : u₀ ≤ u₁ := Real.arcsin_le_arcsin h1
  have hu1_le : u₁ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hf_cont : ContinuousOn (fun u => y * Real.sin u) (uIcc u₀ u₁) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hf_deriv : ∀ u ∈ Ioo (min u₀ u₁) (max u₀ u₁),
      HasDerivAt (fun u => y * Real.sin u) (y * Real.cos u) u := fun u _ => by
    simpa using (Real.hasDerivAt_sin u).const_mul y
  have hf_nonneg : ∀ u ∈ Ioo (min u₀ u₁) (max u₀ u₁), 0 ≤ y * Real.cos u := by
    intro u hu
    rw [min_eq_left hu_le, max_eq_right hu_le] at hu
    have hcos : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu0_pos, hu.1], hu.2.le.trans hu1_le⟩
    exact mul_nonneg hy_pos.le hcos
  have hfu0 : y * Real.sin u₀ = r - δ := by
    rw [Real.sin_arcsin (by linarith) (by linarith)]
    exact mul_div_cancel₀ (r - δ) hy_pos.ne'
  have hfu1 : y * Real.sin u₁ = min r y := by
    rw [Real.sin_arcsin (by linarith) h1_le]
    exact mul_div_cancel₀ (min r y) hy_pos.ne'
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) hf_cont hf_deriv hf_nonneg
  have hint_iff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) hf_cont hf_deriv hf_nonneg
  rw [hfu0, hfu1] at hsubst hint_iff
  have hae : ∀ u ∈ Ioo u₀ u₁,
      ((fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) ∘ fun u => y * Real.sin u) u * (y * Real.cos u) = y := by
    intro u hu
    simp only [Function.comp_apply]
    have hcos_pos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu0_pos, hu.1], hu.2.trans_le hu1_le⟩
    have hsq : y ^ 2 - (y * Real.sin u) ^ 2 = (y * Real.cos u) ^ 2 := by
      have := Real.sin_sq_add_cos_sq u
      nlinarith
    rw [hsq, Real.sqrt_sq (mul_nonneg hy_pos.le hcos_pos.le)]
    field_simp [hy_pos.ne', hcos_pos.ne']
  have hae_ne : ∀ c : ℝ, ∀ᵐ x ∂volume, x ≠ c := fun c => by rw [ae_iff]; simp
  have hcongr_int :
      (∫ u in u₀..u₁,
        ((fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) ∘ fun u => y * Real.sin u) u * (y * Real.cos u)) =
      ∫ _u in u₀..u₁, y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne u₁] with u hu hmem
    rw [uIoc_of_le hu_le] at hmem
    exact hae u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
  have hint_const : IntervalIntegrable (fun _u : ℝ => y) volume u₀ u₁ := intervalIntegrable_const
  have hint_lhs : IntervalIntegrable
      (fun u => ((fun s => y / Real.sqrt (y ^ 2 - s ^ 2)) ∘ fun u => y * Real.sin u) u * (y * Real.cos u))
      volume u₀ u₁ := by
    refine hint_const.congr_ae ?_
    change ∀ᵐ u ∂volume.restrict (uIoc u₀ u₁), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne u₁] with u hu hmem
    rw [uIoc_of_le hu_le] at hmem
    exact (hae u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩).symm
  constructor
  · rw [← hsubst, hcongr_int, intervalIntegral.integral_const, smul_eq_mul]
    unfold abelKernel
    simp only [not_le.mpr hy, ↓reduceIte]
    ring
  · exact hint_iff.mp hint_lhs

/-- `abelKernel r δ` is nondecreasing on `(-∞, r]`. -/
lemma abelKernel_mono_left {r δ a b : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (hab : a ≤ b) (hbr : b ≤ r) : abelKernel r δ a ≤ abelKernel r δ b := by
  by_cases ha : a ≤ r - δ
  · rw [abelKernel_of_le ha]
    exact abelKernel_nonneg hδ hδr b
  · push Not at ha
    have hb : r - δ < b := lt_of_lt_of_le ha hab
    rw [abelKernel_eq_arccos hδr ha (hab.trans hbr), abelKernel_eq_arccos hδr hb hbr]
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have h2 : 2 * a / δ ≤ 2 * b / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have hdiv : (r - δ) / b ≤ (r - δ) / a :=
      div_le_div_of_nonneg_left (by linarith) ha_pos hab
    have h3 : Real.arccos ((r - δ) / a) ≤ Real.arccos ((r - δ) / b) :=
      Real.arccos_le_arccos hdiv
    exact mul_le_mul h2 h3 (Real.arccos_nonneg _) (by positivity)

/-- `abelKernel r δ` is nonincreasing on `[r, ∞)`. -/
lemma abelKernel_anti_right {r δ a b : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (hra : r ≤ a) (hab : a ≤ b) : abelKernel r δ b ≤ abelKernel r δ a := by
  have ha : r - δ < a := by linarith
  have hb : r - δ < b := by linarith
  obtain ⟨heqa, hinta⟩ := abelKernel_eq_integral hδ hδr ha
  obtain ⟨heqb, hintb⟩ := abelKernel_eq_integral hδ hδr hb
  rw [min_eq_left hra] at heqa hinta
  rw [min_eq_left (hra.trans hab)] at heqb hintb
  rw [heqa, heqb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith : r - δ ≤ r),
    intervalIntegral.integral_of_le (by linarith : r - δ ≤ r)]
  refine setIntegral_mono_ae_restrict hintb.1 hinta.1 ?_
  change ∀ᵐ s ∂volume.restrict (Ioc (r - δ) r), _
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hae_ne : ∀ᵐ x ∂volume, x ≠ r := by rw [ae_iff]; simp
  filter_upwards [hae_ne] with s hs hmem
  have hs_pos : 0 < s := by linarith [hmem.1]
  have hs_lt_r : s < r := lt_of_le_of_ne hmem.2 hs
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hda : 0 < Real.sqrt (a ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hdb : 0 < Real.sqrt (b ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_le_div_iff₀ hdb hda]
  have hsq : (b * Real.sqrt (a ^ 2 - s ^ 2)) ^ 2 ≤ (a * Real.sqrt (b ^ 2 - s ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
    have hdiff : a ^ 2 * (b ^ 2 - s ^ 2) - b ^ 2 * (a ^ 2 - s ^ 2) = s ^ 2 * (b ^ 2 - a ^ 2) := by ring
    have hba : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg s) hba]
  nlinarith [mul_nonneg hb_pos.le hda.le, mul_nonneg ha_pos.le hdb.le]

/-- Lemma 2(1): `abelKernel r δ` is strictly increasing on `(r - δ, r]`. -/
theorem abelKernel_strictMonoOn {r δ : ℝ} (hd : 0 < δ) (hdr : δ < r) :
    StrictMonoOn (abelKernel r δ) (Ioc (r - δ) r) := by
  intro a ha b hb hab
  have ha0 : 0 < a := lt_trans (sub_pos.mpr hdr) ha.1
  have hb0 := ha0.trans hab
  rw [abelKernel_eq_arccos hdr ha.1 ha.2, abelKernel_eq_arccos hdr hb.1 hb.2]
  have hpos : 0 < Real.arccos ((r - δ) / a) := by
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by rw [le_div_iff₀ ha0]; linarith)
      ((div_lt_one ha0).mpr ha.1) le_rfl
  have hinc : 2 * a / δ < 2 * b / δ :=
    div_lt_div_of_pos_right (by linarith) hd
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hinc hpos) ?_
  exact mul_le_mul_of_nonneg_left
    (Real.arccos_le_arccos
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hdr.le) ha0 hab.le)) (by positivity)

/-- The Abel kernel integrand is strictly decreasing in radius for `0 < s < a < b`. -/
private lemma abelKernel_strict_integrand {s a b : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) :
    b / Real.sqrt (b ^ 2 - s ^ 2) < a / Real.sqrt (a ^ 2 - s ^ 2) := by
  have ha := hs.trans hsa
  have hb := ha.trans hab
  have hda : 0 < a ^ 2 - s ^ 2 := by nlinarith
  have hdb : 0 < b ^ 2 - s ^ 2 := by nlinarith
  have hdiff : 0 < s ^ 2 * (b ^ 2 - a ^ 2) := mul_pos (by positivity) (by nlinarith)
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hdb) (Real.sqrt_pos.mpr hda)]
  have he : (b * Real.sqrt (a ^ 2 - s ^ 2)) ^ 2 < (a * Real.sqrt (b ^ 2 - s ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hda.le, Real.sq_sqrt hdb.le]
    nlinarith
  nlinarith [mul_pos hb (Real.sqrt_pos.mpr hda), mul_pos ha (Real.sqrt_pos.mpr hdb)]

/-- Lemma 2(1): `abelKernel r δ` is strictly decreasing on `[r, ∞)`. -/
theorem abelKernel_strictAntiOn {r δ : ℝ} (hd : 0 < δ) (hdr : δ < r) :
    StrictAntiOn (abelKernel r δ) (Ici r) := by
  intro a ha b hb hab
  have hra : r ≤ a := ha
  have hrb : r ≤ b := hb
  obtain ⟨ea, ia⟩ := abelKernel_eq_integral hd hdr (show r - δ < a by linarith)
  obtain ⟨eb, ib⟩ := abelKernel_eq_integral hd hdr (show r - δ < b by linarith)
  rw [min_eq_left hra] at ea ia
  rw [min_eq_left hrb] at eb ib
  rw [ea, eb]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [← sub_pos, ← intervalIntegral.integral_sub ia ib]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (ia.sub ib) ?_ (by linarith)
  intro s hs
  exact sub_pos.mpr (abelKernel_strict_integrand ((sub_pos.mpr hdr).trans hs.1)
    (lt_of_lt_of_le hs.2 hra) hab)

/-- Lemma 2(1): `abelKernel r δ` attains its peak `abelMax r δ` uniquely at `y = r`. -/
theorem abelKernel_eq_abelMax_iff {r δ : ℝ} (hd : 0 < δ) (hdr : δ < r) (y : ℝ) :
    abelKernel r δ y = abelMax r δ ↔ y = r := by
  have peak := abelKernel_at_r hd hdr
  constructor
  · intro h
    rcases lt_trichotomy y r with hlt | heq | hgt
    · by_cases h0 : y ≤ r - δ
      · rw [abelKernel_of_le h0] at h
        exact ((abelMax_pos hd hdr).ne h).elim
      have hinc := abelKernel_strictMonoOn hd hdr
        (show y ∈ Ioc (r - δ) r from ⟨not_le.mp h0, hlt.le⟩)
        (show r ∈ Ioc (r - δ) r from ⟨by linarith, le_rfl⟩) hlt
      exact (hinc.ne (h.trans peak.symm)).elim
    · exact heq
    · have hdec := abelKernel_strictAntiOn hd hdr (Set.mem_Ici.mpr (le_refl r))
        (Set.mem_Ici.mpr hgt.le) hgt
      exact (hdec.ne (h.trans peak.symm)).elim
  · rintro rfl
    exact peak

/-- Global maximum of `abelKernel r δ` is `abelMax r δ`. -/
lemma abelKernel_le_abelMax {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (y : ℝ) :
    abelKernel r δ y ≤ abelMax r δ := by
  rw [← abelKernel_at_r hδ hδr]
  rcases le_total y r with hy | hy
  · exact abelKernel_mono_left hδ hδr hy le_rfl
  · exact abelKernel_anti_right hδ hδr le_rfl hy

/-! ### Part 2: Continuous circular average equals `abelRamp` (`eq:abel-cont-avg`) -/

/-- Exact inner integral for Tonelli swap: for `0 < s < r₀`,
`∫_0^{arccos(s/r₀)} r₀ cos θ / √((r₀ cos θ)² - s²) dθ = π / 2`. -/
lemma inner_abel_integral {s r₀ : ℝ} (hs : 0 < s) (hsr : s < r₀) :
    (∫ θ in (0 : ℝ)..(Real.arccos (s / r₀)),
      r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2)) = Real.pi / 2 ∧
    IntervalIntegrable (fun θ => r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2))
      volume 0 (Real.arccos (s / r₀)) := by
  have hr0 : 0 < r₀ := hs.trans hsr
  have hsr_lt1 : s / r₀ < 1 := (div_lt_one hr0).mpr hsr
  have hsr_pos : 0 < s / r₀ := div_pos hs hr0
  set a : ℝ := Real.sqrt (1 - (s / r₀) ^ 2)
  have ha_sq : a ^ 2 = 1 - (s / r₀) ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have ha_lt1 : a < 1 := by
    have : a ^ 2 < 1 ^ 2 := by rw [ha_sq]; nlinarith
    nlinarith
  let f : ℝ → ℝ := fun u => Real.arcsin (a * Real.sin u)
  let f' : ℝ → ℝ := fun u => a * Real.cos u / Real.sqrt (1 - (a * Real.sin u) ^ 2)
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hf_cont : ContinuousOn f (uIcc 0 (Real.pi / 2)) :=
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_sin)).continuousOn
  have hf_deriv : ∀ u ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)), HasDerivAt f (f' u) u := by
    intro u hu
    rw [min_eq_left hpi2, max_eq_right hpi2] at hu
    have hsin_lt : |a * Real.sin u| < 1 := by
      rw [abs_mul, abs_of_pos ha_pos]
      have h1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      nlinarith
    have hne1 : a * Real.sin u ≠ -1 := by
      have := neg_lt_of_abs_lt hsin_lt; linarith
    have hne2 : a * Real.sin u ≠ 1 := by
      have := lt_of_abs_lt hsin_lt; linarith
    have hinner : HasDerivAt (fun u => a * Real.sin u) (a * Real.cos u) u := by
      simpa using (Real.hasDerivAt_sin u).const_mul a
    have hcomp := (Real.hasDerivAt_arcsin hne1 hne2).comp u hinner
    simpa only [Function.comp_def, f, f', div_eq_mul_inv, one_mul, mul_comm] using hcomp
  have hf_nonneg : ∀ u ∈ Ioo (min 0 (Real.pi / 2)) (max 0 (Real.pi / 2)), 0 ≤ f' u := by
    intro u hu
    rw [min_eq_left hpi2, max_eq_right hpi2] at hu
    have hcos : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩
    exact div_nonneg (mul_nonneg ha_pos.le hcos) (Real.sqrt_nonneg _)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Real.pi / 2) = Real.arccos (s / r₀) := by
    simp only [f, Real.sin_pi_div_two, mul_one]
    have hcos_eq : Real.cos (Real.arcsin a) = s / r₀ := by
      rw [Real.cos_arcsin, ha_sq]
      have : 1 - (1 - (s / r₀) ^ 2) = (s / r₀) ^ 2 := by ring
      rw [this, Real.sqrt_sq hsr_pos.le]
    rw [← hcos_eq, Real.arccos_cos (Real.arcsin_nonneg.mpr ha_pos.le)
      ((Real.arcsin_le_pi_div_two a).trans (by linarith [Real.pi_pos]))]
  let g : ℝ → ℝ := fun θ => r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2)
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hf_deriv hf_nonneg
  have hint_iff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hf_cont hf_deriv hf_nonneg
  rw [hf0, hf1] at hsubst hint_iff
  have hae : ∀ u ∈ Ioo 0 (Real.pi / 2), (g ∘ f) u * f' u = 1 := by
    intro u hu
    simp only [Function.comp_apply, g, f, f']
    have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
    have hden1 : 0 < 1 - (a * Real.sin u) ^ 2 := by
      have h1 : (Real.sin u) ^ 2 ≤ 1 := Real.sin_sq_le_one u
      nlinarith
    have hcos_f : Real.cos (Real.arcsin (a * Real.sin u)) = Real.sqrt (1 - (a * Real.sin u) ^ 2) :=
      Real.cos_arcsin _
    rw [hcos_f]
    have hrad : (r₀ * Real.sqrt (1 - (a * Real.sin u) ^ 2)) ^ 2 - s ^ 2 = (r₀ * a * Real.cos u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hden1.le]
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have hs_eq : s ^ 2 = r₀ ^ 2 * (1 - a ^ 2) := by
        rw [ha_sq]; field_simp [hr0.ne']; ring
      nlinarith
    rw [hrad, Real.sqrt_sq (by positivity)]
    have hsq_pos : 0 < Real.sqrt (1 - (a * Real.sin u) ^ 2) := Real.sqrt_pos.mpr hden1
    have hsq_pos' : 0 < Real.sqrt (1 - a ^ 2 * Real.sin u ^ 2) := by convert hsq_pos using 2; ring
    field_simp [hr0.ne', ha_pos.ne', hcos_pos.ne', hsq_pos.ne', hsq_pos'.ne']
  have hae_ne : ∀ᵐ x ∂volume, x ≠ Real.pi / 2 := by rw [ae_iff]; simp
  have hcongr_int : (∫ u in (0 : ℝ)..(Real.pi / 2), (g ∘ f) u * f' u) = ∫ _u in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with u hu hmem
    rw [uIoc_of_le hpi2] at hmem
    exact hae u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
  have hint_lhs : IntervalIntegrable (fun u => (g ∘ f) u * f' u) volume 0 (Real.pi / 2) := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    change ∀ᵐ u ∂volume.restrict (uIoc 0 (Real.pi / 2)), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ne] with u hu hmem
    rw [uIoc_of_le hpi2] at hmem
    exact (hae u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩).symm
  constructor
  · rw [← hsubst, hcongr_int, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  · exact hint_iff.mp hint_lhs

/-- **Lemma 2, Part (2), Eq. (`eq:abel-cont-avg`)**: Continuous circular average of `abelKernel`
equals `abelRamp`. -/
theorem abelKernel_circ_avg {r δ r₀ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr0 : 0 ≤ r₀) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, abelKernel r δ (r₀ * Real.cos θ) =
      abelRamp r δ r₀ := by
  by_cases hle : r₀ ≤ r - δ
  · unfold abelRamp
    simp only [hle, ↓reduceIte]
    have hzero : ∀ θ : ℝ, abelKernel r δ (r₀ * Real.cos θ) = 0 := fun θ =>
      abelKernel_of_le (by nlinarith [Real.cos_le_one θ])
    simp [hzero]
  · push Not at hle
    have hr0_pos : 0 < r₀ := by linarith
    -- Fold `(-π)..π` to `2 * ∫_0^π` by evenness of `cos`
    have hcont : Continuous (fun θ => abelKernel r δ (r₀ * Real.cos θ)) :=
      (abelKernel_continuous hδ hδr).comp (continuous_const.mul Real.continuous_cos)
    have hsplit : (∫ θ in (-Real.pi)..Real.pi, abelKernel r δ (r₀ * Real.cos θ)) =
        (∫ θ in (-Real.pi)..(0 : ℝ), abelKernel r δ (r₀ * Real.cos θ)) +
        (∫ θ in (0 : ℝ)..Real.pi, abelKernel r δ (r₀ * Real.cos θ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have heven : (∫ θ in (-Real.pi)..(0 : ℝ), abelKernel r δ (r₀ * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, abelKernel r δ (r₀ * Real.cos θ) := by
      have := intervalIntegral.integral_comp_neg (f := fun θ => abelKernel r δ (r₀ * Real.cos θ))
        (a := -Real.pi) (b := 0)
      simpa [Real.cos_neg] using this
    set θs : ℝ := Real.arccos ((r - δ) / r₀)
    have hθs_pos : 0 < θs := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_lt_one hr0_pos).mpr hle) le_rfl
    have hθs_lt_pi2 : θs < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) (div_pos (by linarith) hr0_pos) ((div_le_one hr0_pos).mpr hle.le)
    have hθs_le_pi : θs ≤ Real.pi := by linarith [Real.pi_pos]
    -- Split `0..π` at `θs`; on `[θs, π]`, `r₀ * cos θ ≤ r - δ` so integrand is `0`
    have hzero_tail : (∫ θ in θs..Real.pi, abelKernel r δ (r₀ * Real.cos θ)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ hθ => ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hθs_le_pi] at hθ
      have hcos_le : Real.cos θ ≤ (r - δ) / r₀ := by
        have := Real.cos_le_cos_of_nonneg_of_le_pi hθs_pos.le hθ.2 hθ.1
        rwa [Real.cos_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_le_one hr0_pos).mpr hle.le)] at this
      exact abelKernel_of_le (by linarith [(le_div_iff₀ hr0_pos).mp hcos_le])
    have hfold : (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, abelKernel r δ (r₀ * Real.cos θ) =
        (1 / Real.pi) * ∫ θ in (0 : ℝ)..θs, abelKernel r δ (r₀ * Real.cos θ) := by
      rw [hsplit, heven, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 θs) (hcont.intervalIntegrable θs Real.pi), hzero_tail, add_zero]
      ring
    rw [hfold]
    -- Convert `∫ θ in 0..θs` to `ENNReal` `lintegral` on `Ioo 0 θs`
    have htoReal : (∫ θ in (0 : ℝ)..θs, abelKernel r δ (r₀ * Real.cos θ)) =
        (∫⁻ θ in Ioo 0 θs, ENNReal.ofReal (abelKernel r δ (r₀ * Real.cos θ))).toReal := by
      rw [intervalIntegral.integral_of_le hθs_pos.le,
        integral_Ioc_eq_integral_Ioo,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun θ => abelKernel_nonneg hδ hδr _)
          hcont.aestronglyMeasurable]
    -- Evaluate the `ENNReal` double integral via Tonelli (`lintegral_lintegral_swap`)
    let K : ℝ → ℝ → ENNReal := fun θ s =>
      if s < r₀ * Real.cos θ then
        ENNReal.ofReal (r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2))
      else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt measurable_snd (measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst))
      · refine ENNReal.measurable_ofReal.comp ?_
        have h1 : Measurable (fun p : ℝ × ℝ => r₀ * Real.cos p.1) :=
          measurable_const.mul (Real.continuous_cos.measurable.comp measurable_fst)
        exact h1.div (Real.continuous_sqrt.measurable.comp ((h1.pow_const 2).sub (measurable_snd.pow_const 2)))
    have hinner_s : ∀ θ ∈ Ioo 0 θs,
        ENNReal.ofReal (abelKernel r δ (r₀ * Real.cos θ)) =
        ENNReal.ofReal (2 / δ) * ∫⁻ s in Ioo (r - δ) (min r r₀), K θ s := by
      intro θ hθ
      have hcos_gt : (r - δ) / r₀ < Real.cos θ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le hθs_le_pi hθ.2
        rwa [Real.cos_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_le_one hr0_pos).mpr hle.le)] at this
      have hy_gt : r - δ < r₀ * Real.cos θ := by
        have := (div_lt_iff₀ hr0_pos).mp hcos_gt
        linarith
      have hy_le_r0 : r₀ * Real.cos θ ≤ r₀ := by nlinarith [Real.cos_le_one θ]
      obtain ⟨heq, hint⟩ := abelKernel_eq_integral hδ hδr hy_gt
      rw [heq, ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hmin_le : min r (r₀ * Real.cos θ) ≤ min r r₀ := min_le_min_left r hy_le_r0
      have hlow_le : r - δ ≤ min r (r₀ * Real.cos θ) := le_min (by linarith) hy_gt.le
      rw [intervalIntegral.integral_of_le hlow_le, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Ioo_subset_Ioc_self)
          (ae_of_all _ fun s => div_nonneg (by linarith) (Real.sqrt_nonneg _))]
      have hsub : Ioo (r - δ) (min r (r₀ * Real.cos θ)) ⊆ Ioo (r - δ) (min r r₀) :=
        Ioo_subset_Ioo_right hmin_le
      have hK_eq : ∀ s ∈ Ioo (r - δ) (min r r₀),
          K θ s = (Ioo (r - δ) (min r (r₀ * Real.cos θ))).indicator
            (fun s => ENNReal.ofReal (r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2))) s := by
        intro s hs
        by_cases hlt : s < r₀ * Real.cos θ
        · have hmem : s ∈ Ioo (r - δ) (min r (r₀ * Real.cos θ)) :=
            ⟨hs.1, lt_min (lt_of_lt_of_le hs.2 (min_le_left _ _)) hlt⟩
          simp [K, hlt, hmem]
        · have hnot : s ∉ Ioo (r - δ) (min r (r₀ * Real.cos θ)) := fun h =>
            hlt (lt_of_lt_of_le h.2 (min_le_right _ _))
          simp [K, hlt, hnot]
      rw [setLIntegral_congr_fun measurableSet_Ioo hK_eq,
        setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub]
    have hlint : (∫⁻ θ in Ioo 0 θs, ENNReal.ofReal (abelKernel r δ (r₀ * Real.cos θ))) =
        ENNReal.ofReal (2 / δ) * ENNReal.ofReal ((Real.pi / 2) * (min r r₀ - (r - δ))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner_s]
      have hmeas_inner : Measurable (fun θ => ∫⁻ s in Ioo (r - δ) (min r r₀), K θ s) :=
        hK_meas.lintegral_prod_right'
      rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (2 / δ)) hmeas_inner]
      congr 1
      rw [lintegral_lintegral_swap hK_meas.aemeasurable]
      have hinner_θ : ∀ s ∈ Ioo (r - δ) (min r r₀),
          (∫⁻ θ in Ioo 0 θs, K θ s) = ENNReal.ofReal (Real.pi / 2) := by
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        have hs_lt_r0 : s < r₀ := lt_of_lt_of_le hs.2 (min_le_right _ _)
        set θ_s : ℝ := Real.arccos (s / r₀)
        have hθs_le : θ_s ≤ θs := Real.arccos_le_arccos (div_le_div_of_nonneg_right hs.1.le hr0_pos.le)
        have hθs_pos' : 0 < θ_s := by
          rw [← Real.arccos_one]
          exact Real.arccos_lt_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_lt_one hr0_pos).mpr hs_lt_r0) le_rfl
        have hK_eq : ∀ θ ∈ Ioo 0 θs,
            K θ s = (Ioo 0 θ_s).indicator
              (fun θ => ENNReal.ofReal (r₀ * Real.cos θ / Real.sqrt ((r₀ * Real.cos θ) ^ 2 - s ^ 2))) θ := by
          intro θ hθ
          have hiff : s < r₀ * Real.cos θ ↔ θ < θ_s := by
            constructor
            · intro hlt
              have hlt' : s / r₀ < Real.cos θ := (div_lt_iff₀ hr0_pos).mpr (by linarith)
              have h1 := Real.arccos_lt_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) hlt' (Real.cos_le_one θ)
              rwa [Real.arccos_cos hθ.1.le (hθ.2.le.trans hθs_le_pi)] at h1
            · intro hlt
              have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (hθs_le.trans hθs_le_pi) hlt
              rw [Real.cos_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_le_one hr0_pos).mpr hs_lt_r0.le)] at h1
              have h2 := (div_lt_iff₀ hr0_pos).mp h1
              linarith
          by_cases hlt : θ < θ_s
          · have hmem : θ ∈ Ioo 0 θ_s := ⟨hθ.1, hlt⟩
            simp [K, hiff.mpr hlt, hmem]
          · have hnot : θ ∉ Ioo 0 θ_s := fun h => hlt h.2
            simp [K, mt hiff.mp hlt, hnot]
        rw [setLIntegral_congr_fun measurableSet_Ioo hK_eq,
          setLIntegral_indicator measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_right hθs_le)]
        obtain ⟨heq, hint⟩ := inner_abel_integral hs_pos hs_lt_r0
        rw [← heq, intervalIntegral.integral_of_le hθs_pos'.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Ioo_subset_Ioc_self)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], (hθ.2.le.trans hθs_le).trans hθs_lt_pi2.le⟩
        exact div_nonneg (mul_nonneg hr0_pos.le hcos_nn) (Real.sqrt_nonneg _)
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner_θ, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [htoReal, hlint, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (le_min (by linarith) hle.le))))]
    unfold abelRamp
    simp only [not_le.mpr hle, ↓reduceIte]
    split_ifs with hr0_le
    · rw [min_eq_right hr0_le]
      field_simp [Real.pi_pos.ne', hδ.ne']
    · push Not at hr0_le
      rw [min_eq_left hr0_le.le]
      field_simp [Real.pi_pos.ne', hδ.ne']
      ring

/-! ### Part 3: Total variation bound, discrete-angle midpoint error, and Lemma 2 bounds -/

/-- Helper: `eVariationOn` of an antitone function on `[a, b]` equals `edist (f a) (f b)`. -/
lemma antitoneOn_eVariationOn_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = edist (f a) (f b) := by
  have hmono : MonotoneOn (fun x => -f x) (Icc a b) := fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)
  have h1 := hmono.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simp only [inter_self] at h1
  have hneg : eVariationOn (fun x => -f x) (Icc a b) = eVariationOn f (Icc a b) := by
    unfold eVariationOn
    congr 1; funext n; congr 1; funext u
    simp [edist_neg_neg]
  rw [← hneg, h1, edist_dist, Real.dist_eq]
  have hle : f b ≤ f a := hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  congr 1; ring

/-- Helper: total variation of a `2π`-periodic function on `[a, a + 2π]` equals its variation on `[-π, π]`. -/
lemma periodic_eVariationOn_eq {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
    eVariationOn g (Icc a (a + 2 * Real.pi)) = eVariationOn g (Icc (-Real.pi) Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  let a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have ha'_lo : -Real.pi ≤ a' := by
    have h1 := Int.floor_le ((a + Real.pi) / (2 * Real.pi))
    have h2 := (le_div_iff₀ h2pi).mp h1
    dsimp only [a', k]; linarith
  have ha'_hi : a' ≤ Real.pi := by
    have h1 := Int.lt_floor_add_one ((a + Real.pi) / (2 * Real.pi))
    have h2 := (div_lt_iff₀ h2pi).mp h1
    dsimp only [a', k]; linarith
  have hshift : ∀ (c x y : ℝ),
      eVariationOn g (Icc (x + c) (y + c)) = eVariationOn (fun t => g (t + c)) (Icc x y) := by
    intro c x y
    have himg : (fun t : ℝ => t + c) '' Icc x y = Icc (x + c) (y + c) := by
      ext z; simp only [mem_image, Set.mem_Icc]
      exact ⟨fun ⟨t, ⟨h1, h2⟩, ht⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨z - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [← himg]
    exact (eVariationOn.comp_eq_of_monotoneOn g (fun t => t + c)
      (fun u _ v _ huv => by linarith)).symm
  have hper_k : ∀ t : ℝ, g (t + (k : ℝ) * (2 * Real.pi)) = g t := fun t => by
    simpa [mul_comm] using hper.int_mul k t
  have h1 : eVariationOn g (Icc a (a + 2 * Real.pi)) = eVariationOn g (Icc a' (a' + 2 * Real.pi)) := by
    have hIcc : Icc a (a + 2 * Real.pi) =
        Icc (a' + (k : ℝ) * (2 * Real.pi)) ((a' + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi)) := by
      congr 1 <;> dsimp only [a'] <;> ring
    rw [hIcc, hshift]
    simp_rw [hper_k]
  rw [h1]
  have hpi_le : Real.pi ≤ a' + 2 * Real.pi := by linarith
  have hsplit1 := eVariationOn.Icc_add_Icc g (s := Icc a' (a' + 2 * Real.pi))
    (a := a') (b := Real.pi) (c := a' + 2 * Real.pi)
    ha'_hi hpi_le ⟨ha'_hi, hpi_le⟩
  have hsplit2 := eVariationOn.Icc_add_Icc g (s := Icc (-Real.pi) Real.pi)
    (a := -Real.pi) (b := a') (c := Real.pi)
    ha'_lo ha'_hi ⟨ha'_lo, ha'_hi⟩
  simp only [inter_self,
    inter_eq_right.mpr (Icc_subset_Icc_right hpi_le),
    inter_eq_right.mpr (Icc_subset_Icc_left ha'_hi),
    inter_eq_right.mpr (Icc_subset_Icc_right ha'_hi),
    inter_eq_right.mpr (Icc_subset_Icc_left ha'_lo)] at hsplit1 hsplit2
  rw [← hsplit1, ← hsplit2, add_comm]
  congr 1
  have hshift2 := hshift (2 * Real.pi) (-Real.pi) a'
  have heq1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [heq1] at hshift2
  rw [hshift2]
  simp_rw [show ∀ t, g (t + 2 * Real.pi) = g t from hper]

/-- Total variation of `θ ↦ abelKernel r δ (r₀ * cos θ)` over `[-π, π]` is at most `4 * abelMax r δ`. -/
lemma abelKernel_cos_eVariationOn_le {r δ r₀ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr0 : 0 ≤ r₀) :
    eVariationOn (fun θ => abelKernel r δ (r₀ * Real.cos θ)) (Icc (-Real.pi) Real.pi) ≤
      ENNReal.ofReal (4 * abelMax r δ) := by
  let g : ℝ → ℝ := fun θ => abelKernel r δ (r₀ * Real.cos θ)
  have hM_nn : 0 ≤ abelMax r δ := (abelMax_pos hδ hδr).le
  have hg_bounds : ∀ θ, 0 ≤ g θ ∧ g θ ≤ abelMax r δ := fun θ =>
    ⟨abelKernel_nonneg hδ hδr _, abelKernel_le_abelMax hδ hδr _⟩
  have hedist_le : ∀ a b : ℝ, edist (g a) (g b) ≤ ENNReal.ofReal (abelMax r δ) := by
    intro a b
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    constructor <;> linarith [hg_bounds a, hg_bounds b]
  have hsplit0 := eVariationOn.Icc_add_Icc g (s := Icc (-Real.pi) Real.pi)
    (a := -Real.pi) (b := 0) (c := Real.pi)
    (by linarith [Real.pi_pos]) Real.pi_pos.le
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  simp only [inter_self,
    inter_eq_right.mpr (Icc_subset_Icc_right Real.pi_pos.le),
    inter_eq_right.mpr (Icc_subset_Icc_left (by linarith [Real.pi_pos] : -Real.pi ≤ 0))] at hsplit0
  rw [← hsplit0]
  have hpos_half : eVariationOn g (Icc 0 Real.pi) ≤ ENNReal.ofReal (2 * abelMax r δ) := by
    by_cases hr0_le : r₀ ≤ r
    · have hanti : AntitoneOn g (Icc 0 Real.pi) := fun x hx y hy hxy =>
        abelKernel_mono_left hδ hδr
          (mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy) hr0)
          (by nlinarith [Real.cos_le_one x])
      rw [antitoneOn_eVariationOn_eq Real.pi_pos.le hanti]
      exact (hedist_le 0 Real.pi).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · push Not at hr0_le
      have hr0_pos : 0 < r₀ := by linarith
      set θr : ℝ := Real.arccos (r / r₀)
      have hθr_lo : 0 ≤ θr := Real.arccos_nonneg _
      have hθr_hi : θr ≤ Real.pi := Real.arccos_le_pi _
      have hcos_θr : r₀ * Real.cos θr = r := by
        rw [Real.cos_arccos (by rw [le_div_iff₀ hr0_pos]; linarith) ((div_le_one hr0_pos).mpr hr0_le.le)]
        exact mul_div_cancel₀ r hr0_pos.ne'
      have hsp := eVariationOn.Icc_add_Icc g (s := Icc 0 Real.pi) (a := 0) (b := θr) (c := Real.pi)
        hθr_lo hθr_hi ⟨hθr_lo, hθr_hi⟩
      simp only [inter_self,
        inter_eq_right.mpr (Icc_subset_Icc_right hθr_hi),
        inter_eq_right.mpr (Icc_subset_Icc_left hθr_lo)] at hsp
      rw [← hsp]
      have hmono1 : MonotoneOn g (Icc 0 θr) := fun x hx y hy hxy => by
        have hcos_xy : r₀ * Real.cos y ≤ r₀ * Real.cos x :=
          mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (hy.2.trans hθr_hi) hxy) hr0
        have hge_r : r ≤ r₀ * Real.cos y := by
          rw [← hcos_θr]
          exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hy.1 hθr_hi hy.2) hr0
        exact abelKernel_anti_right hδ hδr hge_r hcos_xy
      have hanti2 : AntitoneOn g (Icc θr Real.pi) := fun x hx y hy hxy => by
        have hcos_xy : r₀ * Real.cos y ≤ r₀ * Real.cos x :=
          mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (hθr_lo.trans hx.1) hy.2 hxy) hr0
        have hle_r : r₀ * Real.cos x ≤ r := by
          rw [← hcos_θr]
          exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hθr_lo hx.2 hx.1) hr0
        exact abelKernel_mono_left hδ hδr hcos_xy hle_r
      have h1 := hmono1.eVariationOn_eq (left_mem_Icc.mpr hθr_lo) (right_mem_Icc.mpr hθr_lo)
      simp only [inter_self] at h1
      rw [h1, antitoneOn_eVariationOn_eq hθr_hi hanti2]
      have h1_le : ENNReal.ofReal (g θr - g 0) ≤ ENNReal.ofReal (abelMax r δ) :=
        ENNReal.ofReal_le_ofReal (by linarith [hg_bounds 0, hg_bounds θr])
      calc
        ENNReal.ofReal (g θr - g 0) + edist (g θr) (g Real.pi)
            ≤ ENNReal.ofReal (abelMax r δ) + ENNReal.ofReal (abelMax r δ) :=
              add_le_add h1_le (hedist_le _ _)
        _ = ENNReal.ofReal (2 * abelMax r δ) := by
              rw [← ENNReal.ofReal_add hM_nn hM_nn]; ring_nf
  have hneg_half : eVariationOn g (Icc (-Real.pi) 0) = eVariationOn g (Icc 0 Real.pi) := by
    have himg : (fun t : ℝ => -t) '' Icc 0 Real.pi = Icc (-Real.pi) 0 := by
      ext z; simp only [mem_image, Set.mem_Icc]
      exact ⟨fun ⟨t, ⟨h1, h2⟩, ht⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨-z, ⟨by linarith, by linarith⟩, neg_neg z⟩⟩
    rw [← himg]
    have h1 := eVariationOn.comp_eq_of_antitoneOn g (fun t : ℝ => -t)
      (fun x _ y _ hxy => neg_le_neg hxy) (t := Icc 0 Real.pi)
    have hcomp : g ∘ (fun t : ℝ => -t) = g := by funext t; simp [g, Real.cos_neg]
    rw [hcomp] at h1
    exact h1.symm
  rw [hneg_half]
  calc
    eVariationOn g (Icc 0 Real.pi) + eVariationOn g (Icc 0 Real.pi)
        ≤ ENNReal.ofReal (2 * abelMax r δ) + ENNReal.ofReal (2 * abelMax r δ) :=
          add_le_add hpos_half hpos_half
    _ = ENNReal.ofReal (4 * abelMax r δ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Lemma 2, Part (3), Eq. (`eq:midpoint-tv`)**: Discrete-angle midpoint error bound
`|D_{r,δ}(r₀, θ₀) - Λ_{r,δ}(r₀)| ≤ 2 M_{r,δ} / n`. -/
theorem abel_midpoint_error {n : ℕ} (hn : 0 < n) {r δ r₀ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr0 : 0 ≤ r₀) (θ₀ : ℝ) :
    |(1 / (n : ℝ)) * (∑ c : Fin n, abelKernel r δ (r₀ * Real.cos (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)))) -
      abelRamp r δ r₀| ≤ 2 * abelMax r δ / (n : ℝ) := by
  let g : ℝ → ℝ := fun θ => abelKernel r δ (r₀ * Real.cos θ)
  have hcont : Continuous g := (abelKernel_continuous hδ hδr).comp (continuous_const.mul Real.continuous_cos)
  have hper : Function.Periodic g (2 * Real.pi) := fun θ => by
    simp only [g, Real.cos_add_two_pi]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  let a0 : ℝ := θ₀ - Real.pi / (n : ℝ)
  let t : ℕ → ℝ := fun j => a0 + (j : ℝ) * (Real.pi / (n : ℝ))
  have ht_mono : Monotone t := fun i j hij => by
    dsimp only [t]
    gcongr
  have ht_2n : t (2 * n) = a0 + 2 * Real.pi := by
    dsimp only [t]; push_cast; field_simp [hn_pos.ne']
  -- Express `abelRamp r δ r₀` as `(1/(2π)) ∑_{c < n} ∫_{t(2c)}^{t(2c+2)} g`
  have hramp_eq : abelRamp r δ r₀ =
      (1 / (2 * Real.pi)) * ∑ c : Fin n, ∫ θ in t (2 * c.val)..t (2 * c.val + 2), g θ := by
    rw [← abelKernel_circ_avg hδ hδr hr0]
    congr 1
    have hper_int : (∫ θ in (-Real.pi)..Real.pi, g θ) = ∫ θ in a0..(a0 + 2 * Real.pi), g θ := by
      have h1 := Function.Periodic.intervalIntegral_add_eq hper a0 (-Real.pi)
      have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [h2] at h1
      exact h1.symm
    rw [hper_int, ← ht_2n]
    have hsum_range : ∀ m : ℕ,
        (∑ c ∈ Finset.range m, ∫ θ in t (2 * c)..t (2 * c + 2), g θ) = ∫ θ in t 0..t (2 * m), g θ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih,
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
        have hidx : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [hidx]
    have h0 : t 0 = a0 := by simp [t]
    rw [Fin.sum_univ_eq_sum_range (fun c => ∫ θ in t (2 * c)..t (2 * c + 2), g θ) n, hsum_range n, h0]
  -- Bound each arc `c` by `(1 / (2n)) * (V_{2c} + V_{2c+1})`
  let V : ℕ → ℝ := fun j => (eVariationOn g (Icc (t j) (t (j + 1)))).toReal
  have hTV_fin : eVariationOn g (Icc a0 (a0 + 2 * Real.pi)) ≠ ⊤ := by
    rw [periodic_eVariationOn_eq hper a0]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (abelKernel_cos_eVariationOn_le hδ hδr hr0)
  have hV_fin : ∀ j < 2 * n, eVariationOn g (Icc (t j) (t (j + 1))) ≠ ⊤ := fun j hj => by
    refine ne_top_of_le_ne_top hTV_fin (eVariationOn.mono g ?_)
    refine Icc_subset_Icc ?_ ?_
    · have : t 0 ≤ t j := ht_mono (Nat.zero_le j)
      simpa [t] using this
    · rw [← ht_2n]; exact ht_mono (by omega)
  have harc_bound : ∀ c : Fin n,
      |(1 / (n : ℝ)) * g (t (2 * c.val + 1)) -
        (1 / (2 * Real.pi)) * ∫ θ in t (2 * c.val)..t (2 * c.val + 2), g θ| ≤
      (1 / (2 * (n : ℝ))) * (V (2 * c.val) + V (2 * c.val + 1)) := by
    intro c
    have hlen : t (2 * c.val + 2) - t (2 * c.val) = 2 * Real.pi / (n : ℝ) := by
      dsimp only [t]; push_cast; ring
    have hlen_half1 : t (2 * c.val + 1) - t (2 * c.val) = Real.pi / (n : ℝ) := by
      dsimp only [t]; push_cast; ring
    have hlen_half2 : t (2 * c.val + 2) - t (2 * c.val + 1) = Real.pi / (n : ℝ) := by
      dsimp only [t]; push_cast; ring
    have hconst_int : (1 / (n : ℝ)) * g (t (2 * c.val + 1)) =
        (1 / (2 * Real.pi)) * ∫ _θ in t (2 * c.val)..t (2 * c.val + 2), g (t (2 * c.val + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      field_simp [Real.pi_pos.ne', hn_pos.ne']
    rw [hconst_int, ← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hsplit_c := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_const (μ := volume) (c := g (t (2 * c.val + 1)))).sub
        (hcont.intervalIntegrable (t (2 * c.val)) (t (2 * c.val + 1))))
      ((intervalIntegrable_const (μ := volume) (c := g (t (2 * c.val + 1)))).sub
        (hcont.intervalIntegrable (t (2 * c.val + 1)) (t (2 * c.val + 2))))).symm
    rw [hsplit_c]
    have hbound1 : |∫ θ in t (2 * c.val)..t (2 * c.val + 1), (g (t (2 * c.val + 1)) - g θ)| ≤
        V (2 * c.val) * (Real.pi / (n : ℝ)) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := V (2 * c.val))
        (a := t (2 * c.val)) (b := t (2 * c.val + 1))
        (f := fun θ => g (t (2 * c.val + 1)) - g θ) fun θ hθ => by
          rw [uIoc_of_le (ht_mono (Nat.le_succ _))] at hθ
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_edist]
          exact ENNReal.toReal_mono (hV_fin (2 * c.val) (by omega))
            (eVariationOn.edist_le g (right_mem_Icc.mpr (ht_mono (Nat.le_succ _))) ⟨hθ.1.le, hθ.2⟩)
      simpa [Real.norm_eq_abs, hlen_half1, abs_of_pos hstep_pos] using h1
    have hbound2 : |∫ θ in t (2 * c.val + 1)..t (2 * c.val + 2), (g (t (2 * c.val + 1)) - g θ)| ≤
        V (2 * c.val + 1) * (Real.pi / (n : ℝ)) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := V (2 * c.val + 1))
        (a := t (2 * c.val + 1)) (b := t (2 * c.val + 2))
        (f := fun θ => g (t (2 * c.val + 1)) - g θ) fun θ hθ => by
          rw [uIoc_of_le (ht_mono (Nat.le_succ _))] at hθ
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_edist]
          exact ENNReal.toReal_mono (hV_fin (2 * c.val + 1) (by omega))
            (eVariationOn.edist_le g (left_mem_Icc.mpr (ht_mono (Nat.le_succ _))) ⟨hθ.1.le, hθ.2⟩)
      simpa [Real.norm_eq_abs, hlen_half2, abs_of_pos hstep_pos] using h1
    have htri : |(∫ θ in t (2 * c.val)..t (2 * c.val + 1), (g (t (2 * c.val + 1)) - g θ)) +
        (∫ θ in t (2 * c.val + 1)..t (2 * c.val + 2), (g (t (2 * c.val + 1)) - g θ))| ≤
        (V (2 * c.val) + V (2 * c.val + 1)) * (Real.pi / (n : ℝ)) := by
      calc
        _ ≤ |∫ θ in t (2 * c.val)..t (2 * c.val + 1), (g (t (2 * c.val + 1)) - g θ)| +
            |∫ θ in t (2 * c.val + 1)..t (2 * c.val + 2), (g (t (2 * c.val + 1)) - g θ)| := abs_add_le _ _
        _ ≤ V (2 * c.val) * (Real.pi / (n : ℝ)) + V (2 * c.val + 1) * (Real.pi / (n : ℝ)) :=
              add_le_add hbound1 hbound2
        _ = (V (2 * c.val) + V (2 * c.val + 1)) * (Real.pi / (n : ℝ)) := by ring
    calc
      (1 / (2 * Real.pi)) * |(∫ θ in t (2 * c.val)..t (2 * c.val + 1), (g (t (2 * c.val + 1)) - g θ)) +
          ∫ θ in t (2 * c.val + 1)..t (2 * c.val + 2), (g (t (2 * c.val + 1)) - g θ)|
          ≤ (1 / (2 * Real.pi)) * ((V (2 * c.val) + V (2 * c.val + 1)) * (Real.pi / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (1 / (2 * (n : ℝ))) * (V (2 * c.val) + V (2 * c.val + 1)) := by
            field_simp [Real.pi_pos.ne', hn_pos.ne']
  -- Sum `eVariationOn` across `j = 0, ..., 2n - 1`
  have hsum_V : (∑ c : Fin n, (V (2 * c.val) + V (2 * c.val + 1))) ≤ 4 * abelMax r δ := by
    have hpair_sum : ∀ m : ℕ, (∑ c ∈ Finset.range m, (V (2 * c) + V (2 * c + 1))) =
        ∑ j ∈ Finset.range (2 * m), V j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    rw [Fin.sum_univ_eq_sum_range (fun c => V (2 * c) + V (2 * c + 1)) n, hpair_sum n]
    have hvar_add : ∀ m ≤ 2 * n,
        (∑ j ∈ Finset.range m, eVariationOn g (Icc (t j) (t (j + 1)))) =
        eVariationOn g (Icc (t 0) (t m)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, Set.Icc_self]
        exact (eVariationOn.subsingleton g subsingleton_singleton).symm
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsp := eVariationOn.Icc_add_Icc g (s := Icc (t 0) (t (m + 1)))
          (a := t 0) (b := t m) (c := t (m + 1))
          (ht_mono (Nat.zero_le m)) (ht_mono (Nat.le_succ m))
          ⟨ht_mono (Nat.zero_le m), ht_mono (Nat.le_succ m)⟩
        simp only [Set.inter_self,
          inter_eq_right.mpr (Icc_subset_Icc_right (ht_mono (Nat.le_succ m))),
          inter_eq_right.mpr (Icc_subset_Icc_left (ht_mono (Nat.zero_le m)))] at hsp
        exact hsp
    have htoReal_sum : (∑ j ∈ Finset.range (2 * n), V j) =
        (∑ j ∈ Finset.range (2 * n), eVariationOn g (Icc (t j) (t (j + 1)))).toReal := by
      rw [ENNReal.toReal_sum fun j hj => hV_fin j (Finset.mem_range.mp hj)]
    rw [htoReal_sum, hvar_add (2 * n) le_rfl]
    have h0 : t 0 = a0 := by simp [t]
    rw [h0, ht_2n, periodic_eVariationOn_eq hper a0]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (abelKernel_cos_eVariationOn_le hδ hδr hr0)).trans
      (by rw [ENNReal.toReal_ofReal (by linarith [abelMax_pos hδ hδr])])
  -- Combine per-arc bounds
  have hθ_eq : ∀ c : Fin n, t (2 * c.val + 1) = θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ) := by
    intro c
    dsimp only [t, a0]; push_cast; field_simp [hn_pos.ne']; ring
  calc
    |(1 / (n : ℝ)) * (∑ c : Fin n, g (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))) - abelRamp r δ r₀|
        = |∑ c : Fin n, ((1 / (n : ℝ)) * g (t (2 * c.val + 1)) -
            (1 / (2 * Real.pi)) * ∫ θ in t (2 * c.val)..t (2 * c.val + 2), g θ)| := by
          rw [hramp_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun c _ => by rw [hθ_eq c]
    _ ≤ ∑ c : Fin n, |(1 / (n : ℝ)) * g (t (2 * c.val + 1)) -
          (1 / (2 * Real.pi)) * ∫ θ in t (2 * c.val)..t (2 * c.val + 2), g θ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin n, (1 / (2 * (n : ℝ))) * (V (2 * c.val) + V (2 * c.val + 1)) :=
          Finset.sum_le_sum fun c _ => harc_bound c
    _ = (1 / (2 * (n : ℝ))) * ∑ c : Fin n, (V (2 * c.val) + V (2 * c.val + 1)) := by
          rw [← Finset.mul_sum]
    _ ≤ (1 / (2 * (n : ℝ))) * (4 * abelMax r δ) :=
          mul_le_mul_of_nonneg_left hsum_V (by positivity)
    _ = 2 * abelMax r δ / (n : ℝ) := by ring

/-- **Lemma 2, Eq. (`eq:abel-ub`)**: Upper bound on `Pr[|û(f)| ≥ r]` via `E[Φ_{r,δ}(Re(û(f)))]`. -/
theorem abel_upper_bound {n w : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hden : 2 * abelMax r δ < (n : ℝ)) :
    probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) ≤
      expectSingle n w (fun S => abelKernel r δ (fourierCoeff n f S).re) /
        (1 - 2 * abelMax r δ / (n : ℝ)) := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1sub : 0 < 1 - 2 * abelMax r δ / (n : ℝ) := by
    rw [sub_pos, div_lt_one hnR]; exact hden
  rw [le_div_iff₀ h1sub, phase_shift_single hf (abelKernel r δ)]
  unfold probSingle
  rw [mul_comm (expectSingle n w _), ← expectSingle_mul_const]
  refine expectSingle_mono fun S _ => ?_
  set r₀ : ℝ := ‖fourierCoeff n f S‖
  set θ₀ : ℝ := Complex.arg (fourierCoeff n f S)
  have hD_nn : 0 ≤ (1 / (n : ℝ)) * ∑ c : Fin n,
      abelKernel r δ (r₀ * Real.cos (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => abelKernel_nonneg hδ hδr _)
  split_ifs with hr
  · rw [mul_one]
    have herr := abel_midpoint_error hn_pos hδ hδr (norm_nonneg (fourierCoeff n f S)) θ₀
    have hramp : abelRamp r δ r₀ = 1 := by
      unfold abelRamp
      have h1 : ¬ r₀ ≤ r - δ := by linarith
      simp only [h1, ↓reduceIte]
      split_ifs with h2
      · have heq : r₀ = r := le_antisymm h2 hr
        rw [heq]; field_simp [hδ.ne']; ring
      · rfl
    rw [hramp, abs_le] at herr
    linarith [herr.1]
  · rw [mul_zero]
    exact hD_nn

/-- **Lemma 2, Eq. (`eq:abel-lb`)**: Lower bound on `Pr[|û(f)| ≥ r]` via `E[Φ_{r+δ,δ}(Re(û(f)))]`. -/
theorem abel_lower_bound {n w : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    expectSingle n w (fun S => abelKernel (r + δ) δ (fourierCoeff n f S).re) /
        (1 + 2 * abelMax (r + δ) δ / (n : ℝ)) ≤
      probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hδr : δ < r + δ := by linarith
  have h1add : 0 < 1 + 2 * abelMax (r + δ) δ / (n : ℝ) := by
    have := abelMax_pos hδ hδr; positivity
  rw [div_le_iff₀ h1add, phase_shift_single hf (abelKernel (r + δ) δ)]
  unfold probSingle
  rw [mul_comm (expectSingle n w _), ← expectSingle_mul_const]
  refine expectSingle_mono fun S _ => ?_
  set r₀ : ℝ := ‖fourierCoeff n f S‖
  set θ₀ : ℝ := Complex.arg (fourierCoeff n f S)
  split_ifs with hge
  · rw [mul_one]
    have herr := abel_midpoint_error hn_pos hδ hδr (norm_nonneg (fourierCoeff n f S)) θ₀
    have hramp_le : abelRamp (r + δ) δ r₀ ≤ 1 := by
      unfold abelRamp
      split_ifs with h1 h2
      · norm_num
      · rw [div_le_one hδ]; linarith
      · exact le_rfl
    rw [abs_le] at herr
    linarith [herr.2]
  · push Not at hge
    rw [mul_zero]
    have hzero : ∀ c : Fin n,
        abelKernel (r + δ) δ (r₀ * Real.cos (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ))) = 0 := fun c =>
      abelKernel_of_le (by
        have h1 : r₀ * Real.cos (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)) ≤ r₀ := by
          nlinarith [Real.cos_le_one (θ₀ + 2 * Real.pi * (c.val : ℝ) / (n : ℝ)), norm_nonneg (fourierCoeff n f S)]
        linarith)
    simp [hzero]

/-- Combined Lemma 2 + Lemma 3(1) corollary: quantized envelopes directly bound
`Pr[|û(f)| ≥ r]` from both sides. -/
theorem abel_quantized_bounds {n w L : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {m : ZMod n → ℤ} {δ_c : ℝ} (hq : CosQuant n f L m δ_c)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    expectSingle n w (fun S =>
        unimodalEnvLo (abelKernel (r + δ) δ) ((w : ℝ) * δ_c) ((quantSum m S : ℝ) / (L : ℝ))) /
        (1 + 2 * abelMax (r + δ) δ / (n : ℝ)) ≤
      probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) ∧
    (δ < r → 2 * abelMax r δ < (n : ℝ) →
      probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) ≤
        expectSingle n w (fun S =>
          unimodalEnvHi (abelKernel r δ) r (abelMax r δ) ((w : ℝ) * δ_c) ((quantSum m S : ℝ) / (L : ℝ))) /
          (1 - 2 * abelMax r δ / (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime n).pos
  constructor
  · have hδr' : δ < r + δ := by linarith
    have h1add : 0 < 1 + 2 * abelMax (r + δ) δ / (n : ℝ) := by
      have := abelMax_pos hδ hδr'; positivity
    have henv := (quantized_envelope_bounds (w := w) hq
      (fun a b hab hbr => abelKernel_mono_left hδ hδr' hab hbr)
      (fun a b hra hab => abelKernel_anti_right hδ hδr' hra hab)
      (fun z => abelKernel_le_abelMax hδ hδr' z)).1
    exact (div_le_div_of_nonneg_right henv h1add.le).trans (abel_lower_bound hf hr hδ)
  · intro hδr hden
    have h1sub : 0 < 1 - 2 * abelMax r δ / (n : ℝ) := by
      rw [sub_pos, div_lt_one hnR]; exact hden
    have henv := (quantized_envelope_bounds (w := w) hq
      (fun a b hab hbr => abelKernel_mono_left hδ hδr hab hbr)
      (fun a b hra hab => abelKernel_anti_right hδ hδr hra hab)
      (fun z => abelKernel_le_abelMax hδ hδr z)).2
    exact (abel_upper_bound hf hδ hδr hden).trans (div_le_div_of_nonneg_right henv h1sub.le)

end FourierBounds
