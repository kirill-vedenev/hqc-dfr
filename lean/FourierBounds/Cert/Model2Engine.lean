module

public import FourierBounds.Model2
public import FourierBounds.Cert.Kronecker
public import Mathlib.Analysis.Convex.Deriv

/-!
# Certified Model 2 Upper-Bound Verification Engine

Implements `Model2Cert` and `verifyModel2Cert : Model2Cert → Bool`, certifying
`probModel2 n w wr f (threshA n w wr η) ≤ 2 ^ (-(targetQ : ℝ) / 100)` universally over all
`f : ZMod n, f ≠ 0` (for prime `n ≥ 9`) via:
1. Exact 1D Kronecker-packed DP lower bound on `PW n w wr` (`Plan1D.verified`).
2. Convexity of `c ↦ log M_H(T e^{κ c})` + degree-8 polynomial chord verification on `[-1, 1]`.
3. Monotonicity of `num(z)` and `M_H(z)` + degree-8 polynomial lower bound on `s(c)`.
4. Closed-form cosine power sums over `ZMod n` (`cos_pow_sum_zmod`).
5. Gaussian-integral bounds on `e^{-S₀} I₀(S₀)` and `1 / I₀(κ A)` (`Model2.lean`).
-/

@[expose] public section

namespace FourierBounds.Cert

open Finset

/-! ### Fast Hypergeometric Weights & Certified `PW` Lower Bound -/

/-- Kernel-friendly hypergeometric numerator `C(wr, k) * C(n - wr, w - k)` via `combIter`. -/
def hypWeightFast (n w wr k : ℕ) : ℕ :=
  combIter wr k * combIter (n - wr) (w - k)

lemma hypWeightFast_eq (n w wr k : ℕ) : hypWeightFast n w wr k = hypWeight n w wr k := by
  unfold hypWeightFast hypWeight
  rw [combIter_eq_choose, combIter_eq_choose]

lemma hypProb_nonneg (n w wr k : ℕ) : 0 ≤ hypProb n w wr k := by
  unfold hypProb; positivity

/-- Vandermonde identity: `∑_{k=0}^{min w wr} hypProb n w wr k = 1` when `w ≤ n` and `wr ≤ n`. -/
lemma hypProb_sum_one {n w wr : ℕ} (hw : w ≤ n) (hwr : wr ≤ n) :
    ∑ k : Fin (min w wr + 1), hypProb n w wr k.val = 1 := by
  unfold hypProb hypWeight
  rw [← Finset.sum_div]
  have hden_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw)
  rw [div_eq_one_iff_eq hden_pos.ne']
  have hvand : ∑ k ∈ Finset.range (min w wr + 1), wr.choose k * (n - wr).choose (w - k) = n.choose w := by
    have h1 := Nat.add_choose_eq wr (n - wr) w
    rw [Nat.add_sub_of_le hwr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono (by omega : min w wr + 1 ≤ w + 1)) fun k hk hnot => ?_
    have hk' : min w wr < k := by
      simp only [Finset.mem_range] at hk hnot; omega
    have hgt : wr < k := by
      simp only [Finset.mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
  have hfin : ∑ k : Fin (min w wr + 1), ((wr.choose k.val * (n - wr).choose (w - k.val) : ℕ) : ℝ) =
      ((∑ k ∈ Finset.range (min w wr + 1), wr.choose k * (n - wr).choose (w - k) : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ((wr.choose k * (n - wr).choose (w - k) : ℕ) : ℝ)), Nat.cast_sum]
  rw [hfin, hvand]

/-- Certified `PW n w wr` lower-bound verifier using 1D Kronecker-packed DP. -/
def verifyPW (n w wr : ℕ) (plan : Plan1D) (target : ℕ) : Bool :=
  let den := combIter n w
  decide (0 < den) &&
  plan.verify (leaf1D (min w wr + 1) den (hypWeightFast n w wr)) n (w * wr) target

theorem verifyPW_sound {n w wr : ℕ} [NeZero n] (hw : w ≤ n) (hwr : wr ≤ n)
    {plan : Plan1D} {target : ℕ} (hc : verifyPW n w wr plan target = true) :
    (target : ℝ) / (unit64 : ℝ) ≤ PW n w wr := by
  unfold verifyPW at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hden, hplan⟩ := hc
  rw [← iidSumProb_eq_PW n w wr]
  refine plan.verified (fun k => hypProb_nonneg n w wr k.val) (hypProb_sum_one hw hwr) ?_ hplan
  refine leaf1D_lower (fun k => hypProb_nonneg n w wr k.val) hden ?_ ?_
  · intro i _
    rw [hypWeightFast_eq, combIter_eq_choose]; rfl
  · intro i hi
    rw [hypWeightFast_eq, combIter_eq_choose]
    have hsum : ∑ k ∈ Finset.range (min w wr + 1), hypWeight n w wr k = n.choose w := by
      have h1 := hypProb_sum_one hw hwr
      unfold hypProb at h1
      rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_pos.mpr (Nat.choose_pos hw)).ne',
        Fin.sum_univ_eq_sum_range (fun k => (hypWeight n w wr k : ℝ))] at h1
      exact_mod_cast h1
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

/-! ### Convexity of `c ↦ log M_H(T e^{κ c})` and Monotonicity of `M_H`, `num` -/

lemma M_H_pos {n w wr : ℕ} (hw : w ≤ n) (hwr : wr ≤ n) {z : ℝ} (hz : 0 < z) :
    0 < M_H n w wr z := by
  unfold M_H
  have hsum : ∑ k : Fin (min w wr + 1), hypProb n w wr k.val = 1 := hypProb_sum_one hw hwr
  have hex : ∃ k : Fin (min w wr + 1), 0 < hypProb n w wr k.val := by
    by_contra hall; push Not at hall
    have h0 : ∑ k : Fin (min w wr + 1), hypProb n w wr k.val ≤ 0 :=
      Finset.sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k0, hk0⟩ := hex
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hypProb_nonneg n w wr k.val) (pow_nonneg hz.le _))
    ⟨k0, Finset.mem_univ _, mul_pos hk0 (pow_pos hz _)⟩

lemma M_H_mono {n w wr : ℕ} {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h12 : z₁ ≤ z₂) :
    M_H n w wr z₁ ≤ M_H n w wr z₂ := by
  unfold M_H
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁ h12 k.val) (hypProb_nonneg n w wr k.val)

/-- Numerator of `s_j(z) = num(z) / M_H(z)^2`. -/
noncomputable def sjNum (n w wr : ℕ) (z : ℝ) : ℝ :=
  ∑ k : Fin (min w wr),
    hypProb n w wr k.val * hypProb n w wr (k.val + 1) * z ^ (2 * k.val + 1)

lemma sjNum_nonneg {n w wr : ℕ} {z : ℝ} (hz : 0 ≤ z) : 0 ≤ sjNum n w wr z :=
  Finset.sum_nonneg fun k _ => by
    have h1 := hypProb_nonneg n w wr k.val
    have h2 := hypProb_nonneg n w wr (k.val + 1)
    positivity

lemma sjNum_mono {n w wr : ℕ} {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h12 : z₁ ≤ z₂) :
    sjNum n w wr z₁ ≤ sjNum n w wr z₂ := by
  unfold sjNum
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := hypProb_nonneg n w wr k.val
  have h2 := hypProb_nonneg n w wr (k.val + 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁ h12 (2 * k.val + 1)) (mul_nonneg h1 h2)

/-- Full convexity of `c ↦ log M_H(T e^{κ c})` via weighted AM-GM (`geom_mean_le_arith_mean2_weighted`). -/
theorem log_MH_convex {n w wr : ℕ} (hw : w ≤ n) (hwr : wr ≤ n) {κ T : ℝ} (hT : 0 < T)
    {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (M_H n w wr (T * Real.exp (κ * ((1 - t) * a + t * b)))) ≤
      (1 - t) * Real.log (M_H n w wr (T * Real.exp (κ * a))) +
      t * Real.log (M_H n w wr (T * Real.exp (κ * b))) := by
  set za := T * Real.exp (κ * a)
  set zb := T * Real.exp (κ * b)
  set zt := T * Real.exp (κ * ((1 - t) * a + t * b))
  have hza : 0 < za := by positivity
  have hzb : 0 < zb := by positivity
  have hzt : 0 < zt := by positivity
  set Ma := M_H n w wr za
  set Mb := M_H n w wr zb
  set Mt := M_H n w wr zt
  have hMa : 0 < Ma := M_H_pos hw hwr hza
  have hMb : 0 < Mb := M_H_pos hw hwr hzb
  have hMt : 0 < Mt := M_H_pos hw hwr hzt
  have hz_eq : zt = za ^ (1 - t) * zb ^ t := by
    dsimp only [zt, za, zb]
    rw [Real.mul_rpow hT.le (Real.exp_pos _).le, Real.mul_rpow hT.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hT,
      sub_add_cancel, Real.rpow_one, ← Real.exp_add]
    congr 2; ring
  have hratio : Mt / (Ma ^ (1 - t) * Mb ^ t) ≤ 1 := by
    have hsum : Mt / (Ma ^ (1 - t) * Mb ^ t) =
        ∑ k : Fin (min w wr + 1),
          (hypProb n w wr k.val * za ^ k.val / Ma) ^ (1 - t) *
          (hypProb n w wr k.val * zb ^ k.val / Mb) ^ t := by
      dsimp only [Mt]; unfold M_H
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hp := hypProb_nonneg n w wr k.val
      rw [Real.div_rpow (mul_nonneg hp (pow_nonneg hza.le _)) hMa.le,
        Real.div_rpow (mul_nonneg hp (pow_nonneg hzb.le _)) hMb.le,
        div_mul_div_comm]
      congr 1
      rw [Real.mul_rpow hp (pow_nonneg hza.le _), Real.mul_rpow hp (pow_nonneg hzb.le _),
        mul_mul_mul_comm, ← Real.rpow_add' hp (by norm_num : (1 - t) + t ≠ 0),
        sub_add_cancel, Real.rpow_one, hz_eq, mul_pow,
        ← Real.rpow_natCast (za ^ (1 - t)) k.val, ← Real.rpow_mul hza.le,
        ← Real.rpow_natCast (zb ^ t) k.val, ← Real.rpow_mul hzb.le,
        ← Real.rpow_natCast za k.val, ← Real.rpow_mul hza.le,
        ← Real.rpow_natCast zb k.val, ← Real.rpow_mul hzb.le,
        mul_comm (1 - t) (k.val : ℝ), mul_comm t (k.val : ℝ)]
    rw [hsum]
    calc ∑ k : Fin (min w wr + 1),
          (hypProb n w wr k.val * za ^ k.val / Ma) ^ (1 - t) *
          (hypProb n w wr k.val * zb ^ k.val / Mb) ^ t
        ≤ ∑ k : Fin (min w wr + 1),
          ((1 - t) * (hypProb n w wr k.val * za ^ k.val / Ma) +
           t * (hypProb n w wr k.val * zb ^ k.val / Mb)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0
            (div_nonneg (mul_nonneg (hypProb_nonneg _ _ _ _) (pow_nonneg hza.le _)) hMa.le)
            (div_nonneg (mul_nonneg (hypProb_nonneg _ _ _ _) (pow_nonneg hzb.le _)) hMb.le)
            (by ring)
      _ = (1 - t) * (∑ k : Fin (min w wr + 1), hypProb n w wr k.val * za ^ k.val / Ma) +
          t * (∑ k : Fin (min w wr + 1), hypProb n w wr k.val * zb ^ k.val / Mb) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - t) * 1 + t * 1 := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          have h1 : (∑ k : Fin (min w wr + 1), hypProb n w wr k.val * za ^ k.val) / Ma = 1 :=
            div_self hMa.ne'
          have h2 : (∑ k : Fin (min w wr + 1), hypProb n w wr k.val * zb ^ k.val) / Mb = 1 :=
            div_self hMb.ne'
          rw [h1, h2]
      _ = 1 := by ring
  have hle : Mt ≤ Ma ^ (1 - t) * Mb ^ t := (div_le_one (by positivity)).mp hratio
  calc Real.log Mt ≤ Real.log (Ma ^ (1 - t) * Mb ^ t) := Real.log_le_log hMt hle
    _ = Real.log (Ma ^ (1 - t)) + Real.log (Mb ^ t) := Real.log_mul (by positivity) (by positivity)
    _ = (1 - t) * Real.log Ma + t * Real.log Mb := by
        rw [Real.log_rpow hMa, Real.log_rpow hMb]

/-! ### Degree-8 Polynomial Evaluation, Chord Bounds, and Cosine Power Sums -/

/-- Degree-8 polynomial evaluation over `ℝ`. -/
noncomputable def evalPoly (p : Fin 9 → ℚ) (x : ℝ) : ℝ :=
  ∑ r : Fin 9, (p r : ℝ) * x ^ r.val

/-- Kernel-friendly Horner rational evaluation of a degree-8 polynomial. -/
def evalPolyQ (p : Fin 9 → ℚ) (x : ℚ) : ℚ :=
  ((((((((p 8 * x + p 7) * x + p 6) * x + p 5) * x + p 4) * x + p 3) * x + p 2) * x + p 1) * x + p 0)

lemma evalPolyQ_eq (p : Fin 9 → ℚ) (x : ℚ) : (evalPolyQ p x : ℝ) = evalPoly p (x : ℝ) := by
  unfold evalPolyQ evalPoly
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  push_cast; ring

/-- Second derivative of `evalPoly p`. -/
noncomputable def evalPolyD2 (p : Fin 9 → ℚ) (x : ℝ) : ℝ :=
  ∑ r : Fin 9, (p r : ℝ) * (r.val : ℝ) * ((r.val - 1 : ℕ) : ℝ) * x ^ (r.val - 2)

/-- Computable upper bound on `|P''(c)|` for `c ∈ [a, b]` using `R = max |a| |b|`. -/
def polyD2BoundQ (p : Fin 9 → ℚ) (a b : ℚ) : ℚ :=
  let R := max |a| |b|
  sumUp (fun r => if hr : 2 ≤ r ∧ r < 9 then
    |p ⟨r, hr.2⟩| * (r : ℚ) * ((r - 1 : ℕ) : ℚ) * R ^ (r - 2) else 0) 9

lemma abs_evalPolyD2_le (p : Fin 9 → ℚ) {a b : ℚ} {c : ℝ}
    (hca : (a : ℝ) ≤ c) (hcb : c ≤ (b : ℝ)) :
    |evalPolyD2 p c| ≤ (polyD2BoundQ p a b : ℝ) := by
  set R : ℚ := max |a| |b|
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (abs_nonneg a) (le_max_left |a| |b|)
  have hc_le : |c| ≤ (R : ℝ) := by
    rw [abs_le]
    have ha : -(R : ℝ) ≤ (a : ℝ) := by
      have h1 : |a| ≤ R := le_max_left _ _
      have h2 := (abs_le.mp h1).1
      exact_mod_cast h2
    have hb : (b : ℝ) ≤ (R : ℝ) := by
      have h1 : |b| ≤ R := le_max_right _ _
      have h2 := (abs_le.mp h1).2
      exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  unfold evalPolyD2 polyD2BoundQ
  dsimp only
  rw [sumUp_eq, Rat.cast_sum]
  have hrew : ∑ r : Fin 9, (p r : ℝ) * (r.val : ℝ) * ((r.val - 1 : ℕ) : ℝ) * c ^ (r.val - 2) =
      ∑ r : Fin 9, if hr : r.val < 9 then (p ⟨r.val, hr⟩ : ℝ) * (r.val : ℝ) * ((r.val - 1 : ℕ) : ℝ) * c ^ (r.val - 2) else 0 :=
    Finset.sum_congr rfl fun r _ => by simp [r.isLt]
  rw [hrew, Fin.sum_univ_eq_sum_range (fun r => if hr : r < 9 then (p ⟨r, hr⟩ : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) * c ^ (r - 2) else 0)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hr' : r < 9 := Finset.mem_range.mp hr
  simp only [hr', ↓reduceDIte]
  by_cases h2 : 2 ≤ r
  · simp only [h2, and_self, ↓reduceDIte]
    have hR_eq : ((max |a| |b| : ℚ) : ℝ) = (R : ℝ) := rfl
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_abs, Rat.cast_natCast, Rat.cast_natCast, hR_eq]
    rw [abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r - 1))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc_le (r - 2)) (by positivity)
  · have h01 : r = 0 ∨ r = 1 := by omega
    rcases h01 with rfl | rfl <;> simp

lemma hasDerivAt_evalPoly (p : Fin 9 → ℚ) (x : ℝ) :
    HasDerivAt (evalPoly p) (∑ r : Fin 9, (p r : ℝ) * (r.val : ℝ) * x ^ (r.val - 1)) x := by
  unfold evalPoly
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 9)))
    (A := fun r : Fin 9 => fun y : ℝ => (p r : ℝ) * y ^ r.val)
    (A' := fun r : Fin 9 => (p r : ℝ) * (r.val : ℝ) * x ^ (r.val - 1))
    (x := x) fun r _ => by
      convert (hasDerivAt_pow r.val x).const_mul (p r : ℝ) using 1
      ring
  exact h

lemma hasDerivAt_evalPoly_deriv (p : Fin 9 → ℚ) (x : ℝ) :
    HasDerivAt (fun y => ∑ r : Fin 9, (p r : ℝ) * (r.val : ℝ) * y ^ (r.val - 1))
      (evalPolyD2 p x) x := by
  unfold evalPolyD2
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 9)))
    (A := fun r : Fin 9 => fun y : ℝ => (p r : ℝ) * (r.val : ℝ) * y ^ (r.val - 1))
    (A' := fun r : Fin 9 => (p r : ℝ) * (r.val : ℝ) * ((r.val - 1 : ℕ) : ℝ) * x ^ (r.val - 2))
    (x := x) fun r _ => by
      convert (hasDerivAt_pow (r.val - 1) x).const_mul ((p r : ℝ) * (r.val : ℝ)) using 1
      have hsub : r.val - 1 - 1 = r.val - 2 := by omega
      rw [hsub]; ring
  exact h

/-- Polynomial chord error bound: if `|P''(c)| ≤ M` on `[a, b]`, then `P(c)` differs from its
chord on `[a, b]` by at most `(M / 8) * (b - a)^2`. -/
theorem poly_chord_bounds (p : Fin 9 → ℚ) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hD2 : ∀ c ∈ Set.Icc a b, |evalPolyD2 p c| ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let c := (1 - t) * a + t * b
    let chord := (1 - t) * evalPoly p a + t * evalPoly p b
    chord - (M / 8) * (b - a) ^ 2 ≤ evalPoly p c ∧
    evalPoly p c ≤ chord + (M / 8) * (b - a) ^ 2 := by
  intro c chord
  by_cases heq : a = b
  · subst heq
    have hc : c = a := by dsimp only [c]; ring
    have hch : chord = evalPoly p a := by dsimp only [chord]; ring
    rw [hc, hch, sub_self]; norm_num
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hquad_le : (c - a) * (b - c) ≤ (b - a) ^ 2 / 4 := by
    have h1 : (b - a) ^ 2 / 4 - (c - a) * (b - c) = (c - (a + b) / 2) ^ 2 := by ring
    linarith [sq_nonneg (c - (a + b) / 2)]
  -- Helper: if `f` has `f(a) = f(b) = 0` and `f'' ≥ 0` on `[a, b]`, then `f(c) ≤ 0`.
  have hconv_neg : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      s * (evalPoly p c - chord) ≤ (M / 2) * (c - a) * (b - c) := by
    intro s hs
    let slope := (evalPoly p b - evalPoly p a) / (b - a)
    let f : ℝ → ℝ := fun x => s * (evalPoly p x - (evalPoly p a + slope * (x - a))) - (M / 2) * (x - a) * (b - x)
    let f' : ℝ → ℝ := fun x =>
      s * ((∑ r : Fin 9, (p r : ℝ) * (r.val : ℝ) * x ^ (r.val - 1)) - slope) - (M / 2) * (b + a - 2 * x)
    let f'' : ℝ → ℝ := fun x => s * evalPolyD2 p x + M
    have hf1 : ∀ x, HasDerivAt f (f' x) x := fun x => by
      have h1 : HasDerivAt (fun x => evalPoly p a + slope * (x - a)) slope x := by
        convert (hasDerivAt_const x (evalPoly p a)).add
          (((hasDerivAt_id' x).sub (hasDerivAt_const x a)).const_mul slope) using 1; ring
      have h2 : HasDerivAt (fun x => (M / 2) * (x - a) * (b - x)) ((M / 2) * (b + a - 2 * x)) x := by
        have ha' : HasDerivAt (fun x => (M / 2) * (x - a)) (M / 2) x := by
          convert ((hasDerivAt_id' x).sub (hasDerivAt_const x a)).const_mul (M / 2) using 1; ring
        have hb' : HasDerivAt (fun x => b - x) (-1) x := by
          convert (hasDerivAt_const x b).sub (hasDerivAt_id' x) using 1; ring
        convert ha'.mul hb' using 1; ring
      exact (((hasDerivAt_evalPoly p x).sub h1).const_mul s).sub h2
    have hf2 : ∀ x, HasDerivAt f' (f'' x) x := fun x => by
      have h1 : HasDerivAt (fun x => (M / 2) * (b + a - 2 * x)) (-M) x := by
        have hlin : HasDerivAt (fun x => b + a - 2 * x) (-2) x := by
          convert (hasDerivAt_const x (b + a)).sub ((hasDerivAt_id' x).const_mul 2) using 1; ring
        convert hlin.const_mul (M / 2) using 1; ring
      convert (((hasDerivAt_evalPoly_deriv p x).sub (hasDerivAt_const x slope)).const_mul s).sub h1 using 1
      dsimp only [f'']; ring
    have hf_conv : ConvexOn ℝ (Set.Icc a b) f := by
      have hfun : deriv f = f' := funext fun y => (hf1 y).deriv
      refine convexOn_of_deriv2_nonneg (convex_Icc a b)
        (fun x _ => (hf1 x).continuousAt.continuousWithinAt)
        (fun x _ => (hf1 x).differentiableAt.differentiableWithinAt)
        (by rw [hfun]; exact fun x _ => (hf2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' : x ∈ Set.Icc a b := interior_subset hx
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hfun, (hf2 x).deriv]
      have hd2 := abs_le.mp (hD2 x hx')
      rcases hs with rfl | rfl <;> dsimp only [f''] <;> linarith
    have hfa : f a = 0 := by simp [f]
    have hfb : f b = 0 := by
      dsimp only [f, slope]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hba]; ring
    have hfc := hf_conv.2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, hfa, hfb, mul_zero, add_zero] at hfc
    have hch_eq : evalPoly p a + slope * (c - a) = chord := by
      dsimp only [c, chord, slope]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hba]; ring
    have hfc' : s * (evalPoly p c - (evalPoly p a + slope * (c - a))) - (M / 2) * (c - a) * (b - c) ≤ 0 := hfc
    rw [hch_eq] at hfc'
    linarith
  have h1 := hconv_neg (-1) (Or.inr rfl)
  have h2 := hconv_neg 1 (Or.inl rfl)
  have hMquad : (M / 2) * (c - a) * (b - c) ≤ (M / 8) * (b - a) ^ 2 := by nlinarith
  constructor <;> linarith

/-- Exact rational average `(1/n) ∑_{j ∈ ZMod n} P(cos(2π f j / n))` for degree-8 `P`. -/
def polyCosAvgQ (p : Fin 9 → ℚ) : ℚ :=
  p 0 + p 2 * (1 / 2) + p 4 * (3 / 8) + p 6 * (5 / 16) + p 8 * (35 / 128)

theorem sum_evalPoly_cos_zmod {n : ℕ} [Fact (Nat.Prime n)] (hn : 9 ≤ n)
    {f : ZMod n} (hf : f ≠ 0) (p : Fin 9 → ℚ) :
    ∑ j : ZMod n, evalPoly p (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))) =
      (n : ℝ) * (polyCosAvgQ p : ℝ) := by
  unfold evalPoly
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin 9,
      (∑ j : ZMod n, (p r : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)) ^ r.val) =
      (p r : ℝ) * (if Even r.val then (n : ℝ) * ((r.val.choose (r.val / 2) : ℝ) / (4 : ℝ) ^ (r.val / 2)) else 0) := by
    intro r
    rw [← Finset.mul_sum, cos_pow_sum_zmod hf (by omega : r.val < n)]
    split_ifs <;> ring
  simp_rw [hterm]
  unfold polyCosAvgQ
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  norm_num [Nat.choose, Nat.even_iff]
  ring

/-! ### Stepped Dyadic Evaluators for `M_H` and `sjNum` -/

/-- Helper loop for `evalMHHi`. -/
def evalMHHiGo (hypNums : ℕ → ℕ) (zHi : Dyad) : ℕ → ℕ → Dyad → Dyad → Dyad
  | 0, _, _, acc => acc
  | rem + 1, k, zPow, acc =>
    let term := (Dyad.ofNat (hypNums k)).mulHi 64 zPow
    evalMHHiGo hypNums zHi rem (k + 1) (zPow.mulHi 64 zHi) (acc.addHi 64 term)

/-- Evaluates `M_H(z)` from above using `Dyad.mulHi`/`addHi` across `k = 0..d`. -/
def evalMHHi (d : ℕ) (hypNums : ℕ → ℕ) (den : ℕ) (zHi : Dyad) : Dyad :=
  (evalMHHiGo hypNums zHi (d + 1) 0 Dyad.one Dyad.zero).divHi 64 (Dyad.ofNat den)

/-- Helper loop for `evalSjNumLo`. -/
def evalSjNumLoGo (hypNums : ℕ → ℕ) (zSq : Dyad) : ℕ → ℕ → Dyad → Dyad → Dyad
  | 0, _, _, acc => acc
  | rem + 1, k, zPow, acc =>
    let w := Dyad.ofNat (hypNums k * hypNums (k + 1))
    let term := w.mulLo 64 zPow
    evalSjNumLoGo hypNums zSq rem (k + 1) (zPow.mulLo 64 zSq) (acc.addLo 64 term)

/-- Evaluates `sjNum(z)` from below using `Dyad.mulLo`/`addLo` across `k = 0..d-1`. -/
def evalSjNumLo (d : ℕ) (hypNums : ℕ → ℕ) (den : ℕ) (zLo : Dyad) : Dyad :=
  let zSq := zLo.mulLo 64 zLo
  let denSq := Dyad.ofNat (den * den)
  (evalSjNumLoGo hypNums zSq d 0 zLo Dyad.zero).divLo 64 denSq

lemma evalMHHi_ge {n w wr : ℕ} (hw : w ≤ n) {z : ℝ} (hz : 0 ≤ z) {zHi : Dyad} (hzHi : z ≤ zHi.val) :
    M_H n w wr z ≤ (evalMHHi (min w wr) (hypWeightFast n w wr) (combIter n w) zHi).val := by
  unfold evalMHHi
  have hgo : ∀ (rem k : ℕ) (zPow acc : Dyad),
      z ^ k ≤ zPow.val →
      (∑ i ∈ Finset.range rem, (hypWeightFast n w wr (k + i) : ℝ) * z ^ (k + i)) + acc.val ≤
        (evalMHHiGo (hypWeightFast n w wr) zHi rem k zPow acc).val := by
    intro rem
    induction rem with
    | zero => intro k zPow acc _; simp [evalMHHiGo]
    | succ rem ih =>
      intro k zPow acc hzPow
      dsimp only [evalMHHiGo]
      have hzPow_next : z ^ (k + 1) ≤ (zPow.mulHi 64 zHi).val := by
        rw [pow_succ]
        exact (mul_le_mul hzPow hzHi hz (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 zPow zHi)
      have hterm : (hypWeightFast n w wr k : ℝ) * z ^ k ≤
          ((Dyad.ofNat (hypWeightFast n w wr k)).mulHi 64 zPow).val := by
        have hof : (Dyad.ofNat (hypWeightFast n w wr k)).val = (hypWeightFast n w wr k : ℝ) := by
          simp [Dyad.ofNat, Dyad.val]
        rw [← hof]
        exact (mul_le_mul_of_nonneg_left hzPow (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
      have hacc : acc.val + (hypWeightFast n w wr k : ℝ) * z ^ k ≤
          (acc.addHi 64 ((Dyad.ofNat (hypWeightFast n w wr k)).mulHi 64 zPow)).val :=
        (add_le_add_right hterm acc.val).trans (Dyad.val_le_addHi 64 acc _)
      have hstep := ih (k + 1) (zPow.mulHi 64 zHi)
        (acc.addHi 64 ((Dyad.ofNat (hypWeightFast n w wr k)).mulHi 64 zPow)) hzPow_next
      rw [Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range rem, (hypWeightFast n w wr (k + (i + 1)) : ℝ) * z ^ (k + (i + 1)) =
          ∑ i ∈ Finset.range rem, (hypWeightFast n w wr (k + 1 + i) : ℝ) * z ^ (k + 1 + i) :=
        Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
      rw [hshift]
      simp only [Nat.add_zero]
      linarith
  have hnum := hgo (min w wr + 1) 0 Dyad.one Dyad.zero (by simp [Dyad.one, Dyad.val])
  simp only [Nat.zero_add, Dyad.zero, Dyad.val, Nat.cast_zero, zero_mul, add_zero] at hnum
  have hden_ne : (Dyad.ofNat (combIter n w)).m ≠ 0 := by
    simp only [Dyad.ofNat, combIter_eq_choose]
    exact (Nat.choose_pos hw).ne'
  have hden_val : (Dyad.ofNat (combIter n w)).val = (n.choose w : ℝ) := by
    simp [Dyad.ofNat, Dyad.val, combIter_eq_choose]
  have hdiv := Dyad.val_le_divHi 64
    (evalMHHiGo (hypWeightFast n w wr) zHi (min w wr + 1) 0 Dyad.one Dyad.zero)
    (Dyad.ofNat (combIter n w)) hden_ne
  rw [hden_val] at hdiv
  refine le_trans ?_ hdiv
  unfold M_H hypProb
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (hypWeight n w wr k : ℝ) * z ^ k)]
  gcongr
  have hcongr : ∑ k ∈ Finset.range (min w wr + 1), (hypWeight n w wr k : ℝ) * z ^ k =
      ∑ k ∈ Finset.range (min w wr + 1), (hypWeightFast n w wr k : ℝ) * z ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [hypWeightFast_eq]
  rw [hcongr]; exact hnum

lemma evalSjNumLo_le {n w wr : ℕ} (hw : w ≤ n) {z : ℝ} {zLo : Dyad} (hzLo : zLo.val ≤ z) :
    (evalSjNumLo (min w wr) (hypWeightFast n w wr) (combIter n w) zLo).val ≤ sjNum n w wr z := by
  unfold evalSjNumLo
  have hz_nn : 0 ≤ z := zLo.val_nonneg.trans hzLo
  have hzSq : (zLo.mulLo 64 zLo).val ≤ z ^ 2 := by
    rw [sq]
    exact (Dyad.val_mulLo_le 64 zLo zLo).trans (mul_le_mul hzLo hzLo zLo.val_nonneg hz_nn)
  have hgo : ∀ (rem k : ℕ) (zPow acc : Dyad),
      zPow.val ≤ z ^ (2 * k + 1) →
      (evalSjNumLoGo (hypWeightFast n w wr) (zLo.mulLo 64 zLo) rem k zPow acc).val ≤
        acc.val + ∑ i ∈ Finset.range rem,
          (hypWeightFast n w wr (k + i) : ℝ) * (hypWeightFast n w wr (k + i + 1) : ℝ) * z ^ (2 * (k + i) + 1) := by
    intro rem
    induction rem with
    | zero => intro k zPow acc _; simp [evalSjNumLoGo]
    | succ rem ih =>
      intro k zPow acc hzPow
      dsimp only [evalSjNumLoGo]
      have hzPow_next : (zPow.mulLo 64 (zLo.mulLo 64 zLo)).val ≤ z ^ (2 * (k + 1) + 1) := by
        have hpow : z ^ (2 * (k + 1) + 1) = z ^ (2 * k + 1) * z ^ 2 := by ring
        rw [hpow]
        exact (Dyad.val_mulLo_le 64 _ _).trans (mul_le_mul hzPow hzSq (Dyad.val_nonneg _) (pow_nonneg hz_nn _))
      have hterm : ((Dyad.ofNat (hypWeightFast n w wr k * hypWeightFast n w wr (k + 1))).mulLo 64 zPow).val ≤
          (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1) := by
        have hof : (Dyad.ofNat (hypWeightFast n w wr k * hypWeightFast n w wr (k + 1))).val =
            (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) := by
          simp [Dyad.ofNat, Dyad.val]
        exact (Dyad.val_mulLo_le 64 _ _).trans (by rw [hof]; exact mul_le_mul_of_nonneg_left hzPow (by positivity))
      have hacc : (acc.addLo 64 ((Dyad.ofNat (hypWeightFast n w wr k * hypWeightFast n w wr (k + 1))).mulLo 64 zPow)).val ≤
          acc.val + (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1) :=
        (Dyad.val_addLo_le 64 acc _).trans (add_le_add_right hterm acc.val)
      have hstep := ih (k + 1) (zPow.mulLo 64 (zLo.mulLo 64 zLo))
        (acc.addLo 64 ((Dyad.ofNat (hypWeightFast n w wr k * hypWeightFast n w wr (k + 1))).mulLo 64 zPow)) hzPow_next
      rw [Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range rem,
          (hypWeightFast n w wr (k + (i + 1)) : ℝ) * (hypWeightFast n w wr (k + (i + 1) + 1) : ℝ) * z ^ (2 * (k + (i + 1)) + 1) =
          ∑ i ∈ Finset.range rem,
          (hypWeightFast n w wr (k + 1 + i) : ℝ) * (hypWeightFast n w wr (k + 1 + i + 1) : ℝ) * z ^ (2 * (k + 1 + i) + 1) :=
        Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
      rw [hshift]
      simp only [Nat.add_zero]
      linarith
  have hnum := hgo (min w wr) 0 zLo Dyad.zero (by simpa using hzLo)
  have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
  rw [hzero, zero_add] at hnum
  simp only [Nat.zero_add] at hnum
  have hden_ne : (Dyad.ofNat (combIter n w * combIter n w)).m ≠ 0 := by
    simp only [Dyad.ofNat, combIter_eq_choose]
    exact mul_ne_zero (Nat.choose_pos hw).ne' (Nat.choose_pos hw).ne'
  have hden_val : (Dyad.ofNat (combIter n w * combIter n w)).val = ((n.choose w : ℝ) ^ 2) := by
    simp [Dyad.ofNat, Dyad.val, combIter_eq_choose, sq]
  have hdiv := Dyad.val_divLo_le 64
    (evalSjNumLoGo (hypWeightFast n w wr) (zLo.mulLo 64 zLo) (min w wr) 0 zLo Dyad.zero)
    (Dyad.ofNat (combIter n w * combIter n w)) hden_ne
  rw [hden_val] at hdiv
  refine hdiv.trans ?_
  unfold sjNum hypProb
  have hcongr : ∑ k : Fin (min w wr),
      ((hypWeight n w wr k.val : ℝ) / (n.choose w : ℝ)) *
      ((hypWeight n w wr (k.val + 1) : ℝ) / (n.choose w : ℝ)) * z ^ (2 * k.val + 1) =
      (∑ k ∈ Finset.range (min w wr),
        (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1)) /
        ((n.choose w : ℝ) ^ 2) := by
    rw [Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k =>
      ((hypWeight n w wr k : ℝ) / (n.choose w : ℝ)) *
      ((hypWeight n w wr (k + 1) : ℝ) / (n.choose w : ℝ)) * z ^ (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hypWeightFast_eq, hypWeightFast_eq]; ring
  rw [hcongr]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg _)

/-! ### Stepped Grid Verifier for `P` (`log M_H ≤ P`) and `Q` (`Q ≤ s_j`) -/

/-- Build `[f (m - 1), ..., f 0]` structurally (`m` elements in reverse order for Horner). -/
def buildListRev (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => f m :: buildListRev f m

/-- Horner upper bound on `∑_{k < m} f k * z^k + tail * z^m`. -/
def evalMHHiHorner (zHi : Dyad) : List ℕ → Dyad → Dyad
  | [], acc => acc
  | w :: ws, acc => evalMHHiHorner zHi ws ((acc.mulHi 64 zHi).addHi 64 (Dyad.ofNat w))

lemma evalMHHiHorner_ge (f : ℕ → ℕ) {z : ℝ} (hz0 : 0 ≤ z) {zHi : Dyad} (hz : z ≤ zHi.val) :
    ∀ (m : ℕ) (acc : Dyad),
      (∑ k ∈ Finset.range m, (f k : ℝ) * z ^ k) + acc.val * z ^ m ≤
        (evalMHHiHorner zHi (buildListRev f m) acc).val
  | 0, acc => by simp [buildListRev, evalMHHiHorner]
  | m + 1, acc => by
    unfold buildListRev evalMHHiHorner
    have ih := evalMHHiHorner_ge f hz0 hz m ((acc.mulHi 64 zHi).addHi 64 (Dyad.ofNat (f m)))
    have hstep : acc.val * z + (f m : ℝ) ≤ ((acc.mulHi 64 zHi).addHi 64 (Dyad.ofNat (f m))).val := by
      have h1 : acc.val * z ≤ (acc.mulHi 64 zHi).val :=
        (mul_le_mul_of_nonneg_left hz acc.val_nonneg).trans (Dyad.val_le_mulHi 64 acc zHi)
      have h2 : (Dyad.ofNat (f m)).val = (f m : ℝ) := Dyad.val_ofNat _
      exact (add_le_add h1 le_rfl).trans (by rw [← h2]; exact Dyad.val_le_addHi 64 _ _)
    rw [Finset.sum_range_succ]
    calc
      (∑ k ∈ Finset.range m, (f k : ℝ) * z ^ k) + (f m : ℝ) * z ^ m + acc.val * z ^ (m + 1)
          = (∑ k ∈ Finset.range m, (f k : ℝ) * z ^ k) + (acc.val * z + (f m : ℝ)) * z ^ m := by
            rw [pow_succ]; ring
      _ ≤ (∑ k ∈ Finset.range m, (f k : ℝ) * z ^ k) +
            ((acc.mulHi 64 zHi).addHi 64 (Dyad.ofNat (f m))).val * z ^ m :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hstep (pow_nonneg hz0 m))
      _ ≤ _ := ih

lemma evalMHHiGo_ge_general (f : ℕ → ℕ) {z : ℝ} (hz0 : 0 ≤ z) {zHi : Dyad} (hz : z ≤ zHi.val) :
    ∀ (rem k : ℕ) (zPow acc : Dyad),
      z ^ k ≤ zPow.val →
      acc.val + ∑ i ∈ Finset.range rem, (f (k + i) : ℝ) * z ^ (k + i) ≤
        (evalMHHiGo f zHi rem k zPow acc).val
  | 0, _, _, _, _ => by simp [evalMHHiGo]
  | rem + 1, k, zPow, acc, hzPow => by
    unfold evalMHHiGo
    have hzPow_next : z ^ (k + 1) ≤ (zPow.mulHi 64 zHi).val := by
      rw [pow_succ]
      exact (mul_le_mul hzPow hz hz0 zPow.val_nonneg).trans (Dyad.val_le_mulHi 64 zPow zHi)
    have hterm : (f k : ℝ) * z ^ k ≤ ((Dyad.ofNat (f k)).mulHi 64 zPow).val := by
      have hof : (Dyad.ofNat (f k)).val = (f k : ℝ) := Dyad.val_ofNat _
      have hterm1 : (f k : ℝ) * z ^ k ≤ (Dyad.ofNat (f k)).val * zPow.val := by
        rw [hof]; exact mul_le_mul_of_nonneg_left hzPow (Nat.cast_nonneg _)
      exact hterm1.trans (Dyad.val_le_mulHi 64 _ _)
    have hacc : acc.val + (f k : ℝ) * z ^ k ≤ (acc.addHi 64 ((Dyad.ofNat (f k)).mulHi 64 zPow)).val :=
      (add_le_add le_rfl hterm).trans (Dyad.val_le_addHi 64 acc _)
    have ih := evalMHHiGo_ge_general f hz0 hz rem (k + 1) (zPow.mulHi 64 zHi)
      (acc.addHi 64 ((Dyad.ofNat (f k)).mulHi 64 zPow)) hzPow_next
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range rem, (f (k + (i + 1)) : ℝ) * z ^ (k + (i + 1)) =
        ∑ i ∈ Finset.range rem, (f (k + 1 + i) : ℝ) * z ^ (k + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    rw [hshift]; simp only [Nat.add_zero]; linarith

lemma evalMHHiTrunc_ge {n w wr : ℕ} (hw : w ≤ n) {m : ℕ} (hm : m ≤ min w wr + 1)
    {z : ℝ} (hz0 : 0 ≤ z) {zHi zMax : Dyad} (hz : z ≤ zHi.val) (hzMax : z ≤ zMax.val) :
    let hypRev := buildListRev (hypWeightFast n w wr) m
    let tailHi := evalMHHiGo (fun j => hypWeightFast n w wr (m + j)) zMax (min w wr + 1 - m) 0 Dyad.one Dyad.zero
    M_H n w wr z ≤ ((evalMHHiHorner zHi hypRev tailHi).divHi 64 (Dyad.ofNat (combIter n w))).val := by
  intro hypRev tailHi
  have htail : ∑ j ∈ Finset.range (min w wr + 1 - m), (hypWeightFast n w wr (m + j) : ℝ) * z ^ j ≤ tailHi.val := by
    have h0 := evalMHHiGo_ge_general (fun j => hypWeightFast n w wr (m + j)) hz0 hzMax
      (min w wr + 1 - m) 0 Dyad.one Dyad.zero (by simp [Dyad.one, Dyad.val])
    simpa [tailHi] using h0
  have hnum : ∑ k ∈ Finset.range (min w wr + 1), (hypWeightFast n w wr k : ℝ) * z ^ k ≤
      (evalMHHiHorner zHi hypRev tailHi).val := by
    have hsplit : ∑ k ∈ Finset.range (min w wr + 1), (hypWeightFast n w wr k : ℝ) * z ^ k =
        (∑ k ∈ Finset.range m, (hypWeightFast n w wr k : ℝ) * z ^ k) +
        ∑ j ∈ Finset.range (min w wr + 1 - m), (hypWeightFast n w wr (m + j) : ℝ) * z ^ (m + j) := by
      have hlen : m + (min w wr + 1 - m) = min w wr + 1 := by omega
      conv_lhs => rw [← hlen, Finset.sum_range_add]
    have htail_mul : ∑ j ∈ Finset.range (min w wr + 1 - m), (hypWeightFast n w wr (m + j) : ℝ) * z ^ (m + j) ≤
        tailHi.val * z ^ m := by
      have hrew : ∑ j ∈ Finset.range (min w wr + 1 - m), (hypWeightFast n w wr (m + j) : ℝ) * z ^ (m + j) =
          (∑ j ∈ Finset.range (min w wr + 1 - m), (hypWeightFast n w wr (m + j) : ℝ) * z ^ j) * z ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right htail (pow_nonneg hz0 m)
    rw [hsplit]
    exact (add_le_add le_rfl htail_mul).trans (evalMHHiHorner_ge (hypWeightFast n w wr) hz0 hz m tailHi)
  have hden_ne : (Dyad.ofNat (combIter n w)).m ≠ 0 := by
    simp only [Dyad.ofNat, combIter_eq_choose]; exact (Nat.choose_pos hw).ne'
  have hden_val : (Dyad.ofNat (combIter n w)).val = (n.choose w : ℝ) := by
    simp [Dyad.ofNat, Dyad.val, combIter_eq_choose]
  have hdiv := Dyad.val_le_divHi 64 (evalMHHiHorner zHi hypRev tailHi) (Dyad.ofNat (combIter n w)) hden_ne
  rw [hden_val] at hdiv
  refine le_trans ?_ hdiv
  unfold M_H hypProb
  rw [Fin.sum_univ_eq_sum_range (fun k => ((hypWeight n w wr k : ℝ) / (n.choose w : ℝ)) * z ^ k)]
  have hcongr : ∑ k ∈ Finset.range (min w wr + 1), ((hypWeight n w wr k : ℝ) / (n.choose w : ℝ)) * z ^ k =
      (∑ k ∈ Finset.range (min w wr + 1), (hypWeightFast n w wr k : ℝ) * z ^ k) / (n.choose w : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hypWeightFast_eq]; ring
  rw [hcongr]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

/-- Horner lower bound on `∑_{k < m} f k * z2^k + acc * z2^m`. -/
def evalSjLoHorner (zSq : Dyad) : List ℕ → Dyad → Dyad
  | [], acc => acc
  | p :: ps, acc => evalSjLoHorner zSq ps ((acc.mulLo 64 zSq).addLo 64 (Dyad.ofNat p))

lemma evalSjLoHorner_le (f : ℕ → ℕ) {z2 : ℝ} (hz0 : 0 ≤ z2) {zSq : Dyad} (hz : zSq.val ≤ z2) :
    ∀ (m : ℕ) (acc : Dyad),
      (evalSjLoHorner zSq (buildListRev f m) acc).val ≤
        (∑ k ∈ Finset.range m, (f k : ℝ) * z2 ^ k) + acc.val * z2 ^ m
  | 0, acc => by simp [buildListRev, evalSjLoHorner]
  | m + 1, acc => by
    unfold buildListRev evalSjLoHorner
    have ih := evalSjLoHorner_le f hz0 hz m ((acc.mulLo 64 zSq).addLo 64 (Dyad.ofNat (f m)))
    have hstep : ((acc.mulLo 64 zSq).addLo 64 (Dyad.ofNat (f m))).val ≤ acc.val * z2 + (f m : ℝ) := by
      have h1 : (acc.mulLo 64 zSq).val ≤ acc.val * z2 :=
        (Dyad.val_mulLo_le 64 acc zSq).trans (mul_le_mul_of_nonneg_left hz acc.val_nonneg)
      have h2 : (Dyad.ofNat (f m)).val = (f m : ℝ) := Dyad.val_ofNat _
      exact (Dyad.val_addLo_le 64 _ _).trans (by rw [h2]; exact add_le_add h1 le_rfl)
    rw [Finset.sum_range_succ]
    calc
      (evalSjLoHorner zSq (buildListRev f m) ((acc.mulLo 64 zSq).addLo 64 (Dyad.ofNat (f m)))).val
          ≤ (∑ k ∈ Finset.range m, (f k : ℝ) * z2 ^ k) +
              ((acc.mulLo 64 zSq).addLo 64 (Dyad.ofNat (f m))).val * z2 ^ m := ih
      _ ≤ (∑ k ∈ Finset.range m, (f k : ℝ) * z2 ^ k) + (acc.val * z2 + (f m : ℝ)) * z2 ^ m :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hstep (pow_nonneg hz0 m))
      _ = (∑ k ∈ Finset.range m, (f k : ℝ) * z2 ^ k) + (f m : ℝ) * z2 ^ m + acc.val * z2 ^ (m + 1) := by
            rw [pow_succ]; ring

lemma evalSjLoTrunc_le {n w wr : ℕ} (hw : w ≤ n) {m : ℕ} (hm : m ≤ min w wr)
    {z : ℝ} {zLo : Dyad} (hz : zLo.val ≤ z) :
    let sjRev := buildListRev (fun k => hypWeightFast n w wr k * hypWeightFast n w wr (k + 1)) m
    (((evalSjLoHorner (zLo.mulLo 64 zLo) sjRev Dyad.zero).mulLo 64 zLo).divLo 64
      (Dyad.ofNat (combIter n w * combIter n w))).val ≤ sjNum n w wr z := by
  intro sjRev
  have hz0 : 0 ≤ z := le_trans zLo.val_nonneg hz
  have hzSq : (zLo.mulLo 64 zLo).val ≤ z ^ 2 := by
    rw [sq]
    exact (Dyad.val_mulLo_le 64 zLo zLo).trans (mul_le_mul hz hz zLo.val_nonneg hz0)
  have hhorn := evalSjLoHorner_le (fun k => hypWeightFast n w wr k * hypWeightFast n w wr (k + 1))
    (sq_nonneg z) hzSq m Dyad.zero
  simp only [Dyad.val_zero, zero_mul, add_zero] at hhorn
  have hmul : ((evalSjLoHorner (zLo.mulLo 64 zLo) sjRev Dyad.zero).mulLo 64 zLo).val ≤
      ∑ k ∈ Finset.range m, (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1) := by
    have h1 := (Dyad.val_mulLo_le 64 _ zLo).trans
      (mul_le_mul hhorn hz zLo.val_nonneg (Finset.sum_nonneg fun k _ => by positivity))
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, ← pow_mul, pow_succ]; ring
  have hsub : ∑ k ∈ Finset.range m, (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1) ≤
      ∑ k ∈ Finset.range (min w wr), (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ => by positivity
  have hden_ne : (Dyad.ofNat (combIter n w * combIter n w)).m ≠ 0 := by
    simp only [Dyad.ofNat, combIter_eq_choose]
    exact mul_ne_zero (Nat.choose_pos hw).ne' (Nat.choose_pos hw).ne'
  have hden_val : (Dyad.ofNat (combIter n w * combIter n w)).val = ((n.choose w : ℝ) ^ 2) := by
    simp [Dyad.ofNat, Dyad.val, combIter_eq_choose, sq]
  have hdiv := Dyad.val_divLo_le 64 ((evalSjLoHorner (zLo.mulLo 64 zLo) sjRev Dyad.zero).mulLo 64 zLo)
    (Dyad.ofNat (combIter n w * combIter n w)) hden_ne
  rw [hden_val] at hdiv
  refine hdiv.trans ?_
  unfold sjNum hypProb
  have hcongr : ∑ k : Fin (min w wr),
      ((hypWeight n w wr k.val : ℝ) / (n.choose w : ℝ)) *
      ((hypWeight n w wr (k.val + 1) : ℝ) / (n.choose w : ℝ)) * z ^ (2 * k.val + 1) =
      (∑ k ∈ Finset.range (min w wr),
        (hypWeightFast n w wr k : ℝ) * (hypWeightFast n w wr (k + 1) : ℝ) * z ^ (2 * k + 1)) /
        ((n.choose w : ℝ) ^ 2) := by
    rw [Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k =>
      ((hypWeight n w wr k : ℝ) / (n.choose w : ℝ)) *
      ((hypWeight n w wr (k + 1) : ℝ) / (n.choose w : ℝ)) * z ^ (2 * k + 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hypWeightFast_eq, hypWeightFast_eq]; ring
  rw [hcongr]
  exact div_le_div_of_nonneg_right (hmul.trans hsub) (sq_nonneg _)

/-- Fast helper loop for `checkModel2Grid`: 18-term Horner `M_H`/`sjNum`, global `mP`/`mQ`,
and carried `(mhHi_i, eP_i, qVal_i)` across adjacent subintervals. -/
def checkModel2GridGo (h mP mQ : ℚ) (eStepLo eStepHi : Dyad) (hypRev sjRev : List ℕ)
    (tailHi denD denSqD : Dyad) (P Q : Fin 9 → ℚ) :
    ℕ → ℕ → Dyad → Dyad → Dyad → Dyad → ℚ → Bool
  | 0, _, _, _, _, _, _ => true
  | rem + 1, i, zLo_i, zHi_i, mhHi_i, eP_i, qVal_i =>
    let zLo_next := zLo_i.mulLo 64 eStepLo
    let zHi_next := zHi_i.mulHi 64 eStepHi
    let tnext : ℚ := -1 + ((i + 1 : ℕ) : ℚ) * h
    let mhHi_next := (evalMHHiHorner zHi_next hypRev tailHi).divHi 64 denD
    let sjLo_i := ((evalSjLoHorner (zLo_i.mulLo 64 zLo_i) sjRev Dyad.zero).mulLo 64 zLo_i).divLo 64 denSqD
    let eP_next := expLoQ (evalPolyQ P tnext - mP)
    let qVal_next := evalPolyQ Q tnext
    let pOk1 := mhHi_i.le eP_i
    let pOk2 := mhHi_next.le eP_next
    let qBound := max qVal_i qVal_next + mQ
    let mhSq := mhHi_next.mulHi 64 mhHi_next
    let qOk := (qBound ≤ 0) || ((ratToDyadHi qBound).mulHi 64 mhSq).le sjLo_i
    if pOk1 && pOk2 && qOk then
      checkModel2GridGo h mP mQ eStepLo eStepHi hypRev sjRev tailHi denD denSqD P Q
        rem (i + 1) zLo_next zHi_next mhHi_next eP_next qVal_next
    else false

/-- Checks `K` uniform subintervals `[-1 + 2i/K, -1 + 2(i+1)/K]` (`i = 0..K-1`). -/
def checkModel2Grid (n w wr K : ℕ) (κ T : ℚ) (P Q : Fin 9 → ℚ) : Bool :=
  if K == 0 then false else
  let h : ℚ := 2 / (K : ℚ)
  let mP : ℚ := polyD2BoundQ P (-1) 1 * h * h / 8
  let mQ : ℚ := polyD2BoundQ Q (-1) 1 * h * h / 8
  let eStartLo := expLoQ (-κ)
  let eStartHi := expHiQ (-κ)
  let eStepLo := expLoQ (κ * h)
  let eStepHi := expHiQ (κ * h)
  let zLo0 := (ratToDyadLo T).mulLo 64 eStartLo
  let zHi0 := (ratToDyadHi T).mulHi 64 eStartHi
  let zMax := (ratToDyadHi T).mulHi 64 (expHiQ κ)
  let m := min 18 (min w wr)
  let hypRev := buildListRev (hypWeightFast n w wr) m
  let tailHi := evalMHHiGo (fun j => hypWeightFast n w wr (m + j)) zMax (min w wr + 1 - m) 0 Dyad.one Dyad.zero
  let sjRev := buildListRev (fun k => hypWeightFast n w wr k * hypWeightFast n w wr (k + 1)) m
  let den := combIter n w
  let denD := Dyad.ofNat den
  let denSqD := Dyad.ofNat (den * den)
  let mhHi0 := (evalMHHiHorner zHi0 hypRev tailHi).divHi 64 denD
  let eP0 := expLoQ (evalPolyQ P (-1) - mP)
  let qVal0 := evalPolyQ Q (-1)
  checkModel2GridGo h mP mQ eStepLo eStepHi hypRev sjRev tailHi denD denSqD P Q
    K 0 zLo0 zHi0 mhHi0 eP0 qVal0

/-- Single-interval soundness for `checkModel2Grid`. -/
lemma checkModel2Grid_step {n w wr : ℕ} (hw : w ≤ n) (hwr : wr ≤ n)
    {κ T h ti tnext : ℚ} (hκ : 0 ≤ κ) (hT : 0 < T) (hh : 0 < h)
    (htdiff : tnext = ti + h) (hti_ge : (-1 : ℚ) ≤ ti) (htnext_le : tnext ≤ 1)
    {P Q : Fin 9 → ℚ} {mhHi_i mhHi_next sjLo_i : Dyad}
    (hMH_i_le : M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (ti : ℝ))) ≤ mhHi_i.val)
    (hMH_next_le : M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (tnext : ℝ))) ≤ mhHi_next.val)
    (hsj_ge_ti : sjLo_i.val ≤ sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (ti : ℝ))))
    (hp1 : mhHi_i.le (expLoQ (evalPolyQ P ti - polyD2BoundQ P (-1) 1 * h * h / 8)) = true)
    (hp2 : mhHi_next.le (expLoQ (evalPolyQ P tnext - polyD2BoundQ P (-1) 1 * h * h / 8)) = true)
    (hqok : ((max (evalPolyQ Q ti) (evalPolyQ Q tnext) + polyD2BoundQ Q (-1) 1 * h * h / 8 ≤ 0) ||
      ((ratToDyadHi (max (evalPolyQ Q ti) (evalPolyQ Q tnext) + polyD2BoundQ Q (-1) 1 * h * h / 8)).mulHi 64
        (mhHi_next.mulHi 64 mhHi_next)).le sjLo_i) = true)
    {c : ℝ} (hc1 : (ti : ℝ) ≤ c) (hc2 : c ≤ (tnext : ℝ)) :
    Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ≤ evalPoly P c ∧
    evalPoly Q c ≤
      sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) /
      (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2 := by
  have hT_R : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ_R : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hdiff : (tnext : ℝ) - (ti : ℝ) = (h : ℝ) := by rw [htdiff]; push_cast; ring
  have hti_le_tnext : (ti : ℝ) ≤ (tnext : ℝ) := by linarith
  have hti_geR : (-1 : ℝ) ≤ (ti : ℝ) := by exact_mod_cast hti_ge
  have htnext_leR : (tnext : ℝ) ≤ (1 : ℝ) := by exact_mod_cast htnext_le
  let t : ℝ := (c - (ti : ℝ)) / (h : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc1) hh_pos.le
  have ht1 : t ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
  have hc_eq : c = (1 - t) * (ti : ℝ) + t * (tnext : ℝ) := by
    dsimp only [t]
    have hba : (tnext : ℝ) - (ti : ℝ) ≠ 0 := by linarith
    rw [← hdiff]; field_simp [hba]; ring
  have hMP_nn : 0 ≤ (polyD2BoundQ P (-1) 1 : ℝ) :=
    (abs_nonneg _).trans (abs_evalPolyD2_le P (by norm_num : ((-1 : ℚ) : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ ((1 : ℚ) : ℝ)))
  have hMQ_nn : 0 ≤ (polyD2BoundQ Q (-1) 1 : ℝ) :=
    (abs_nonneg _).trans (abs_evalPolyD2_le Q (by norm_num : ((-1 : ℚ) : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ ((1 : ℚ) : ℝ)))
  have hmP_eq : ((polyD2BoundQ P (-1) 1 * h * h / 8 : ℚ) : ℝ) =
      ((polyD2BoundQ P (-1) 1 : ℝ) / 8) * ((tnext : ℝ) - (ti : ℝ)) ^ 2 := by
    rw [hdiff]; push_cast; ring
  have hmQ_eq : ((polyD2BoundQ Q (-1) 1 * h * h / 8 : ℚ) : ℝ) =
      ((polyD2BoundQ Q (-1) 1 : ℝ) / 8) * ((tnext : ℝ) - (ti : ℝ)) ^ 2 := by
    rw [hdiff]; push_cast; ring
  constructor
  · have hlog1 : Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (ti : ℝ)))) ≤
        evalPoly P (ti : ℝ) - ((polyD2BoundQ P (-1) 1 * h * h / 8 : ℚ) : ℝ) := by
      refine log_le_of_le_exp (M_H_pos hw hwr (by positivity)) ?_
      have h1 := hMH_i_le.trans (Dyad.val_le_of_le hp1)
      have h2 := expLoQ_le (evalPolyQ P ti - polyD2BoundQ P (-1) 1 * h * h / 8)
      rw [Rat.cast_sub, evalPolyQ_eq] at h2
      exact h1.trans h2
    have hlog2 : Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (tnext : ℝ)))) ≤
        evalPoly P (tnext : ℝ) - ((polyD2BoundQ P (-1) 1 * h * h / 8 : ℚ) : ℝ) := by
      refine log_le_of_le_exp (M_H_pos hw hwr (by positivity)) ?_
      have h1 := hMH_next_le.trans (Dyad.val_le_of_le hp2)
      have h2 := expLoQ_le (evalPolyQ P tnext - polyD2BoundQ P (-1) 1 * h * h / 8)
      rw [Rat.cast_sub, evalPolyQ_eq] at h2
      exact h1.trans h2
    have hconv := log_MH_convex hw hwr hT_R (κ := (κ : ℝ)) (a := (ti : ℝ)) (b := (tnext : ℝ)) ht0 ht1
    have hch := (poly_chord_bounds P hti_le_tnext hMP_nn
      (fun x hx => abs_evalPolyD2_le P (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2])) ht0 ht1).1
    have hcomb : (1 - t) * Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (ti : ℝ)))) +
        t * Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (tnext : ℝ)))) ≤
        (1 - t) * evalPoly P (ti : ℝ) + t * evalPoly P (tnext : ℝ) -
        ((polyD2BoundQ P (-1) 1 : ℝ) / 8) * ((tnext : ℝ) - (ti : ℝ)) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hlog1 (sub_nonneg.mpr ht1)
      have hb := mul_le_mul_of_nonneg_left hlog2 ht0
      rw [← hmP_eq]; linarith
    rw [hc_eq]
    exact hconv.trans (hcomb.trans hch)
  · have hch := (poly_chord_bounds Q hti_le_tnext hMQ_nn
      (fun x hx => abs_evalPolyD2_le Q (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2])) ht0 ht1).2
    let qBound : ℚ := max (evalPolyQ Q ti) (evalPolyQ Q tnext) + polyD2BoundQ Q (-1) 1 * h * h / 8
    have hQ_le : evalPoly Q c ≤ (qBound : ℝ) := by
      have h1 : (1 - t) * evalPoly Q (ti : ℝ) + t * evalPoly Q (tnext : ℝ) ≤
          max (evalPoly Q (ti : ℝ)) (evalPoly Q (tnext : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left (le_max_left (evalPoly Q (ti : ℝ)) (evalPoly Q (tnext : ℝ))) (sub_nonneg.mpr ht1)
        have hb := mul_le_mul_of_nonneg_left (le_max_right (evalPoly Q (ti : ℝ)) (evalPoly Q (tnext : ℝ))) ht0
        linarith
      have hqR : (qBound : ℝ) = max (evalPoly Q (ti : ℝ)) (evalPoly Q (tnext : ℝ)) +
          ((polyD2BoundQ Q (-1) 1 * h * h / 8 : ℚ) : ℝ) := by
        dsimp only [qBound]; rw [Rat.cast_add, Rat.cast_max, evalPolyQ_eq, evalPolyQ_eq]
      rw [hc_eq]
      calc evalPoly Q ((1 - t) * (ti : ℝ) + t * (tnext : ℝ))
          ≤ ((1 - t) * evalPoly Q (ti : ℝ) + t * evalPoly Q (tnext : ℝ)) +
              ((polyD2BoundQ Q (-1) 1 : ℝ) / 8) * ((tnext : ℝ) - (ti : ℝ)) ^ 2 := hch
        _ ≤ max (evalPoly Q (ti : ℝ)) (evalPoly Q (tnext : ℝ)) +
              ((polyD2BoundQ Q (-1) 1 * h * h / 8 : ℚ) : ℝ) := by
            rw [← hmQ_eq]; exact add_le_add h1 le_rfl
        _ = (qBound : ℝ) := hqR.symm
    have hMH_c_pos : 0 < M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) := M_H_pos hw hwr (by positivity)
    have hMH_c_le : M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) ≤ mhHi_next.val := by
      refine (M_H_mono (by positivity) ?_).trans hMH_next_le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc2 hκ_R)) hT_R.le
    have hsj_ge : sjLo_i.val ≤ sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) := by
      refine hsj_ge_ti.trans (sjNum_mono (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc1 hκ_R)) hT_R.le
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hqok
    rcases hqok with hqle0 | hqdyad
    · have hqR0 : (qBound : ℝ) ≤ 0 := by exact_mod_cast hqle0
      exact (hQ_le.trans hqR0).trans (div_nonneg (sjNum_nonneg (by positivity)) (sq_nonneg _))
    · by_cases hqneg : qBound ≤ 0
      · have hqR0 : (qBound : ℝ) ≤ 0 := by exact_mod_cast hqneg
        exact (hQ_le.trans hqR0).trans (div_nonneg (sjNum_nonneg (by positivity)) (sq_nonneg _))
      · push Not at hqneg
        have h1 := Dyad.val_le_of_le hqdyad
        have h2 := le_ratToDyadHi qBound hqneg.le
        have h3 : (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2 ≤ (mhHi_next.mulHi 64 mhHi_next).val := by
          rw [sq]
          exact (mul_le_mul hMH_c_le hMH_c_le hMH_c_pos.le (Dyad.val_nonneg _)).trans
            (Dyad.val_le_mulHi 64 _ _)
        have h4 : (qBound : ℝ) * (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2 ≤ sjLo_i.val := by
          calc (qBound : ℝ) * (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2
              ≤ (ratToDyadHi qBound).val * (mhHi_next.mulHi 64 mhHi_next).val :=
                mul_le_mul h2 h3 (sq_nonneg _) (Dyad.val_nonneg _)
            _ ≤ ((ratToDyadHi qBound).mulHi 64 (mhHi_next.mulHi 64 mhHi_next)).val :=
                Dyad.val_le_mulHi 64 _ _
            _ ≤ sjLo_i.val := h1
        rw [le_div_iff₀ (sq_pos_of_pos hMH_c_pos)]
        exact (mul_le_mul_of_nonneg_right hQ_le (sq_nonneg _)).trans (h4.trans hsj_ge)

theorem checkModel2Grid_sound {n w wr K : ℕ} (hw : w ≤ n) (hwr : wr ≤ n)
    {κ T : ℚ} (hκ : 0 ≤ κ) (hT : 0 < T) {P Q : Fin 9 → ℚ}
    (hstepOk : expHiQOk (-κ) = true ∧ expHiQOk (κ * (2 / (K : ℚ))) = true ∧ expHiQOk κ = true)
    (hgrid : checkModel2Grid n w wr K κ T P Q = true) :
    (∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ≤ evalPoly P c) ∧
    (∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      evalPoly Q c ≤
        sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) /
        (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2) := by
  have hK : K ≠ 0 := by
    intro h0; subst h0; simp [checkModel2Grid] at hgrid
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  set h : ℚ := 2 / (K : ℚ)
  have hh_q : 0 < h := by dsimp only [h]; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_q
  set mP : ℚ := polyD2BoundQ P (-1) 1 * h * h / 8
  set mQ : ℚ := polyD2BoundQ Q (-1) 1 * h * h / 8
  set eStartLo := expLoQ (-κ)
  set eStartHi := expHiQ (-κ)
  set eStepLo := expLoQ (κ * h)
  set eStepHi := expHiQ (κ * h)
  set zLo0 := (ratToDyadLo T).mulLo 64 eStartLo
  set zHi0 := (ratToDyadHi T).mulHi 64 eStartHi
  set zMax := (ratToDyadHi T).mulHi 64 (expHiQ κ)
  set m := min 18 (min w wr)
  set hypRev := buildListRev (hypWeightFast n w wr) m
  set tailHi := evalMHHiGo (fun j => hypWeightFast n w wr (m + j)) zMax (min w wr + 1 - m) 0 Dyad.one Dyad.zero
  set sjRev := buildListRev (fun k => hypWeightFast n w wr k * hypWeightFast n w wr (k + 1)) m
  set denD := Dyad.ofNat (combIter n w)
  set denSqD := Dyad.ofNat (combIter n w * combIter n w)
  have hT_R : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hκ_R : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have heStartLo : eStartLo.val ≤ Real.exp (-(κ : ℝ)) := by simpa [eStartLo] using expLoQ_le (-κ)
  have heStartHi : Real.exp (-(κ : ℝ)) ≤ eStartHi.val := by simpa [eStartHi] using expHiQ_sound hstepOk.1
  have heStepLo : eStepLo.val ≤ Real.exp ((κ : ℝ) * (h : ℝ)) := by simpa [eStepLo] using expLoQ_le (κ * h)
  have heStepHi : Real.exp ((κ : ℝ) * (h : ℝ)) ≤ eStepHi.val := by simpa [eStepHi] using expHiQ_sound hstepOk.2.1
  have hzMax_ge : ∀ c : ℝ, c ≤ 1 → (T : ℝ) * Real.exp ((κ : ℝ) * c) ≤ zMax.val := fun c hc => by
    have h1 : (T : ℝ) * Real.exp ((κ : ℝ) * c) ≤ (T : ℝ) * Real.exp (κ : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hT_R.le
    have h2 : (T : ℝ) ≤ (ratToDyadHi T).val := le_ratToDyadHi T hT.le
    have h3 : Real.exp (κ : ℝ) ≤ (expHiQ κ).val := expHiQ_sound hstepOk.2.2
    exact h1.trans ((mul_le_mul h2 h3 (Real.exp_pos _).le (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _))
  have hzLo0_le : zLo0.val ≤ (T : ℝ) * Real.exp ((κ : ℝ) * (-1 : ℝ)) := by
    have h1 := Dyad.val_mulLo_le 64 (ratToDyadLo T) eStartLo
    have h2 : (ratToDyadLo T).val ≤ (T : ℝ) := by
      have := ratToDyadLo_le T; rwa [max_eq_right hT_R.le] at this
    rw [mul_neg_one]
    exact h1.trans (mul_le_mul h2 heStartLo eStartLo.val_nonneg hT_R.le)
  have hzHi0_ge : (T : ℝ) * Real.exp ((κ : ℝ) * (-1 : ℝ)) ≤ zHi0.val := by
    have h1 := Dyad.val_le_mulHi 64 (ratToDyadHi T) eStartHi
    have h2 : (T : ℝ) ≤ (ratToDyadHi T).val := le_ratToDyadHi T hT.le
    rw [mul_neg_one]
    exact (mul_le_mul h2 heStartHi (Real.exp_pos _).le (Dyad.val_nonneg _)).trans h1
  have hgo_spec : ∀ (rem i : ℕ) (zLo zHi mhHi eP : Dyad) (qVal : ℚ),
      i + rem = K →
      zLo.val ≤ (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ))) →
      (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ))) ≤ zHi.val →
      M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ)))) ≤ mhHi.val →
      eP = expLoQ (evalPolyQ P (-1 + (i : ℚ) * h) - mP) →
      qVal = evalPolyQ Q (-1 + (i : ℚ) * h) →
      checkModel2GridGo h mP mQ eStepLo eStepHi hypRev sjRev tailHi denD denSqD P Q rem i zLo zHi mhHi eP qVal = true →
      ∀ j, i ≤ j → j < i + rem →
        ∀ c : ℝ, (-1 + (j : ℝ) * (h : ℝ)) ≤ c → c ≤ (-1 + ((j + 1 : ℕ) : ℝ) * (h : ℝ)) →
          Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ≤ evalPoly P c ∧
          evalPoly Q c ≤
            sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) /
            (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2 := by
    intro rem
    induction rem with
    | zero => intro i _ _ _ _ _ _ _ _ _ _ _ _ j hj1 hj2; omega
    | succ rem ih =>
      intro i zLo zHi mhHi eP qVal hremK hzLo hzHi hmh heP hqVal hgo j hj1 hj2 c hc1 hc2
      dsimp only [checkModel2GridGo] at hgo
      have hzLo_next : (zLo.mulLo 64 eStepLo).val ≤ (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ))) := by
        have hstep_exp : (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ))) =
            ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ)))) * Real.exp ((κ : ℝ) * (h : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        rw [hstep_exp]
        exact (Dyad.val_mulLo_le 64 zLo eStepLo).trans
          (mul_le_mul hzLo heStepLo eStepLo.val_nonneg (by positivity))
      have hzHi_next : (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ))) ≤ (zHi.mulHi 64 eStepHi).val := by
        have hstep_exp : (T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ))) =
            ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ)))) * Real.exp ((κ : ℝ) * (h : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        rw [hstep_exp]
        exact (mul_le_mul hzHi heStepHi (Real.exp_pos _).le (Dyad.val_nonneg _)).trans
          (Dyad.val_le_mulHi 64 zHi eStepHi)
      have hti_ge : (-1 : ℚ) ≤ -1 + (i : ℚ) * h := by
        have : (0 : ℚ) ≤ (i : ℚ) * h := mul_nonneg (Nat.cast_nonneg _) hh_q.le
        linarith
      have htnext_le : -1 + ((i + 1 : ℕ) : ℚ) * h ≤ (1 : ℚ) := by
        have hiK : ((i + 1 : ℕ) : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : i + 1 ≤ K)
        have hKh : (K : ℚ) * h = 2 := by dsimp only [h]; field_simp [show (K : ℚ) ≠ 0 by exact_mod_cast hK]
        have : ((i + 1 : ℕ) : ℚ) * h ≤ (K : ℚ) * h := mul_le_mul_of_nonneg_right hiK hh_q.le
        linarith
      have htnext_leR : (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ)) ≤ 1 := by exact_mod_cast htnext_le
      have hmh_next : M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((i + 1 : ℕ) : ℝ) * (h : ℝ)))) ≤
          ((evalMHHiHorner (zHi.mulHi 64 eStepHi) hypRev tailHi).divHi 64 denD).val :=
        evalMHHiTrunc_ge hw (by omega : m ≤ min w wr + 1) (by positivity) hzHi_next (hzMax_ge _ htnext_leR)
      have hsj_i : (((evalSjLoHorner (zLo.mulLo 64 zLo) sjRev Dyad.zero).mulLo 64 zLo).divLo 64 denSqD).val ≤
          sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + (i : ℝ) * (h : ℝ)))) :=
        evalSjLoTrunc_le hw (by omega : m ≤ min w wr) hzLo
      split_ifs at hgo with hcond
      · by_cases hji : j = i
        · subst hji
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨hp1, hp2⟩, hqok⟩ := hcond
          rw [heP] at hp1
          rw [hqVal] at hqok
          refine checkModel2Grid_step hw hwr hκ hT hh_q
            (ti := -1 + (j : ℚ) * h) (tnext := -1 + ((j + 1 : ℕ) : ℚ) * h)
            (by push_cast; ring) hti_ge htnext_le
            (by push_cast; exact hmh) (by push_cast at hmh_next ⊢; exact hmh_next) (by push_cast; exact hsj_i)
            hp1 hp2 hqok (by push_cast; exact hc1) (by push_cast at hc2 ⊢; exact hc2)
        · exact ih (i + 1) (zLo.mulLo 64 eStepLo) (zHi.mulHi 64 eStepHi)
            ((evalMHHiHorner (zHi.mulHi 64 eStepHi) hypRev tailHi).divHi 64 denD)
            (expLoQ (evalPolyQ P (-1 + ((i + 1 : ℕ) : ℚ) * h) - mP))
            (evalPolyQ Q (-1 + ((i + 1 : ℕ) : ℚ) * h))
            (by omega) hzLo_next hzHi_next hmh_next rfl rfl hgo j (by omega) (by omega) c hc1 hc2
  -- Unpack `hgrid` and map any `c ∈ [-1, 1]` to its subinterval `j ∈ [0, K-1]`
  have hgo0 : checkModel2GridGo h mP mQ eStepLo eStepHi hypRev sjRev tailHi denD denSqD P Q K 0
      zLo0 zHi0 ((evalMHHiHorner zHi0 hypRev tailHi).divHi 64 denD)
      (expLoQ (evalPolyQ P (-1) - mP)) (evalPolyQ Q (-1)) = true := by
    unfold checkModel2Grid at hgrid
    simp only [hK, beq_iff_eq, ↓reduceIte] at hgrid
    exact hgrid
  have hmh0 : M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * (-1 + ((0 : ℕ) : ℝ) * (h : ℝ)))) ≤
      ((evalMHHiHorner zHi0 hypRev tailHi).divHi 64 denD).val := by
    have h0 : (-1 + ((0 : ℕ) : ℝ) * (h : ℝ)) = (-1 : ℝ) := by simp
    rw [h0]
    exact evalMHHiTrunc_ge hw (by omega : m ≤ min w wr + 1) (by positivity) hzHi0_ge (hzMax_ge (-1) (by norm_num))
  have hall : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ≤ evalPoly P c ∧
      evalPoly Q c ≤
        sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) /
        (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2 := by
    intro c hc1 hc2
    set j : ℕ := min (K - 1) ⌊(c + 1) / (h : ℝ)⌋₊
    have hj_lt : j < K := by omega
    have hlo : -1 + (j : ℝ) * (h : ℝ) ≤ c := by
      have h1 : (j : ℝ) ≤ (c + 1) / (h : ℝ) := by
        have hfl : (⌊(c + 1) / (h : ℝ)⌋₊ : ℝ) ≤ (c + 1) / (h : ℝ) :=
          Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
        exact (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans hfl
      have h2 := (le_div_iff₀ hh_pos).mp h1
      linarith
    have hhi : c ≤ -1 + ((j + 1 : ℕ) : ℝ) * (h : ℝ) := by
      by_cases hmin : ⌊(c + 1) / (h : ℝ)⌋₊ < K - 1
      · have hj_eq : j = ⌊(c + 1) / (h : ℝ)⌋₊ := Nat.min_eq_right hmin.le
        rw [hj_eq]
        have hlt := Nat.lt_floor_add_one ((c + 1) / (h : ℝ))
        have h2 := (div_lt_iff₀ hh_pos).mp hlt
        push_cast; linarith
      · push Not at hmin
        have hj_eq : j = K - 1 := Nat.min_eq_left hmin
        rw [hj_eq, Nat.sub_add_cancel hK_pos]
        have hKh : (K : ℝ) * (h : ℝ) = 2 := by dsimp only [h]; push_cast; field_simp [hKR.ne']
        linarith
    exact hgo_spec K 0 zLo0 zHi0 _ _ _ (by omega) (by simpa using hzLo0_le) (by simpa using hzHi0_ge)
      hmh0 (by simp) (by simp) hgo0 j (Nat.zero_le _) (by omega) c hlo hhi
  exact ⟨fun c h1 h2 => (hall c h1 h2).1, fun c h1 h2 => (hall c h1 h2).2⟩

/-! ### Complete Model 2 Certificate & Verifier -/

structure Model2Cert where
  n : ℕ
  w : ℕ
  wr : ℕ
  η : ℚ
  aLo : ℚ              -- certified lower bound `aLo ≤ threshA n w wr η`
  κ : ℚ
  T : ℚ
  K : ℕ
  P : Fin 9 → ℚ
  Q : Fin 9 → ℚ
  pwTarget : ℕ
  sqrtDenHi : ℚ        -- witness `Real.sqrt (2 * π * κ * aLo) ≤ sqrtDenHi`
  sqrtNumLo : ℚ        -- witness `sqrtNumLo ≤ Real.sqrt (2 * π * (299/300) * S0Lo)`
  targetQ : ℕ          -- target `2 ^ (-targetQ / 100)`
  deriving Repr

/-- Factor 1 argument: dyadic upper bound on `2 κ π W / n`. -/
def m2F1ArgQ (cert : Model2Cert) : ℚ :=
  let kpiW_hi : Dyad := (ratToDyadHi (2 * cert.κ * ((cert.w * cert.wr : ℕ) : ℚ) / (cert.n : ℚ))).mulHi 64 piHi
  (kpiW_hi.m : ℚ) * (2 : ℚ) ^ kpiW_hi.e

/-- Factor 1 upper bound: `exp(2 κ π W / n)`. -/
def m2F1Hi (cert : Model2Cert) : Dyad := expHiQ (m2F1ArgQ cert)

/-- Lower bound on `exp(-κ aLo) I₀(κ aLo)`. -/
def m2ScaledI0Lo (cert : Model2Cert) : Dyad :=
  let xA : ℚ := cert.κ * cert.aLo
  let term1Lo := Dyad.divLo 64 Dyad.one (ratToDyadHi cert.sqrtDenHi)
  let term2Hi := (Dyad.divHi 64 (ratToDyadHi (2 / xA)) piLo).mulHi 64 (expHiQ (-xA / 2))
  term1Lo.subLo term2Hi

/-- Factor 2 upper bound: `1 / I₀(κ aLo)`. -/
def m2F2Hi (cert : Model2Cert) : Dyad :=
  (expHiQ (-(cert.κ * cert.aLo))).divHi 64 (m2ScaledI0Lo cert)

/-- Factor 3 upper bound: `(exp(-S0Lo) I₀(S0Lo) / PW)^2`. -/
def m2F3Hi (cert : Model2Cert) : Dyad :=
  let s0LoQ : ℚ := (cert.n : ℚ) * polyCosAvgQ cert.Q
  let besselS0Hi := (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.sqrtNumLo)).addHi 64
    (expHiQ (-(1199 / 240000 : ℚ) * s0LoQ))
  let ratioHi := besselS0Hi.divHi 64 ⟨cert.pwTarget, -64⟩
  ratioHi.mulHi 64 ratioHi

/-- Factor 4 upper bound: `T^(-2W) * exp(2 n P_avg)`. -/
def m2F4Hi (cert : Model2Cert) : Dyad :=
  let tInvHi := Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)
  let tPowHi := Dyad.powHiAux 64 16 tInvHi (2 * (cert.w * cert.wr))
  tPowHi.mulHi 64 (expHiQ (2 * (cert.n : ℚ) * polyCosAvgQ cert.P))

/-- Total Model 2 upper bound Dyad. -/
def m2TotalHi (cert : Model2Cert) : Dyad :=
  (((m2F1Hi cert).mulHi 64 (m2F2Hi cert)).mulHi 64 (m2F3Hi cert)).mulHi 64 (m2F4Hi cert)

/-- Master computable verifier for a Model 2 upper-bound certificate. -/
def verifyModel2Cert (cert : Model2Cert) : Bool :=
  let n := cert.n; let w := cert.w; let wr := cert.wr
  let W := w * wr
  let h : ℚ := 2 / (cert.K : ℚ)
  let basicOk :=
    decide (9 ≤ n) && decide (w ≤ n) && decide (wr ≤ n) &&
    decide (0 ≤ cert.η) && decide (0 < cert.aLo) &&
    decide (0 < cert.κ) && decide (0 < cert.T) && decide (0 < cert.K) &&
    decide (0 < cert.pwTarget) && decide (0 < cert.sqrtDenHi) && decide (0 < cert.sqrtNumLo) &&
    decide (0 < (ratToDyadLo cert.sqrtNumLo).m) && decide (0 < (ratToDyadLo cert.T).m)
  let varW : ℚ := (w : ℚ) * ((n - w : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ)
  let varWr : ℚ := (wr : ℚ) * ((n - wr : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ)
  let aOk := decide (cert.aLo * cert.aLo ≤ 2 * varW * varWr * cert.η)
  let stepExpOk := expHiQOk (-cert.κ) && expHiQOk (cert.κ * h) && expHiQOk cert.κ
  let gridOk := checkModel2Grid n w wr cert.K cert.κ cert.T cert.P cert.Q
  let pSumQ : ℚ := 2 * (n : ℚ) * polyCosAvgQ cert.P
  let s0LoQ : ℚ := (n : ℚ) * polyCosAvgQ cert.Q
  let s0Pos := decide (0 < s0LoQ)
  let f1Ok := expHiQOk (m2F1ArgQ cert)
  let xA : ℚ := cert.κ * cert.aLo
  let sqrtDenOk := ((ratToDyadHi (2 * xA)).mulHi 64 piHi).le (ratToDyadLo (cert.sqrtDenHi * cert.sqrtDenHi))
  let tailExpOk := expHiQOk (-xA / 2)
  let scaledI0Pos := decide (0 < (m2ScaledI0Lo cert).m)
  let negXOk := expHiQOk (-xA)
  let sqrtNumOk := (ratToDyadHi (cert.sqrtNumLo * cert.sqrtNumLo)).le
    ((ratToDyadLo (2 * (1199 / 1200 : ℚ) * s0LoQ)).mulLo 64 piLo)
  let s0TailOk := expHiQOk (-(1199 / 240000 : ℚ) * s0LoQ)
  let wBoundOk := decide (2 * W < 2 ^ 16)
  let pExpOk := expHiQOk pSumQ
  let targetOk := (m2TotalHi cert).lePow2Neg100 cert.targetQ
  basicOk && aOk && stepExpOk && gridOk && s0Pos && f1Ok && sqrtDenOk &&
    tailExpOk && scaledI0Pos && negXOk && sqrtNumOk && s0TailOk && wBoundOk && pExpOk && targetOk

lemma probModel2_anti {n w wr : ℕ} [NeZero n] (f : ZMod n) {A₁ A₂ : ℝ} (h12 : A₁ ≤ A₂) :
    probModel2 n w wr f A₂ ≤ probModel2 n w wr f A₁ := by
  unfold probModel2
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v1 _ => Finset.sum_le_sum fun v2 _ => ?_) (by positivity)
  have hm_nn : 0 ≤ m2Weight n w wr v1 * m2Weight n w wr v2 :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => hypProb_nonneg _ _ _ _)
      (Finset.prod_nonneg fun _ _ => hypProb_nonneg _ _ _ _)
  split_ifs with h2 h1
  · exact le_rfl
  · exfalso; exact h1 ⟨h2.1, h2.2.1, h12.trans h2.2.2⟩
  · exact hm_nn
  · exact le_rfl

lemma m2F1Hi_sound (cert : Model2Cert) (hκ : 0 < cert.κ) (hf1Ok : expHiQOk (m2F1ArgQ cert) = true) :
    Real.exp (2 * (cert.κ : ℝ) * Real.pi * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ)) ≤
      (m2F1Hi cert).val := by
  unfold m2F1Hi
  refine (Real.exp_le_exp.mpr ?_).trans (expHiQ_sound hf1Ok)
  unfold m2F1ArgQ
  set kpiW_hi : Dyad := (ratToDyadHi (2 * cert.κ * ((cert.w * cert.wr : ℕ) : ℚ) / (cert.n : ℚ))).mulHi 64 piHi
  have h1 : (2 * (cert.κ : ℝ) * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ)) * Real.pi ≤ kpiW_hi.val := by
    have hq : 0 ≤ (2 * cert.κ * ((cert.w * cert.wr : ℕ) : ℚ) / (cert.n : ℚ)) := by positivity
    have hr := le_ratToDyadHi _ hq
    have hcast : ((2 * cert.κ * ((cert.w * cert.wr : ℕ) : ℚ) / (cert.n : ℚ) : ℚ) : ℝ) =
        2 * (cert.κ : ℝ) * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ) := by
      rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_natCast]
    rw [hcast] at hr
    exact (mul_le_mul hr pi_le_piHi Real.pi_pos.le (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
  have h2 : (((kpiW_hi.m : ℚ) * (2 : ℚ) ^ kpiW_hi.e : ℚ) : ℝ) = kpiW_hi.val := by
    unfold Dyad.val; push_cast; rfl
  rw [h2]; linarith [show 2 * (cert.κ : ℝ) * Real.pi * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ) =
    (2 * (cert.κ : ℝ) * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ)) * Real.pi by ring]

lemma m2F2Hi_sound (cert : Model2Cert) (hκ : 0 < cert.κ) (haLo : 0 < cert.aLo)
    (hsqDenPos : 0 < cert.sqrtDenHi)
    (hsqrtDenOk : ((ratToDyadHi (2 * (cert.κ * cert.aLo))).mulHi 64 piHi).le
      (ratToDyadLo (cert.sqrtDenHi * cert.sqrtDenHi)) = true)
    (htailExpOk : expHiQOk (-(cert.κ * cert.aLo) / 2) = true)
    (hscaledI0Pos : 0 < (m2ScaledI0Lo cert).m)
    (hnegXOk : expHiQOk (-(cert.κ * cert.aLo)) = true) :
    1 / besselI0 ((cert.κ : ℝ) * (cert.aLo : ℝ)) ≤ (m2F2Hi cert).val := by
  set xA : ℚ := cert.κ * cert.aLo
  have hxAR : (0 : ℝ) < (xA : ℝ) := by dsimp only [xA]; push_cast; exact mul_pos (by exact_mod_cast hκ) (by exact_mod_cast haLo)
  have hsqDenR : (0 : ℝ) < (cert.sqrtDenHi : ℝ) := by exact_mod_cast hsqDenPos
  have hscaledI0Lo_pos : 0 < (m2ScaledI0Lo cert).val := by
    unfold Dyad.val; exact mul_pos (Nat.cast_pos.mpr hscaledI0Pos) (by positivity)
  have hsq : Real.sqrt (2 * Real.pi * (xA : ℝ)) ≤ (cert.sqrtDenHi : ℝ) := by
    refine sqrt_le_of_le_sq hsqDenR.le ?_
    have h1 := Dyad.val_le_of_le hsqrtDenOk
    have h2 : (2 * (xA : ℝ)) * Real.pi ≤ ((ratToDyadHi (2 * xA)).mulHi 64 piHi).val := by
      have hr := le_ratToDyadHi (2 * xA) (by dsimp [xA]; positivity)
      push_cast at hr
      exact (mul_le_mul hr pi_le_piHi Real.pi_pos.le (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
    have h3 : (ratToDyadLo (cert.sqrtDenHi * cert.sqrtDenHi)).val ≤ (cert.sqrtDenHi : ℝ) ^ 2 := by
      have := ratToDyadLo_le (cert.sqrtDenHi * cert.sqrtDenHi)
      have hnn : (0 : ℝ) ≤ ((cert.sqrtDenHi * cert.sqrtDenHi : ℚ) : ℝ) := by push_cast; positivity
      rw [max_eq_right hnn] at this; push_cast at this; linarith [sq (cert.sqrtDenHi : ℝ)]
    linarith
  have ht1 : (Dyad.divLo 64 Dyad.one (ratToDyadHi cert.sqrtDenHi)).val ≤ 1 / Real.sqrt (2 * Real.pi * (xA : ℝ)) := by
    have hne : (ratToDyadHi cert.sqrtDenHi).m ≠ 0 := by
      intro h0; have := le_ratToDyadHi cert.sqrtDenHi hsqDenPos.le
      simp [Dyad.val, h0] at this; linarith
    have h1 := Dyad.val_divLo_le 64 Dyad.one (ratToDyadHi cert.sqrtDenHi) hne
    have h2 : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
    rw [h2] at h1
    exact h1.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (hsq.trans (le_ratToDyadHi _ hsqDenPos.le)))
  have ht2 : (2 / (Real.pi * (xA : ℝ))) * Real.exp (-(xA : ℝ) / 2) ≤
      ((Dyad.divHi 64 (ratToDyadHi (2 / xA)) piLo).mulHi 64 (expHiQ (-xA / 2))).val := by
    have hpi_ne : piLo.m ≠ 0 := by decide
    have h1 : 2 / (Real.pi * (xA : ℝ)) ≤ (Dyad.divHi 64 (ratToDyadHi (2 / xA)) piLo).val := by
      have hd := Dyad.val_le_divHi 64 (ratToDyadHi (2 / xA)) piLo hpi_ne
      have hpiLo_pos : 0 < piLo.val := by unfold piLo Dyad.val; positivity
      have hle : (2 / (xA : ℝ)) / Real.pi ≤ (ratToDyadHi (2 / xA)).val / piLo.val :=
        div_le_div₀ (Dyad.val_nonneg _) (by simpa using le_ratToDyadHi (2 / xA) (by dsimp [xA]; positivity))
          hpiLo_pos piLo_le_pi
      have heq : 2 / (Real.pi * (xA : ℝ)) = (2 / (xA : ℝ)) / Real.pi := by ring
      rw [heq]; exact hle.trans hd
    have h2 : Real.exp (-(xA : ℝ) / 2) ≤ (expHiQ (-xA / 2)).val := by
      simpa using expHiQ_sound htailExpOk
    exact (mul_le_mul h1 h2 (Real.exp_pos _).le (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
  have hlow : (m2ScaledI0Lo cert).val ≤ Real.exp (-(xA : ℝ)) * besselI0 (xA : ℝ) := by
    unfold m2ScaledI0Lo
    have h1 := Dyad.val_subLo_le (Dyad.divLo 64 Dyad.one (ratToDyadHi cert.sqrtDenHi))
      ((Dyad.divHi 64 (ratToDyadHi (2 / xA)) piLo).mulHi 64 (expHiQ (-xA / 2)))
    have h2 := besselI0_scaled_lower hxAR
    exact h1.trans (max_le (mul_nonneg (Real.exp_pos _).le (besselI0_nonneg _)) (by linarith))
  have hrew : 1 / besselI0 ((cert.κ : ℝ) * (cert.aLo : ℝ)) =
      Real.exp (-(xA : ℝ)) / (Real.exp (-(xA : ℝ)) * besselI0 (xA : ℝ)) := by
    have hx : ((cert.κ : ℝ) * (cert.aLo : ℝ)) = (xA : ℝ) := by dsimp [xA]; push_cast; rfl
    rw [hx]; field_simp [(Real.exp_pos _).ne']
  rw [hrew]
  unfold m2F2Hi
  have h1 : Real.exp (-(xA : ℝ)) / (Real.exp (-(xA : ℝ)) * besselI0 (xA : ℝ)) ≤
      (expHiQ (-xA)).val / (m2ScaledI0Lo cert).val :=
    div_le_div₀ (Dyad.val_nonneg _) (by simpa using expHiQ_sound hnegXOk) hscaledI0Lo_pos hlow
  exact h1.trans (Dyad.val_le_divHi 64 _ _ hscaledI0Pos.ne')

lemma m2F3Hi_sound (cert : Model2Cert) [NeZero cert.n]
    (hpwPos : 0 < cert.pwTarget) (hsqNumPos : 0 < cert.sqrtNumLo)
    (hsqNumM : 0 < (ratToDyadLo cert.sqrtNumLo).m)
    (hs0Pos : 0 < (cert.n : ℚ) * polyCosAvgQ cert.Q)
    (hpw_bound : (cert.pwTarget : ℝ) / (unit64 : ℝ) ≤ PW cert.n cert.w cert.wr)
    (hsqrtNumOk : (ratToDyadHi (cert.sqrtNumLo * cert.sqrtNumLo)).le
      ((ratToDyadLo (2 * (1199 / 1200 : ℚ) * ((cert.n : ℚ) * polyCosAvgQ cert.Q))).mulLo 64 piLo) = true)
    (hs0TailOk : expHiQOk (-(1199 / 240000 : ℚ) * ((cert.n : ℚ) * polyCosAvgQ cert.Q)) = true)
    {S0 : ℝ} (hS0_ge : (((cert.n : ℚ) * polyCosAvgQ cert.Q : ℚ) : ℝ) ≤ S0) :
    (Real.exp (-S0) * besselI0 S0 / PW cert.n cert.w cert.wr) ^ 2 ≤ (m2F3Hi cert).val := by
  set s0LoQ : ℚ := (cert.n : ℚ) * polyCosAvgQ cert.Q
  have hs0LoR : (0 : ℝ) < (s0LoQ : ℝ) := by exact_mod_cast hs0Pos
  have hsqNumR : (0 : ℝ) < (cert.sqrtNumLo : ℝ) := by exact_mod_cast hsqNumPos
  set besselS0Hi := (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.sqrtNumLo)).addHi 64 (expHiQ (-(1199 / 240000 : ℚ) * s0LoQ))
  set pwLo : Dyad := ⟨cert.pwTarget, -64⟩
  set ratioHi := besselS0Hi.divHi 64 pwLo
  have hsq : (cert.sqrtNumLo : ℝ) ≤ Real.sqrt (2 * Real.pi * (1199 / 1200) * (s0LoQ : ℝ)) := by
    refine sqrt_ge_of_sq_le hsqNumR.le ?_
    have h1 := Dyad.val_le_of_le hsqrtNumOk
    have h2 : (cert.sqrtNumLo : ℝ) ^ 2 ≤ (ratToDyadHi (cert.sqrtNumLo * cert.sqrtNumLo)).val := by
      have := le_ratToDyadHi (cert.sqrtNumLo * cert.sqrtNumLo) (by positivity)
      push_cast at this; linarith [sq (cert.sqrtNumLo : ℝ)]
    have h3 : ((ratToDyadLo (2 * (1199 / 1200 : ℚ) * s0LoQ)).mulLo 64 piLo).val ≤
        2 * Real.pi * (1199 / 1200) * (s0LoQ : ℝ) := by
      have hm := Dyad.val_mulLo_le 64 (ratToDyadLo (2 * (1199 / 1200 : ℚ) * s0LoQ)) piLo
      have hr := ratToDyadLo_le (2 * (1199 / 1200 : ℚ) * s0LoQ)
      have hnn : (0 : ℝ) ≤ ((2 * (1199 / 1200 : ℚ) * s0LoQ : ℚ) : ℝ) := by push_cast; positivity
      rw [max_eq_right hnn] at hr
      have hm2 := mul_le_mul hr piLo_le_pi piLo.val_nonneg hnn
      push_cast at hm2; linarith
    linarith
  have hbS0 : Real.exp (-S0) * besselI0 S0 ≤ besselS0Hi.val := by
    have hanti := besselI0_scaled_antitone hS0_ge
    have hup := besselI0_scaled_upper hs0LoR
    have hrat_pos : 0 < (ratToDyadLo cert.sqrtNumLo).val := by
      unfold Dyad.val; exact mul_pos (Nat.cast_pos.mpr hsqNumM) (by positivity)
    have hrat_le : (ratToDyadLo cert.sqrtNumLo).val ≤ Real.sqrt (2 * Real.pi * (1199 / 1200) * (s0LoQ : ℝ)) := by
      have := ratToDyadLo_le cert.sqrtNumLo
      rw [max_eq_right hsqNumR.le] at this
      exact this.trans hsq
    have h1 : 1 / Real.sqrt (2 * Real.pi * (1199 / 1200) * (s0LoQ : ℝ)) ≤
        (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.sqrtNumLo)).val := by
      have hd := Dyad.val_le_divHi 64 Dyad.one (ratToDyadLo cert.sqrtNumLo) hsqNumM.ne'
      have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
      rw [hone] at hd
      exact (one_div_le_one_div_of_le hrat_pos hrat_le).trans hd
    have h2 : Real.exp (-(1199 / 240000 : ℝ) * (s0LoQ : ℝ)) ≤ (expHiQ (-(1199 / 240000 : ℚ) * s0LoQ)).val := by
      simpa using expHiQ_sound hs0TailOk
    exact (hanti.trans hup).trans ((add_le_add h1 h2).trans (Dyad.val_le_addHi 64 _ _))
  have hpw_le : pwLo.val ≤ PW cert.n cert.w cert.wr := by
    have hpw_eq : pwLo.val = (cert.pwTarget : ℝ) / (unit64 : ℝ) := by
      dsimp only [pwLo, Dyad.val, unit64]
      rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]; norm_num
    rw [hpw_eq]; exact hpw_bound
  have hpw_pos : 0 < pwLo.val := by
    dsimp only [pwLo, Dyad.val]; exact mul_pos (Nat.cast_pos.mpr hpwPos) (by positivity)
  have hrat : Real.exp (-S0) * besselI0 S0 / PW cert.n cert.w cert.wr ≤ ratioHi.val := by
    have h1 : Real.exp (-S0) * besselI0 S0 / PW cert.n cert.w cert.wr ≤ besselS0Hi.val / pwLo.val :=
      div_le_div₀ (Dyad.val_nonneg _) hbS0 hpw_pos hpw_le
    exact h1.trans (Dyad.val_le_divHi 64 besselS0Hi pwLo hpwPos.ne')
  unfold m2F3Hi
  rw [sq]
  exact (mul_le_mul hrat hrat
    (div_nonneg (mul_nonneg (Real.exp_pos _).le (besselI0_nonneg _)) (hpw_pos.le.trans hpw_le))
    (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 ratioHi ratioHi)

lemma m2F4Hi_sound (cert : Model2Cert) (hT : 0 < cert.T) (hTM : 0 < (ratToDyadLo cert.T).m)
    (hwBoundOk : 2 * (cert.w * cert.wr) < 2 ^ 16)
    {prodVal : ℝ} (hprod_nn : 0 ≤ prodVal)
    (hprod_le : prodVal ≤ (expHiQ (2 * (cert.n : ℚ) * polyCosAvgQ cert.P)).val) :
    ((cert.T : ℝ)⁻¹ ^ (2 * (cert.w * cert.wr))) * prodVal ≤ (m2F4Hi cert).val := by
  have hTR : (0 : ℝ) < (cert.T : ℝ) := by exact_mod_cast hT
  set tInvHi := Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)
  have htinv : (cert.T : ℝ)⁻¹ ≤ tInvHi.val := by
    have h1 : 0 < (ratToDyadLo cert.T).val := by
      unfold Dyad.val; exact mul_pos (Nat.cast_pos.mpr hTM) (by positivity)
    have h2 : (ratToDyadLo cert.T).val ≤ (cert.T : ℝ) := by
      have := ratToDyadLo_le cert.T; rwa [max_eq_right hTR.le] at this
    have hd := Dyad.val_le_divHi 64 Dyad.one (ratToDyadLo cert.T) hTM.ne'
    have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
    rw [hone] at hd; rw [← one_div]
    exact (one_div_le_one_div_of_le h1 h2).trans hd
  have htpow : (cert.T : ℝ)⁻¹ ^ (2 * (cert.w * cert.wr)) ≤
      (Dyad.powHiAux 64 16 tInvHi (2 * (cert.w * cert.wr))).val :=
    (pow_le_pow_left₀ (by positivity) htinv _).trans (Dyad.val_le_powHiAux 64 16 tInvHi _ hwBoundOk)
  unfold m2F4Hi
  exact (mul_le_mul htpow hprod_le hprod_nn (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)

lemma m2_grid_sums_bound {n w wr : ℕ} [Fact (Nat.Prime n)] (hn9 : 9 ≤ n) (hw : w ≤ n) (hwr : wr ≤ n)
    {f : ZMod n} (hf : f ≠ 0) {κ T : ℚ} (hT : 0 < T) {P Q : Fin 9 → ℚ}
    (hpExpOk : expHiQOk (2 * (n : ℚ) * polyCosAvgQ P) = true)
    (hP_bound : ∀ c : ℝ, -1 ≤ c → c ≤ 1 → Real.log (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ≤ evalPoly P c)
    (hQ_bound : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      evalPoly Q c ≤ sjNum n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c)) /
        (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * c))) ^ 2) :
    (∏ j : ZMod n,
      (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))) ^ 2) ≤
      (expHiQ (2 * (n : ℚ) * polyCosAvgQ P)).val ∧
    (((n : ℚ) * polyCosAvgQ Q : ℚ) : ℝ) ≤
      ∑ j : ZMod n, ∑ k : Fin (min w wr),
        (hypProb n w wr k.val * ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) ^ k.val /
          M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))) *
        (hypProb n w wr (k.val + 1) * ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) ^ (k.val + 1) /
          M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))) := by
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  constructor
  · have hlog : ∀ j : ZMod n,
        (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))) ^ 2 ≤
        Real.exp (2 * evalPoly P (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) := fun j => by
      set y := M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))
      have hpos : 0 < y := M_H_pos hw hwr (by positivity)
      have h1 := hP_bound (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))) (Real.neg_one_le_cos _) (Real.cos_le_one _)
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
      have h3 : Real.exp (2 * Real.log y) = y ^ 2 := by
        rw [show (2 : ℝ) * Real.log y = ((2 : ℕ) : ℝ) * Real.log y by norm_num, Real.exp_nat_mul, Real.exp_log hpos]
      exact h3 ▸ h2
    calc ∏ j : ZMod n, (M_H n w wr ((T : ℝ) * Real.exp ((κ : ℝ) * Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))))) ^ 2
        ≤ ∏ j : ZMod n, Real.exp (2 * evalPoly P (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) := by
          gcongr with j _; exact hlog j
      _ = Real.exp (2 * ∑ j : ZMod n, evalPoly P (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)))) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ = Real.exp (((2 * (n : ℚ) * polyCosAvgQ P : ℚ) : ℝ)) := by
          rw [sum_evalPoly_cos_zmod hn9 hf P]; push_cast; ring_nf
      _ ≤ (expHiQ (2 * (n : ℚ) * polyCosAvgQ P)).val := expHiQ_sound hpExpOk
  · have hsj_eq : ∀ z : ℝ,
        (∑ k : Fin (min w wr),
          (hypProb n w wr k.val * z ^ k.val / M_H n w wr z) *
          (hypProb n w wr (k.val + 1) * z ^ (k.val + 1) / M_H n w wr z)) =
        sjNum n w wr z / (M_H n w wr z) ^ 2 := fun z => by
      unfold sjNum; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by
        rw [div_mul_div_comm, ← sq]; congr 1
        have hpow : z ^ (2 * k.val + 1) = z ^ k.val * z ^ (k.val + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
    simp_rw [hsj_eq]
    calc (((n : ℚ) * polyCosAvgQ Q : ℚ) : ℝ)
        = (n : ℝ) * (polyCosAvgQ Q : ℝ) := by push_cast; rfl
      _ = ∑ j : ZMod n, evalPoly Q (Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))) :=
          (sum_evalPoly_cos_zmod hn9 hf Q).symm
      _ ≤ ∑ j : ZMod n, sjNum n w wr _ / (M_H n w wr _) ^ 2 :=
          Finset.sum_le_sum fun j _ => hQ_bound _ (Real.neg_one_le_cos _) (Real.cos_le_one _)

/-- Master soundness theorem for `verifyModel2Cert`:
universally proves `probModel2 n w wr f (threshA n w wr η) ≤ 2 ^ (-targetQ / 100)`
for EVERY nonzero frequency `f : ZMod n`. -/
theorem verifyModel2Cert_sound (cert : Model2Cert) [Fact (Nat.Prime cert.n)]
    {f : ZMod cert.n} (hf : f ≠ 0)
    (hpw_bound : (cert.pwTarget : ℝ) / (unit64 : ℝ) ≤ PW cert.n cert.w cert.wr)
    (hc : verifyModel2Cert cert = true) :
    probModel2 cert.n cert.w cert.wr f (threshA cert.n cert.w cert.wr (cert.η : ℝ)) ≤
      (2 : ℝ) ^ (-(cert.targetQ : ℝ) / 100) := by
  unfold verifyModel2Cert at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn9, hw⟩, hwr⟩, hη⟩, haLo⟩, hκ⟩, hT⟩, hK⟩, hpwPos⟩, hsqDenPos⟩, hsqNumPos⟩,
    hsqNumM⟩, hTM⟩, haOk⟩, ⟨⟨hstep1, hstep2⟩, hstep3⟩⟩, hgridOk⟩, hs0Pos⟩, hf1Ok⟩, hsqrtDenOk⟩, htailExpOk⟩,
    hscaledI0Pos⟩, hnegXOk⟩, hsqrtNumOk⟩, hs0TailOk⟩, hwBoundOk⟩, hpExpOk⟩, htargetOk⟩ := hc
  have haLoR : (0 : ℝ) < (cert.aLo : ℝ) := by exact_mod_cast haLo
  have hκR : (0 : ℝ) < (cert.κ : ℝ) := by exact_mod_cast hκ
  have hTR : (0 : ℝ) < (cert.T : ℝ) := by exact_mod_cast hT
  have ha_le : (cert.aLo : ℝ) ≤ threshA cert.n cert.w cert.wr (cert.η : ℝ) := by
    unfold threshA varSingle
    refine sqrt_ge_of_sq_le haLoR.le ?_
    have h1 : ((cert.aLo * cert.aLo : ℚ) : ℝ) ≤
        ((2 * ((cert.w : ℚ) * ((cert.n - cert.w : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) *
          ((cert.wr : ℚ) * ((cert.n - cert.wr : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) * cert.η : ℚ) : ℝ) := by
      exact_mod_cast haOk
    have hn1 : ((cert.n - 1 : ℕ) : ℝ) = (cert.n : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ cert.n); simpa using this
    have hnw : ((cert.n - cert.w : ℕ) : ℝ) = (cert.n : ℝ) - (cert.w : ℝ) := Nat.cast_sub hw
    have hnwr : ((cert.n - cert.wr : ℕ) : ℝ) = (cert.n : ℝ) - (cert.wr : ℝ) := Nat.cast_sub hwr
    push_cast [hn1, hnw, hnwr] at h1
    linarith [sq (cert.aLo : ℝ)]
  have hPW_pos : 0 < PW cert.n cert.w cert.wr := by
    have hpos : (0 : ℝ) < (cert.pwTarget : ℝ) / (unit64 : ℝ) := by unfold unit64; positivity
    exact lt_of_lt_of_le hpos hpw_bound
  have hprop7 := model2_fourier_upper_bound (n := cert.n) (w := cert.w) (wr := cert.wr)
    hf haLoR hκR hTR hPW_pos hw hwr
  dsimp only at hprop7
  obtain ⟨hP_bound, hQ_bound⟩ := checkModel2Grid_sound hw hwr hκ.le hT ⟨hstep1, hstep2, hstep3⟩ hgridOk
  obtain ⟨hprod_le, hS0_ge⟩ := m2_grid_sums_bound hn9 hw hwr hf hT hpExpOk hP_bound hQ_bound
  have hf1 := m2F1Hi_sound cert hκ hf1Ok
  have hf2 := m2F2Hi_sound cert hκ haLo hsqDenPos hsqrtDenOk htailExpOk hscaledI0Pos hnegXOk
  have hf3 := m2F3Hi_sound cert hpwPos hsqNumPos hsqNumM hs0Pos hpw_bound hsqrtNumOk hs0TailOk hS0_ge
  have hf4 := m2F4Hi_sound cert hT hTM hwBoundOk (Finset.prod_nonneg fun _ _ => sq_nonneg _) hprod_le
  have h12 : Real.exp (2 * (cert.κ : ℝ) * Real.pi * ((cert.w * cert.wr : ℕ) : ℝ) / (cert.n : ℝ)) /
      besselI0 ((cert.κ : ℝ) * (cert.aLo : ℝ)) ≤ ((m2F1Hi cert).mulHi 64 (m2F2Hi cert)).val := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul hf1 hf2 (div_nonneg zero_le_one (besselI0_nonneg _)) (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
  have h123 := (mul_le_mul h12 hf3 (sq_nonneg _) (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
  have h1234 := (mul_le_mul h123 hf4 (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => sq_nonneg _)) (Dyad.val_nonneg _)).trans (Dyad.val_le_mulHi 64 _ _)
  calc probModel2 cert.n cert.w cert.wr f (threshA cert.n cert.w cert.wr (cert.η : ℝ))
      ≤ probModel2 cert.n cert.w cert.wr f (cert.aLo : ℝ) := probModel2_anti f ha_le
    _ ≤ _ := by simpa only [mul_assoc] using hprop7
    _ ≤ (m2TotalHi cert).val := h1234
    _ ≤ (2 : ℝ) ^ (-(cert.targetQ : ℝ) / 100) := Dyad.val_le_pow2_neg100 htargetOk

end FourierBounds.Cert
