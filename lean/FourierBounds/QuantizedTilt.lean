module

public import FourierBounds.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lemma 3: Quantized Envelopes, Tilted Generating Function, and DP Invariant (`lem:quantized-tilt`)

Proves:
1. Unimodal envelope bounds (`quantized_envelope_bounds`, `eq:env-lo`–`eq:env-hi`).
2. Exact tilted bivariate generating-function identity (`tilted_pmf_identity`, `eq:tilted-dp-id`)
   directly via finite sums over `R_w n w` and `ZMod n → Bool`.
3. Inductive DP pruning/truncation/rounding invariant (`dp_invariant_step`, `eq:dp-invariant`–`eq:dp-edrop`).
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset

/-- Cosine quantization enclosure `m j / L ≤ cos(2π(f*j)/n) ≤ m j / L + δ_c` (`eq:cos-quant`). -/
def CosQuant (n : ℕ) (f : ZMod n) (L : ℕ) (m : ZMod n → ℤ) (δ_c : ℝ) : Prop :=
  ∀ j : ZMod n,
    (m j : ℝ) / (L : ℝ) ≤ Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)) ∧
    Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ)) ≤ (m j : ℝ) / (L : ℝ) + δ_c

/-- Quantized integer sum `J(S) = ∑_{j ∈ S} m_j`. -/
def quantSum {n : ℕ} (m : ZMod n → ℤ) (S : Finset (ZMod n)) : ℤ :=
  ∑ j ∈ S, m j

/-- Deterministic enclosure `J(S)/L ≤ Re(û(f)) ≤ J(S)/L + w * δ_c` for `S ∈ R_w n w`. -/
lemma quantSum_enclosure {n w L : ℕ} [NeZero n] {f : ZMod n} {m : ZMod n → ℤ} {δ_c : ℝ}
    (hq : CosQuant n f L m δ_c) {S : Finset (ZMod n)} (hS : S ∈ R_w n w) :
    (quantSum m S : ℝ) / (L : ℝ) ≤ (fourierCoeff n f S).re ∧
    (fourierCoeff n f S).re ≤ (quantSum m S : ℝ) / (L : ℝ) + (w : ℝ) * δ_c := by
  simp only [R_w, Finset.mem_powersetCard] at hS
  rw [fourierCoeff_re, quantSum, Int.cast_sum, Finset.sum_div]
  constructor
  · exact Finset.sum_le_sum fun j _ => (hq j).1
  · calc
      ∑ j ∈ S, Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (n : ℝ))
          ≤ ∑ j ∈ S, ((m j : ℝ) / (L : ℝ) + δ_c) := Finset.sum_le_sum fun j _ => (hq j).2
      _ = (∑ j ∈ S, (m j : ℝ) / (L : ℝ)) + (S.card : ℝ) * δ_c := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (∑ j ∈ S, (m j : ℝ) / (L : ℝ)) + (w : ℝ) * δ_c := by rw [hS.2]

/-- Lower envelope of a unimodal function `Φ` over `[y, y + ε]` (`eq:env-lo`). -/
def unimodalEnvLo (Φ : ℝ → ℝ) (ε y : ℝ) : ℝ :=
  min (Φ y) (Φ (y + ε))

/-- Upper envelope of a unimodal function `Φ` peaking at `r` with value `M` over `[y, y + ε]` (`eq:env-hi`). -/
def unimodalEnvHi (Φ : ℝ → ℝ) (r M ε y : ℝ) : ℝ :=
  if y ≤ r ∧ r ≤ y + ε then M else max (Φ y) (Φ (y + ε))

/-- Pointwise unimodal envelope inequality on `[y, y + ε]`. -/
lemma unimodal_envelopes_pointwise {Φ : ℝ → ℝ} {r M ε y x : ℝ}
    (hinc : ∀ a b, a ≤ b → b ≤ r → Φ a ≤ Φ b)
    (hdec : ∀ a b, r ≤ a → a ≤ b → Φ b ≤ Φ a)
    (hmax : ∀ z, Φ z ≤ M)
    (hx1 : y ≤ x) (hx2 : x ≤ y + ε) :
    unimodalEnvLo Φ ε y ≤ Φ x ∧ Φ x ≤ unimodalEnvHi Φ r M ε y := by
  constructor
  · unfold unimodalEnvLo
    rcases le_or_gt x r with hxr | hrx
    · exact (min_le_left _ _).trans (hinc y x hx1 hxr)
    · exact (min_le_right _ _).trans (hdec x (y + ε) hrx.le hx2)
  · unfold unimodalEnvHi
    split_ifs with hpeak
    · exact hmax x
    · rcases le_or_gt (y + ε) r with h1 | h1
      · exact (hinc x (y + ε) hx2 h1).trans (le_max_right _ _)
      · have h2 : r < y := by
          by_contra hle; push Not at hle
          exact hpeak ⟨hle, h1.le⟩
        exact (hdec y x h2.le hx1).trans (le_max_left _ _)

/-- **Lemma 3(1)**: Quantized envelope bounds on `E[Φ(Re(û(f)))]`. -/
theorem quantized_envelope_bounds {n w L : ℕ} [NeZero n] {f : ZMod n} {m : ZMod n → ℤ} {δ_c : ℝ}
    (hq : CosQuant n f L m δ_c)
    {Φ : ℝ → ℝ} {r M : ℝ}
    (hinc : ∀ a b, a ≤ b → b ≤ r → Φ a ≤ Φ b)
    (hdec : ∀ a b, r ≤ a → a ≤ b → Φ b ≤ Φ a)
    (hmax : ∀ z, Φ z ≤ M) :
    expectSingle n w (fun S => unimodalEnvLo Φ ((w : ℝ) * δ_c) ((quantSum m S : ℝ) / (L : ℝ))) ≤
      expectSingle n w (fun S => Φ (fourierCoeff n f S).re) ∧
    expectSingle n w (fun S => Φ (fourierCoeff n f S).re) ≤
      expectSingle n w (fun S => unimodalEnvHi Φ r M ((w : ℝ) * δ_c) ((quantSum m S : ℝ) / (L : ℝ))) := by
  constructor
  · refine expectSingle_mono fun S hS => ?_
    obtain ⟨h1, h2⟩ := quantSum_enclosure hq hS
    exact (unimodal_envelopes_pointwise hinc hdec hmax h1 h2).1
  · refine expectSingle_mono fun S hS => ?_
    obtain ⟨h1, h2⟩ := quantSum_enclosure hq hS
    exact (unimodal_envelopes_pointwise hinc hdec hmax h1 h2).2

/-! ### Lemma 3(2): Exact tilted generating-function identity (`eq:tilted-dp-id`) -/

/-- Multiplicity `N_v = |{j ∈ ZMod n : m j = v}|` of quantized weight `v`. -/
def binCount (n : ℕ) [NeZero n] (m : ZMod n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter (fun j : ZMod n => m j = v)).card

/-- Tilted Bernoulli probability `q_v = T e^{κ v / L} / (1 + T e^{κ v / L})`. -/
def tiltedQ (L : ℕ) (κ T : ℝ) (v : ℤ) : ℝ :=
  (T * Real.exp (κ * (v : ℝ) / (L : ℝ))) / (1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ)))

/-- Joint probability mass `p_{κ, T}(w, k) = Pr[W̃ = w, J̃ = k]` of independent tilted
Bernoulli coordinates `b_j ~ Bernoulli(q_{m_j})`. -/
def tiltedProb (n L : ℕ) [NeZero n] (m : ZMod n → ℤ) (κ T : ℝ) (w : ℕ) (k : ℤ) : ℝ :=
  ∑ b : ZMod n → Bool,
    if (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w ∧
       (∑ j : ZMod n, if b j then m j else 0) = k
    then ∏ j : ZMod n, if b j then tiltedQ L κ T (m j) else 1 - tiltedQ L κ T (m j)
    else 0

lemma one_sub_tiltedQ (L : ℕ) (κ T : ℝ) (v : ℤ) (hT : 0 < T) :
    1 - tiltedQ L κ T v = 1 / (1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ))) := by
  unfold tiltedQ
  have hden : 0 < 1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ)) := by positivity
  field_simp [hden.ne']
  ring

/-- Product over `j ∈ ZMod n` grouped by bin values `v ∈ [-L, L]`. -/
lemma prod_zmod_eq_prod_bins {n L : ℕ} [NeZero n] {m : ZMod n → ℤ}
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) (g : ℤ → ℝ) :
    ∏ j : ZMod n, g (m j) =
      ∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (g v) ^ (binCount n m v) := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun j _ => hm j)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hcongr : ∏ j ∈ Finset.univ.filter (fun j => m j = v), g (m j) =
      ∏ _j ∈ Finset.univ.filter (fun j => m j = v), g v :=
    Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.prod_const, binCount]

/-- **Lemma 3(2), Eq. (`eq:tilted-dp-id`)**: Exact tilted identity for `Pr[J = k]`. -/
theorem tilted_pmf_identity {n w L : ℕ} [NeZero n] {m : ZMod n → ℤ}
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ))
    (κ : ℝ) {T : ℝ} (hT : 0 < T) (k : ℤ) :
    probSingle n w (fun S => quantSum m S = k) =
      (T⁻¹ ^ w * Real.exp (-κ * (k : ℝ) / (L : ℝ)) / (n.choose w : ℝ)) *
      (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) *
      tiltedProb n L m κ T w k := by
  let Z : ℝ := ∏ j : ZMod n, (1 + T * Real.exp (κ * (m j : ℝ) / (L : ℝ)))
  have hZ_eq : Z = ∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ))) ^ (binCount n m v) :=
    prod_zmod_eq_prod_bins hm (fun v => 1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ)))
  have hZ_pos : 0 < Z := Finset.prod_pos fun j _ => by positivity
  rw [← hZ_eq]
  -- For any `b : ZMod n → Bool` with weight `w` and sum `k`, compute its tilted product
  have hterm : ∀ b : ZMod n → Bool,
      (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w →
      (∑ j : ZMod n, if b j then m j else 0) = k →
      (∏ j : ZMod n, if b j then tiltedQ L κ T (m j) else 1 - tiltedQ L κ T (m j)) =
        T ^ w * Real.exp (κ * (k : ℝ) / (L : ℝ)) / Z := by
    intro b hbw hbk
    have h1 : ∀ j : ZMod n,
        (if b j then tiltedQ L κ T (m j) else 1 - tiltedQ L κ T (m j)) =
        (if b j then T * Real.exp (κ * (m j : ℝ) / (L : ℝ)) else 1) /
          (1 + T * Real.exp (κ * (m j : ℝ) / (L : ℝ))) := by
      intro j
      cases b j
      · simp [one_sub_tiltedQ L κ T (m j) hT]
      · simp [tiltedQ]
    simp_rw [h1]
    rw [Finset.prod_div_distrib]
    congr 1
    -- Split numerator product into `T ^ w * exp(κ * k / L)`
    have hsplit : ∀ j : ZMod n,
        (if b j then T * Real.exp (κ * (m j : ℝ) / (L : ℝ)) else (1 : ℝ)) =
        (if b j then T else 1) * Real.exp (if b j then κ * (m j : ℝ) / (L : ℝ) else 0) := by
      intro j; cases b j <;> simp
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    · have hTpow : ∀ j : ZMod n, (if b j then T else (1 : ℝ)) = T ^ (if b j then (1 : ℕ) else 0) := by
        intro j; cases b j <;> simp
      simp_rw [hTpow]
      rw [Finset.prod_pow_eq_pow_sum, hbw]
    · congr 1
      have hexp : ∀ j : ZMod n,
          (if b j then κ * (m j : ℝ) / (L : ℝ) else (0 : ℝ)) =
          κ * ((if b j then m j else (0 : ℤ)) : ℝ) / (L : ℝ) := by
        intro j; cases b j <;> simp
      simp_rw [hexp]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hcast : (∑ i : ZMod n, if b i = true then (m i : ℝ) else ((0 : ℤ) : ℝ)) = (k : ℝ) := by
        rw [← hbk, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases b i <;> simp
      rw [hcast]
  -- Simplify `tiltedProb` to `count * (T^w * exp(κ k / L) / Z)`
  have htilted_eq :
      tiltedProb n L m κ T w k =
        ((Finset.univ.filter (fun b : ZMod n → Bool =>
          (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w ∧
          (∑ j : ZMod n, if b j then m j else 0) = k)).card : ℝ) *
        (T ^ w * Real.exp (κ * (k : ℝ) / (L : ℝ)) / Z) := by
    unfold tiltedProb
    rw [← Finset.sum_filter]
    have hcongr :
        (∑ b ∈ Finset.univ.filter (fun b : ZMod n → Bool =>
            (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w ∧
            (∑ j : ZMod n, if b j then m j else 0) = k),
          ∏ j : ZMod n, if b j then tiltedQ L κ T (m j) else 1 - tiltedQ L κ T (m j)) =
        (∑ _b ∈ Finset.univ.filter (fun b : ZMod n → Bool =>
            (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w ∧
            (∑ j : ZMod n, if b j then m j else 0) = k),
          T ^ w * Real.exp (κ * (k : ℝ) / (L : ℝ)) / Z) :=
      Finset.sum_congr rfl fun b hb => hterm b (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp hb).2.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  -- Bijection between `{S ∈ R_w n w | quantSum m S = k}` and `{b : ZMod n → Bool | wt b = w ∧ sum b = k}`
  have hcard_eq :
      ((R_w n w).filter (fun S => quantSum m S = k)).card =
      (Finset.univ.filter (fun b : ZMod n → Bool =>
        (∑ j : ZMod n, if b j then (1 : ℕ) else 0) = w ∧
        (∑ j : ZMod n, if b j then m j else 0) = k)).card := by
    refine Finset.card_bij (fun S _ => fun j : ZMod n => decide (j ∈ S)) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      obtain ⟨hSR, hSk⟩ := hS
      simp only [R_w, Finset.mem_powersetCard] at hSR
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]
        have : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
        rw [this, hSR.2]
      · simp only [decide_eq_true_eq, ← Finset.sum_filter]
        have : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
        rw [this]
        exact hSk
    · intro S₁ _ S₂ _ h
      ext j
      have hj := congrFun h j
      simpa using hj
    · intro b hb
      rw [Finset.mem_filter] at hb
      let S : Finset (ZMod n) := Finset.univ.filter (fun j => b j = true)
      refine ⟨S, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp only [R_w, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          have h1 := hb.2.1
          simp only [Finset.sum_boole, Nat.cast_id] at h1
          exact h1
        · unfold quantSum
          have h2 := hb.2.2
          rwa [← Finset.sum_filter] at h2
      · funext j
        simp [S]
  -- Conclude by canceling `T⁻¹^w * T^w`, `exp(-κ k / L) * exp(κ k / L)`, and `Z / Z`
  rw [htilted_eq]
  unfold probSingle expectSingle
  rw [Finset.sum_boole, hcard_eq]
  have hTw : T⁻¹ ^ w * T ^ w = 1 := by rw [← mul_pow, inv_mul_cancel₀ hT.ne', one_pow]
  have hexp : Real.exp (-κ * (k : ℝ) / (L : ℝ)) * Real.exp (κ * (k : ℝ) / (L : ℝ)) = 1 := by
    rw [← Real.exp_add]
    have : -κ * (k : ℝ) / (L : ℝ) + κ * (k : ℝ) / (L : ℝ) = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    ((#(Finset.univ.filter fun b : ZMod n → Bool =>
        (∑ j : ZMod n, if b j then 1 else 0) = w ∧ (∑ j : ZMod n, if b j then m j else 0) = k) : ℝ)) /
        (n.choose w : ℝ)
        = (T⁻¹ ^ w * T ^ w) * (Real.exp (-κ * (k : ℝ) / (L : ℝ)) * Real.exp (κ * (k : ℝ) / (L : ℝ))) *
          (Z / Z) *
          ((#(Finset.univ.filter fun b : ZMod n → Bool =>
            (∑ j : ZMod n, if b j then 1 else 0) = w ∧ (∑ j : ZMod n, if b j then m j else 0) = k) : ℝ)) /
            (n.choose w : ℝ) := by rw [hTw, hexp, div_self hZ_pos.ne']; ring
    _ = _ := by ring

/-! ### Section B.2: Inductive DP pruning, truncation, and rounding invariant (`eq:dp-invariant`–`eq:dp-edrop`) -/

/-- **Section B.2 DP Invariant Step**: Given an exact nonnegative table `P_prev` enclosed by
`α_prev * P_tilde_prev ≤ P_prev ≤ β_prev * P_tilde_prev + E_prev` with `∑ E_prev ≤ e_prev`,
pre-convolution pruning `P_tilde_prev = P_kept + P_pruned`, binomial tail truncation
`b = b_kept + b_tail` (with `∑ b = 1`), and nonnegative rounding factor `γ ≥ 1` satisfying
`γ⁻¹ * P_tilde_next ≤ conv P_kept b_kept ≤ γ * P_tilde_next`, the updated table satisfies
`eq:dp-invariant` with `α_next = α_prev / γ`, `β_next = β_prev * γ`, and `e_next` given by
`eq:dp-edrop`. -/
theorem dp_invariant_step {ι : Type*} [Fintype ι] [AddCommGroup ι]
    {P_prev P_tilde_prev P_kept P_pruned E_prev P_tilde_next : ι → ℝ}
    {b_exact b_kept b_tail : ι → ℝ}
    {α_prev β_prev e_prev γ : ℝ}
    (hα_nn : 0 ≤ α_prev) (hβ_nn : 0 ≤ β_prev)
    (hsplit_P : ∀ x, P_tilde_prev x = P_kept x + P_pruned x)
    (hkept_nn : ∀ x, 0 ≤ P_kept x) (hpruned_nn : ∀ x, 0 ≤ P_pruned x)
    (hE_nn : ∀ x, 0 ≤ E_prev x)
    (hsplit_b : ∀ d, b_exact d = b_kept d + b_tail d)
    (hb_kept_nn : ∀ d, 0 ≤ b_kept d) (hb_tail_nn : ∀ d, 0 ≤ b_tail d)
    (hb_sum_le : ∑ d : ι, b_exact d ≤ 1)
    (hinv_lo : ∀ x, α_prev * P_tilde_prev x ≤ P_prev x)
    (hinv_hi : ∀ x, P_prev x ≤ β_prev * P_tilde_prev x + E_prev x)
    (he_prev : ∑ x : ι, E_prev x ≤ e_prev)
    (hround_lo : ∀ x, γ⁻¹ * P_tilde_next x ≤ ∑ d : ι, P_kept (x - d) * b_kept d)
    (hround_hi : ∀ x, ∑ d : ι, P_kept (x - d) * b_kept d ≤ γ * P_tilde_next x) :
    let P_next : ι → ℝ := fun x => ∑ d : ι, P_prev (x - d) * b_exact d
    let E_next : ι → ℝ := fun x =>
      ∑ d : ι, (β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d +
      ∑ d : ι, β_prev * P_kept (x - d) * b_tail d
    (∀ x, (α_prev / γ) * P_tilde_next x ≤ P_next x) ∧
    (∀ x, P_next x ≤ (β_prev * γ) * P_tilde_next x + E_next x) ∧
    (∀ x, 0 ≤ E_next x) ∧
    (∑ x : ι, E_next x ≤ e_prev + β_prev * (∑ x : ι, P_pruned x) +
      β_prev * (∑ x : ι, P_kept x) * (∑ d : ι, b_tail d)) := by
  have hb_nn : ∀ d, 0 ≤ b_exact d := fun d => by rw [hsplit_b]; exact add_nonneg (hb_kept_nn d) (hb_tail_nn d)
  have hshift_sum : ∀ (f : ι → ℝ) (d : ι), ∑ x : ι, f (x - d) = ∑ x : ι, f x := fun f d =>
    Fintype.sum_equiv (Equiv.subRight d) _ _ (fun _ => rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Lower bound
    intro x
    calc
      (α_prev / γ) * P_tilde_next x = α_prev * (γ⁻¹ * P_tilde_next x) := by ring
      _ ≤ α_prev * ∑ d : ι, P_kept (x - d) * b_kept d := mul_le_mul_of_nonneg_left (hround_lo x) hα_nn
      _ = ∑ d : ι, (α_prev * P_kept (x - d)) * b_kept d := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ d : ι, P_prev (x - d) * b_exact d := by
            refine Finset.sum_le_sum fun d _ => ?_
            have h1 : α_prev * P_kept (x - d) ≤ P_prev (x - d) := by
              have hle : P_kept (x - d) ≤ P_tilde_prev (x - d) := by rw [hsplit_P]; linarith [hpruned_nn (x - d)]
              exact (mul_le_mul_of_nonneg_left hle hα_nn).trans (hinv_lo (x - d))
            have h2 : b_kept d ≤ b_exact d := by rw [hsplit_b]; linarith [hb_tail_nn d]
            exact mul_le_mul h1 h2 (hb_kept_nn d) (le_trans (mul_nonneg hα_nn (hkept_nn _)) h1)
  · -- Upper bound
    intro x
    calc
      ∑ d : ι, P_prev (x - d) * b_exact d
          ≤ ∑ d : ι, (β_prev * P_tilde_prev (x - d) + E_prev (x - d)) * b_exact d :=
            Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hinv_hi (x - d)) (hb_nn d)
      _ = ∑ d : ι, (β_prev * P_kept (x - d) * b_kept d) +
          ∑ d : ι, ((β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d +
                    β_prev * P_kept (x - d) * b_tail d) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hsplit_P (x - d), hsplit_b d]
            ring
      _ = β_prev * (∑ d : ι, P_kept (x - d) * b_kept d) +
          (∑ d : ι, (β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d +
           ∑ d : ι, β_prev * P_kept (x - d) * b_tail d) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (β_prev * γ) * P_tilde_next x +
          (∑ d : ι, (β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d +
           ∑ d : ι, β_prev * P_kept (x - d) * b_tail d) := by
            linarith [mul_le_mul_of_nonneg_left (hround_hi x) hβ_nn]
  · -- Nonnegativity of `E_next`
    intro x
    exact add_nonneg
      (Finset.sum_nonneg fun d _ => mul_nonneg (add_nonneg (mul_nonneg hβ_nn (hpruned_nn _)) (hE_nn _)) (hb_nn d))
      (Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg hβ_nn (hkept_nn _)) (hb_tail_nn d))
  · -- `ℓ¹` mass bound (`eq:dp-edrop`)
    rw [Finset.sum_add_distrib]
    have h1 : (∑ x : ι, ∑ d : ι, (β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d) ≤
        e_prev + β_prev * ∑ x : ι, P_pruned x := by
      rw [Finset.sum_comm]
      have hinner : ∀ d : ι,
          (∑ x : ι, (β_prev * P_pruned (x - d) + E_prev (x - d)) * b_exact d) =
          (β_prev * (∑ x : ι, P_pruned x) + ∑ x : ι, E_prev x) * b_exact d := by
        intro d
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sum P_pruned d, hshift_sum E_prev d]
      simp_rw [hinner, ← Finset.mul_sum]
      have hnn : 0 ≤ β_prev * (∑ x : ι, P_pruned x) + ∑ x : ι, E_prev x :=
        add_nonneg (mul_nonneg hβ_nn (Finset.sum_nonneg fun x _ => hpruned_nn x))
          (Finset.sum_nonneg fun x _ => hE_nn x)
      calc
        (β_prev * (∑ x : ι, P_pruned x) + ∑ x : ι, E_prev x) * ∑ d : ι, b_exact d
            ≤ (β_prev * (∑ x : ι, P_pruned x) + ∑ x : ι, E_prev x) * 1 :=
              mul_le_mul_of_nonneg_left hb_sum_le hnn
        _ ≤ e_prev + β_prev * ∑ x : ι, P_pruned x := by linarith
    have h2 : (∑ x : ι, ∑ d : ι, β_prev * P_kept (x - d) * b_tail d) =
        β_prev * (∑ x : ι, P_kept x) * (∑ d : ι, b_tail d) := by
      rw [Finset.sum_comm]
      have hinner : ∀ d : ι, (∑ x : ι, β_prev * P_kept (x - d) * b_tail d) =
          (β_prev * ∑ x : ι, P_kept x) * b_tail d := by
        intro d
        rw [← Finset.sum_mul, ← Finset.mul_sum, hshift_sum P_kept d]
      simp_rw [hinner, ← Finset.mul_sum]
    linarith

end FourierBounds
