module

public import FourierBounds.MonotoneKernel

/-!
# Proposition 7: Measure Domination and Radial Grid Construction (`prop:cyclic-measure-dom`)

Proves 1D finite-measure domination via finite summation by parts (zero measure theory),
lifts it to the four-factor cyclic inner product with general monotone product-grid
rounding (and the uniform-`Δ_P` corollary `eq:cyclic-two-sided`), and proves the radial
grid-measure construction for `μ_w⁻` and `μ_w⁺` from Section B.3.
-/

@[expose] public section

noncomputable section

namespace FourierBounds

open Finset

/-- A finitely supported nonnegative discrete measure on `ℝ_≥0`. -/
structure DiscMeas where
  M : ℕ
  pt : Fin M → ℝ
  wt : Fin M → ℝ
  pt_nonneg : ∀ i, 0 ≤ pt i
  wt_nonneg : ∀ i, 0 ≤ wt i

namespace DiscMeas

/-- Tail mass `μ([t, ∞)) = ∑_{i : pt i ≥ t} wt i`. -/
def tail (μ : DiscMeas) (t : ℝ) : ℝ :=
  ∑ i : Fin μ.M, if t ≤ μ.pt i then μ.wt i else 0

/-- Integral `∫ h dμ = ∑_i wt i * h (pt i)`. -/
def integral (μ : DiscMeas) (h : ℝ → ℝ) : ℝ :=
  ∑ i : Fin μ.M, μ.wt i * h (μ.pt i)

lemma tail_nonneg (μ : DiscMeas) (t : ℝ) : 0 ≤ μ.tail t :=
  Finset.sum_nonneg fun i _ => by split_ifs; exact μ.wt_nonneg i; exact le_rfl

lemma integral_nonneg (μ : DiscMeas) {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ x → 0 ≤ h x) :
    0 ≤ μ.integral h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.wt_nonneg i) (hh _ (μ.pt_nonneg i))

/-- Empirical discrete measure of `|û(f)|` for a uniform weight-`w` support. -/
def empiricalSingle (n w : ℕ) [NeZero n] (f : ZMod n) : DiscMeas where
  M := (R_w n w).card
  pt i := ‖fourierCoeff n f ((R_w n w).equivFin.symm i).val‖
  wt _ := 1 / (n.choose w : ℝ)
  pt_nonneg _ := norm_nonneg _
  wt_nonneg _ := by positivity

lemma empiricalSingle_integral (n w : ℕ) [NeZero n] (f : ZMod n) (h : ℝ → ℝ) :
    (empiricalSingle n w f).integral h =
      expectSingle n w (fun S => h ‖fourierCoeff n f S‖) := by
  unfold integral empiricalSingle expectSingle
  simp only [one_div_mul_eq_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_attach (R_w n w) (fun S => h ‖fourierCoeff n f S‖)]
  exact Fintype.sum_equiv (R_w n w).equivFin.symm
    (fun i => h ‖fourierCoeff n f ((R_w n w).equivFin.symm i).val‖)
    (fun S : {x // x ∈ R_w n w} => h ‖fourierCoeff n f S.val‖)
    (fun _ => rfl)

lemma empiricalSingle_tail (n w : ℕ) [NeZero n] (f : ZMod n) (t : ℝ) :
    (empiricalSingle n w f).tail t =
      probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖) := by
  have h1 : (empiricalSingle n w f).tail t =
      (empiricalSingle n w f).integral (fun r => if t ≤ r then (1 : ℝ) else 0) := by
    unfold tail integral
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t ≤ (empiricalSingle n w f).pt i <;> simp [h]
  rw [h1, empiricalSingle_integral]
  rfl

end DiscMeas

/-! ### 1D finite-measure domination via finite summation by parts -/

/-- Exact telescoping representation of a function `h` on a strictly increasing finite
list of points `z_0 < z_1 < ... < z_{K-1}`. -/
lemma nondecreasing_telescope {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) (hz : StrictMono z)
    (h : ℝ → ℝ) (i : Fin K) :
    h (z i) =
      h (z ⟨0, hK⟩) * (if z ⟨0, hK⟩ ≤ z i then 1 else 0) +
      ∑ s : Fin K,
        if h0 : 0 < s.val then
          (h (z s) - h (z ⟨s.val - 1, by omega⟩)) * (if z s ≤ z i then 1 else 0)
        else 0 := by
  have hi0 : z ⟨0, hK⟩ ≤ z i := hz.monotone (Nat.zero_le i.val)
  simp only [hi0, ↓reduceIte, mul_one]
  have hsum : ∀ (m : ℕ) (hm : m < K),
      (∑ s : Fin K,
        if h0 : 0 < s.val then
          (h (z s) - h (z ⟨s.val - 1, by omega⟩)) * (if z s ≤ z ⟨m, hm⟩ then 1 else 0)
        else 0) =
      h (z ⟨m, hm⟩) - h (z ⟨0, hK⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [sub_self]
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with h0 hle
      · exfalso
        have hlt : z ⟨0, hm⟩ < z s := hz (show (⟨0, hm⟩ : Fin K) < s from h0)
        linarith
      · simp
      · rfl
    | succ m ih =>
      intro hm
      have hm' : m < K := by omega
      have hdiff : ∀ s : Fin K,
          (if h0 : 0 < s.val then
            (h (z s) - h (z ⟨s.val - 1, by omega⟩)) * (if z s ≤ z ⟨m + 1, hm⟩ then 1 else 0)
          else 0) =
          (if h0 : 0 < s.val then
            (h (z s) - h (z ⟨s.val - 1, by omega⟩)) * (if z s ≤ z ⟨m, hm'⟩ then 1 else 0)
          else 0) +
          (if s = ⟨m + 1, hm⟩ then h (z ⟨m + 1, hm⟩) - h (z ⟨m, hm'⟩) else 0) := by
        intro s
        by_cases hsm : s = ⟨m + 1, hm⟩
        · subst hsm
          have hnot : ¬ z ⟨m + 1, hm⟩ ≤ z ⟨m, hm'⟩ :=
            not_le.mpr (hz (show (⟨m, hm'⟩ : Fin K) < ⟨m + 1, hm⟩ by simp))
          simp [hnot]
        · simp only [hsm, ↓reduceIte, add_zero]
          by_cases h0 : 0 < s.val
          · simp only [h0, ↓reduceDIte]
            by_cases hle1 : z s ≤ z ⟨m + 1, hm⟩
            · by_cases hle2 : z s ≤ z ⟨m, hm'⟩
              · simp [hle1, hle2]
              · exfalso
                have hs_le : s.val ≤ m + 1 := by
                  by_contra hgt; push Not at hgt
                  have := hz (show (⟨m + 1, hm⟩ : Fin K) < s from hgt)
                  linarith
                have hs_ne : s.val ≠ m + 1 := fun h => hsm (Fin.ext h)
                have hs_lem : s ≤ ⟨m, hm'⟩ := by
                  change s.val ≤ m; omega
                exact hle2 (hz.monotone hs_lem)
            · by_cases hle2 : z s ≤ z ⟨m, hm'⟩
              · exfalso
                have hstep : (⟨m, hm'⟩ : Fin K) ≤ ⟨m + 1, hm⟩ := Nat.le_succ m
                exact hle1 (le_trans hle2 (hz.monotone hstep))
              · simp [hle1, hle2]
          · simp [h0]
      simp_rw [hdiff]
      rw [Finset.sum_add_distrib, ih hm', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  have hfin := hsum i.val i.isLt
  simp only [Fin.eta] at hfin
  linarith

/-- **1D Finite-Measure Domination**: If `μ₁([t, ∞)) ≤ μ₂([t, ∞))` for all `t ≥ 0`, then
`∫ h dμ₁ ≤ ∫ h dμ₂` for every nondecreasing nonnegative function `h` on `ℝ_≥0`. -/
theorem discMeas_integral_le {μ₁ μ₂ : DiscMeas}
    (hdom : ∀ t : ℝ, 0 ≤ t → μ₁.tail t ≤ μ₂.tail t)
    {h : ℝ → ℝ} (hnn : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → h x ≤ h y) :
    μ₁.integral h ≤ μ₂.integral h := by
  let S : Finset ℝ :=
    (Finset.univ.image μ₁.pt) ∪ (Finset.univ.image μ₂.pt)
  by_cases hS : S.Nonempty
  · let K := S.card
    have hK : 0 < K := Finset.Nonempty.card_pos hS
    let e := S.orderEmbOfFin rfl
    let z : Fin K → ℝ := fun i => e i
    have hz_mono : StrictMono z := e.strictMono
    have hz_nn : ∀ i : Fin K, 0 ≤ z i := by
      intro i
      have hmem : z i ∈ S := S.orderEmbOfFin_mem rfl i
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
      rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ <;> rw [← hj]
      · exact μ₁.pt_nonneg j
      · exact μ₂.pt_nonneg j
    have hrep : ∀ μ : DiscMeas, (∀ i, μ.pt i ∈ S) →
        μ.integral h =
          h (z ⟨0, hK⟩) * μ.tail (z ⟨0, hK⟩) +
          ∑ s : Fin K,
            (if h0 : 0 < s.val then h (z s) - h (z ⟨s.val - 1, by omega⟩) else 0) * μ.tail (z s) := by
      intro μ hμS
      unfold DiscMeas.integral DiscMeas.tail
      have hpt : ∀ j : Fin μ.M,
          μ.wt j * h (μ.pt j) =
            μ.wt j * (h (z ⟨0, hK⟩) * (if z ⟨0, hK⟩ ≤ μ.pt j then 1 else 0)) +
            ∑ s : Fin K,
              μ.wt j * ((if h0 : 0 < s.val then h (z s) - h (z ⟨s.val - 1, by omega⟩) else 0) *
                (if z s ≤ μ.pt j then 1 else 0)) := by
        intro j
        obtain ⟨idx, hidx⟩ : ∃ idx : Fin K, z idx = μ.pt j := by
          have hmem : μ.pt j ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]; exact hμS j
          rcases hmem with ⟨idx, hidx⟩
          exact ⟨idx, hidx⟩
        rw [← hidx, nondecreasing_telescope hK z hz_mono h idx, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    have h1S : ∀ i, μ₁.pt i ∈ S := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h2S : ∀ i, μ₂.pt i ∈ S := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hrep μ₁ h1S, hrep μ₂ h2S]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hdom _ (hz_nn ⟨0, hK⟩)) (hnn _ (hz_nn ⟨0, hK⟩))
    · refine Finset.sum_le_sum fun s _ => ?_
      apply mul_le_mul_of_nonneg_left (hdom _ (hz_nn s))
      split_ifs with h0
      · exact sub_nonneg.mpr (hmono _ _ (hz_nn ⟨s.val - 1, by omega⟩) (hz_mono.monotone (Fin.mk_le_mk.mpr (by omega))))
      · exact le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 : μ₁.M = 0 := by
      by_contra hne
      have : (Finset.univ.image μ₁.pt).Nonempty :=
        Finset.Nonempty.image ⟨⟨0, Nat.pos_of_ne_zero hne⟩, Finset.mem_univ _⟩ _
      have : S.Nonempty := this.mono Finset.subset_union_left
      rw [hS] at this; exact Finset.not_nonempty_empty this
    have h2 : μ₂.M = 0 := by
      by_contra hne
      have : (Finset.univ.image μ₂.pt).Nonempty :=
        Finset.Nonempty.image ⟨⟨0, Nat.pos_of_ne_zero hne⟩, Finset.mem_univ _⟩ _
      have : S.Nonempty := this.mono Finset.subset_union_right
      rw [hS] at this; exact Finset.not_nonempty_empty this
    unfold DiscMeas.integral
    have h1_empty : Finset.univ (α := Fin μ₁.M) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i; have := i.isLt; omega
    have h2_empty : Finset.univ (α := Fin μ₂.M) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i; have := i.isLt; omega
    rw [h1_empty, h2_empty]
    simp

/-! ### Proposition 7: Four-factor measure domination (`prop:cyclic-measure-dom`) -/

/-- Pushforward of `μ₁ ⊗ μ₂` under `(r₁, r₂) ↦ g (r₁ * r₂)` as a finite discrete measure. -/
def DiscMeas.productPushforward (μ₁ μ₂ : DiscMeas) (g : ℝ → ℝ)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) : DiscMeas where
  M := μ₁.M * μ₂.M
  pt idx :=
    let p := finProdFinEquiv.symm idx
    g (μ₁.pt p.1 * μ₂.pt p.2)
  wt idx :=
    let p := finProdFinEquiv.symm idx
    μ₁.wt p.1 * μ₂.wt p.2
  pt_nonneg _ := hg _ (mul_nonneg (μ₁.pt_nonneg _) (μ₂.pt_nonneg _))
  wt_nonneg _ := mul_nonneg (μ₁.wt_nonneg _) (μ₂.wt_nonneg _)

/-- Double integral against a product pushforward equals the 2-fold sum over `(i, j)`. -/
lemma DiscMeas.productPushforward_integral (μ₁ μ₂ : DiscMeas) (g : ℝ → ℝ)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (h : ℝ → ℝ) :
    (μ₁.productPushforward μ₂ g hg).integral h =
      ∑ i : Fin μ₁.M, ∑ j : Fin μ₂.M, μ₁.wt i * μ₂.wt j * h (g (μ₁.pt i * μ₂.pt j)) := by
  unfold DiscMeas.integral DiscMeas.productPushforward
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm
    (fun idx => μ₁.wt (finProdFinEquiv.symm idx).1 * μ₂.wt (finProdFinEquiv.symm idx).2 *
      h (g (μ₁.pt (finProdFinEquiv.symm idx).1 * μ₂.pt (finProdFinEquiv.symm idx).2)))
    (fun p : Fin μ₁.M × Fin μ₂.M => μ₁.wt p.1 * μ₂.wt p.2 * h (g (μ₁.pt p.1 * μ₂.pt p.2)))
    (fun _ => rfl)

/-- Helper: reindexing the 4-fold sum `(i, j, k, l)` to `(i, k, l, j)`. -/
private lemma four_fold_sum_reorder (μ₁ μ₂ : DiscMeas) (K : ℝ → ℝ → ℝ) :
    (∑ i : Fin μ₁.M, ∑ j : Fin μ₂.M, μ₁.wt i * μ₂.wt j *
      (∑ k : Fin μ₁.M, ∑ l : Fin μ₂.M, μ₁.wt k * μ₂.wt l * K (μ₁.pt i * μ₂.pt j) (μ₁.pt k * μ₂.pt l))) =
    μ₁.integral fun x => μ₁.integral fun y =>
      μ₂.integral fun r1 => μ₂.integral fun r2 => K (x * r2) (y * r1) := by
  unfold DiscMeas.integral
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Proposition 7 (General monotone-grid form)**: For any monotone grid rounding maps
`g⁻(x) ≤ x ≤ g⁺(x)`, the cyclic-noise tail `Pr[|N̂(f)| ≥ A]` is sandwiched by the double
sums of `Ψ_n⁻` and `Ψ_n⁺` against the pushed-forward product measures. -/
theorem cyclic_measure_domination_general {n w wr : ℕ} [Fact (Nat.Prime n)]
    {f : ZMod n} (hf : f ≠ 0) {A : ℝ} (hA : 0 < A)
    {μw_lo μw_hi μwr_lo μwr_hi : DiscMeas}
    (hw_lo : ∀ t ≥ 0, μw_lo.tail t ≤ probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖))
    (hw_hi : ∀ t ≥ 0, probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖) ≤ μw_hi.tail t)
    (hwr_lo : ∀ t ≥ 0, μwr_lo.tail t ≤ probSingle n wr (fun S => t ≤ ‖fourierCoeff n f S‖))
    (hwr_hi : ∀ t ≥ 0, probSingle n wr (fun S => t ≤ ‖fourierCoeff n f S‖) ≤ μwr_hi.tail t)
    (gLo gHi : ℝ → ℝ)
    (hgLo_nn : ∀ x ≥ 0, 0 ≤ gLo x) (hgLo_le : ∀ x ≥ 0, gLo x ≤ x)
    (hgHi_nn : ∀ x ≥ 0, 0 ≤ gHi x) (hgHi_ge : ∀ x ≥ 0, x ≤ gHi x) :
    let νLo := μw_lo.productPushforward μwr_lo gLo hgLo_nn
    let νHi := μw_hi.productPushforward μwr_hi gHi hgHi_nn
    (νLo.integral fun p₁ => νLo.integral fun p₂ => psiNMinus n A p₁ p₂) ≤ probCyclic n w wr f A ∧
    probCyclic n w wr f A ≤ (νHi.integral fun p₁ => νHi.integral fun p₂ => psiNPlus n A p₁ p₂) := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  let ew := DiscMeas.empiricalSingle n w f
  let ewr := DiscMeas.empiricalSingle n wr f
  have hlo_emp :
      (ew.integral fun x => ew.integral fun y => ewr.integral fun r1 => ewr.integral fun r2 =>
        psiNMinus n A (x * r2) (y * r1)) ≤ probCyclic n w wr f A := by
    rw [phase_shift_pair hf hA]
    simp only [ew, ewr, DiscMeas.empiricalSingle_integral]
    unfold expectCyclic
    refine expectSingle_mono fun x _ => expectSingle_mono fun y _ =>
      expectSingle_mono fun r1 _ => expectSingle_mono fun r2 _ => ?_
    dsimp only
    have h := (arc_discrete_bounds hn_pos hA
      (norm_nonneg (fourierCoeff n f x * fourierCoeff n f r2))
      (norm_nonneg (fourierCoeff n f y * fourierCoeff n f r1))
      (Complex.arg (fourierCoeff n f y * fourierCoeff n f r1) -
       Complex.arg (fourierCoeff n f x * fourierCoeff n f r2))).1
    simpa only [norm_mul] using h
  have hhi_emp :
      probCyclic n w wr f A ≤
      (ew.integral fun x => ew.integral fun y => ewr.integral fun r1 => ewr.integral fun r2 =>
        psiNPlus n A (x * r2) (y * r1)) := by
    rw [phase_shift_pair hf hA]
    simp only [ew, ewr, DiscMeas.empiricalSingle_integral]
    unfold expectCyclic
    refine expectSingle_mono fun x _ => expectSingle_mono fun y _ =>
      expectSingle_mono fun r1 _ => expectSingle_mono fun r2 _ => ?_
    dsimp only
    have h := (arc_discrete_bounds hn_pos hA
      (norm_nonneg (fourierCoeff n f x * fourierCoeff n f r2))
      (norm_nonneg (fourierCoeff n f y * fourierCoeff n f r1))
      (Complex.arg (fourierCoeff n f y * fourierCoeff n f r1) -
       Complex.arg (fourierCoeff n f x * fourierCoeff n f r2))).2
    simpa only [norm_mul] using h
  have hew_lo : ∀ t ≥ 0, μw_lo.tail t ≤ ew.tail t := fun t ht => by
    rw [DiscMeas.empiricalSingle_tail]; exact hw_lo t ht
  have hew_hi : ∀ t ≥ 0, ew.tail t ≤ μw_hi.tail t := fun t ht => by
    rw [DiscMeas.empiricalSingle_tail]; exact hw_hi t ht
  have hewr_lo : ∀ t ≥ 0, μwr_lo.tail t ≤ ewr.tail t := fun t ht => by
    rw [DiscMeas.empiricalSingle_tail]; exact hwr_lo t ht
  have hewr_hi : ∀ t ≥ 0, ewr.tail t ≤ μwr_hi.tail t := fun t ht => by
    rw [DiscMeas.empiricalSingle_tail]; exact hwr_hi t ht
  constructor
  · calc
      ((μw_lo.productPushforward μwr_lo gLo hgLo_nn).integral fun p₁ =>
          (μw_lo.productPushforward μwr_lo gLo hgLo_nn).integral fun p₂ => psiNMinus n A p₁ p₂)
          = ∑ i : Fin μw_lo.M, ∑ j : Fin μwr_lo.M, μw_lo.wt i * μwr_lo.wt j *
              (∑ k : Fin μw_lo.M, ∑ l : Fin μwr_lo.M, μw_lo.wt k * μwr_lo.wt l *
                psiNMinus n A (gLo (μw_lo.pt i * μwr_lo.pt j)) (gLo (μw_lo.pt k * μwr_lo.pt l))) := by
            simp_rw [DiscMeas.productPushforward_integral]
      _ ≤ ∑ i : Fin μw_lo.M, ∑ j : Fin μwr_lo.M, μw_lo.wt i * μwr_lo.wt j *
              (∑ k : Fin μw_lo.M, ∑ l : Fin μwr_lo.M, μw_lo.wt k * μwr_lo.wt l *
                psiNMinus n A (μw_lo.pt i * μwr_lo.pt j) (μw_lo.pt k * μwr_lo.pt l)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left ?_ (mul_nonneg (μw_lo.wt_nonneg k) (μwr_lo.wt_nonneg l)))
                (mul_nonneg (μw_lo.wt_nonneg i) (μwr_lo.wt_nonneg j))
            have hij := mul_nonneg (μw_lo.pt_nonneg i) (μwr_lo.pt_nonneg j)
            have hkl := mul_nonneg (μw_lo.pt_nonneg k) (μwr_lo.pt_nonneg l)
            exact (psiNMinus_mono_left hA (hgLo_nn _ hij) (hgLo_le _ hij) (hgLo_nn _ hkl)).trans
              (psiNMinus_mono_right hA hij (hgLo_nn _ hkl) (hgLo_le _ hkl))
      _ = μw_lo.integral fun x => μw_lo.integral fun y =>
            μwr_lo.integral fun r1 => μwr_lo.integral fun r2 => psiNMinus n A (x * r2) (y * r1) :=
            four_fold_sum_reorder μw_lo μwr_lo (psiNMinus n A)
      _ ≤ ew.integral fun x => μw_lo.integral fun y =>
            μwr_lo.integral fun r1 => μwr_lo.integral fun r2 => psiNMinus n A (x * r2) (y * r1) := by
            refine discMeas_integral_le hew_lo
              (fun x _ => μw_lo.integral_nonneg fun y _ => μwr_lo.integral_nonneg fun r1 _ =>
                μwr_lo.integral_nonneg fun r2 _ => psiNMinus_nonneg n A _ _)
              (fun x x' hx hxx' => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                    (psiNMinus_mono_left hA (mul_nonneg hx (μwr_lo.pt_nonneg j))
                      (mul_le_mul_of_nonneg_right hxx' (μwr_lo.pt_nonneg j))
                      (mul_nonneg (μw_lo.pt_nonneg k) (μwr_lo.pt_nonneg l)))
                    (μwr_lo.wt_nonneg j))
                  (μwr_lo.wt_nonneg l))
                (μw_lo.wt_nonneg k))
      _ ≤ ew.integral fun x => ew.integral fun y =>
            μwr_lo.integral fun r1 => μwr_lo.integral fun r2 => psiNMinus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ew.wt_nonneg i)
            refine discMeas_integral_le hew_lo
              (fun y _ => μwr_lo.integral_nonneg fun r1 _ =>
                μwr_lo.integral_nonneg fun r2 _ => psiNMinus_nonneg n A _ _)
              (fun y y' hy hyy' => Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                  (psiNMinus_mono_right hA (mul_nonneg (ew.pt_nonneg i) (μwr_lo.pt_nonneg j))
                    (mul_nonneg hy (μwr_lo.pt_nonneg l))
                    (mul_le_mul_of_nonneg_right hyy' (μwr_lo.pt_nonneg l)))
                  (μwr_lo.wt_nonneg j))
                (μwr_lo.wt_nonneg l))
      _ ≤ ew.integral fun x => ew.integral fun y =>
            ewr.integral fun r1 => μwr_lo.integral fun r2 => psiNMinus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ew.wt_nonneg k)) (ew.wt_nonneg i)
            refine discMeas_integral_le hewr_lo
              (fun r1 _ => μwr_lo.integral_nonneg fun r2 _ => psiNMinus_nonneg n A _ _)
              (fun r1 r1' hr1 hr1' => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (psiNMinus_mono_right hA (mul_nonneg (ew.pt_nonneg i) (μwr_lo.pt_nonneg j))
                  (mul_nonneg (ew.pt_nonneg k) hr1)
                  (mul_le_mul_of_nonneg_left hr1' (ew.pt_nonneg k)))
                (μwr_lo.wt_nonneg j))
      _ ≤ ew.integral fun x => ew.integral fun y =>
            ewr.integral fun r1 => ewr.integral fun r2 => psiNMinus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ewr.wt_nonneg l))
                (ew.wt_nonneg k)) (ew.wt_nonneg i)
            refine discMeas_integral_le hewr_lo
              (fun r2 _ => psiNMinus_nonneg n A _ _)
              (fun r2 r2' hr2 hr2' => psiNMinus_mono_left hA
                (mul_nonneg (ew.pt_nonneg i) hr2)
                (mul_le_mul_of_nonneg_left hr2' (ew.pt_nonneg i))
                (mul_nonneg (ew.pt_nonneg k) (ewr.pt_nonneg l)))
      _ ≤ probCyclic n w wr f A := hlo_emp
  · calc
      probCyclic n w wr f A
          ≤ ew.integral fun x => ew.integral fun y =>
              ewr.integral fun r1 => ewr.integral fun r2 => psiNPlus n A (x * r2) (y * r1) := hhi_emp
      _ ≤ μw_hi.integral fun x => ew.integral fun y =>
            ewr.integral fun r1 => ewr.integral fun r2 => psiNPlus n A (x * r2) (y * r1) := by
            refine discMeas_integral_le hew_hi
              (fun x _ => ew.integral_nonneg fun y _ => ewr.integral_nonneg fun r1 _ =>
                ewr.integral_nonneg fun r2 _ => psiNPlus_nonneg n A _ _)
              (fun x x' hx hxx' => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                    (psiNPlus_mono_left (mul_nonneg hx (ewr.pt_nonneg j))
                      (mul_le_mul_of_nonneg_right hxx' (ewr.pt_nonneg j))
                      (mul_nonneg (ew.pt_nonneg k) (ewr.pt_nonneg l)))
                    (ewr.wt_nonneg j))
                  (ewr.wt_nonneg l))
                (ew.wt_nonneg k))
      _ ≤ μw_hi.integral fun x => μw_hi.integral fun y =>
            ewr.integral fun r1 => ewr.integral fun r2 => psiNPlus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (μw_hi.wt_nonneg i)
            refine discMeas_integral_le hew_hi
              (fun y _ => ewr.integral_nonneg fun r1 _ =>
                ewr.integral_nonneg fun r2 _ => psiNPlus_nonneg n A _ _)
              (fun y y' hy hyy' => Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                  (psiNPlus_mono_right (mul_nonneg (μw_hi.pt_nonneg i) (ewr.pt_nonneg j))
                    (mul_nonneg hy (ewr.pt_nonneg l))
                    (mul_le_mul_of_nonneg_right hyy' (ewr.pt_nonneg l)))
                  (ewr.wt_nonneg j))
                (ewr.wt_nonneg l))
      _ ≤ μw_hi.integral fun x => μw_hi.integral fun y =>
            μwr_hi.integral fun r1 => ewr.integral fun r2 => psiNPlus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (μw_hi.wt_nonneg k)) (μw_hi.wt_nonneg i)
            refine discMeas_integral_le hewr_hi
              (fun r1 _ => ewr.integral_nonneg fun r2 _ => psiNPlus_nonneg n A _ _)
              (fun r1 r1' hr1 hr1' => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (psiNPlus_mono_right (mul_nonneg (μw_hi.pt_nonneg i) (ewr.pt_nonneg j))
                  (mul_nonneg (μw_hi.pt_nonneg k) hr1)
                  (mul_le_mul_of_nonneg_left hr1' (μw_hi.pt_nonneg k)))
                (ewr.wt_nonneg j))
      _ ≤ μw_hi.integral fun x => μw_hi.integral fun y =>
            μwr_hi.integral fun r1 => μwr_hi.integral fun r2 => psiNPlus n A (x * r2) (y * r1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (μwr_hi.wt_nonneg l))
                (μw_hi.wt_nonneg k)) (μw_hi.wt_nonneg i)
            refine discMeas_integral_le hewr_hi
              (fun r2 _ => psiNPlus_nonneg n A _ _)
              (fun r2 r2' hr2 hr2' => psiNPlus_mono_left
                (mul_nonneg (μw_hi.pt_nonneg i) hr2)
                (mul_le_mul_of_nonneg_left hr2' (μw_hi.pt_nonneg i))
                (mul_nonneg (μw_hi.pt_nonneg k) (μwr_hi.pt_nonneg l)))
      _ = ∑ i : Fin μw_hi.M, ∑ j : Fin μwr_hi.M, μw_hi.wt i * μwr_hi.wt j *
            (∑ k : Fin μw_hi.M, ∑ l : Fin μwr_hi.M, μw_hi.wt k * μwr_hi.wt l *
              psiNPlus n A (μw_hi.pt i * μwr_hi.pt j) (μw_hi.pt k * μwr_hi.pt l)) :=
            (four_fold_sum_reorder μw_hi μwr_hi (psiNPlus n A)).symm
      _ ≤ ((μw_hi.productPushforward μwr_hi gHi hgHi_nn).integral fun p₁ =>
            (μw_hi.productPushforward μwr_hi gHi hgHi_nn).integral fun p₂ => psiNPlus n A p₁ p₂) := by
            simp_rw [DiscMeas.productPushforward_integral]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left ?_ (mul_nonneg (μw_hi.wt_nonneg k) (μwr_hi.wt_nonneg l)))
                (mul_nonneg (μw_hi.wt_nonneg i) (μwr_hi.wt_nonneg j))
            have hij := mul_nonneg (μw_hi.pt_nonneg i) (μwr_hi.pt_nonneg j)
            have hkl := mul_nonneg (μw_hi.pt_nonneg k) (μwr_hi.pt_nonneg l)
            exact (psiNPlus_mono_left hij (hgHi_ge _ hij) hkl).trans
              (psiNPlus_mono_right (hgHi_nn _ hij) hkl (hgHi_ge _ hkl))

/-- **Proposition 7 (Uniform `Δ_P` corollary, `eq:cyclic-two-sided`)**. -/
theorem cyclic_measure_domination {n w wr : ℕ} [Fact (Nat.Prime n)]
    {f : ZMod n} (hf : f ≠ 0) {A ΔP : ℝ} (hA : 0 < A) (hΔ : 0 < ΔP)
    {μw_lo μw_hi μwr_lo μwr_hi : DiscMeas}
    (hw_lo : ∀ t ≥ 0, μw_lo.tail t ≤ probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖))
    (hw_hi : ∀ t ≥ 0, probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖) ≤ μw_hi.tail t)
    (hwr_lo : ∀ t ≥ 0, μwr_lo.tail t ≤ probSingle n wr (fun S => t ≤ ‖fourierCoeff n f S‖))
    (hwr_hi : ∀ t ≥ 0, probSingle n wr (fun S => t ≤ ‖fourierCoeff n f S‖) ≤ μwr_hi.tail t) :
    let gLo := fun x : ℝ => ΔP * (⌊x / ΔP⌋ : ℝ)
    let gHi := fun x : ℝ => ΔP * (⌈x / ΔP⌉ : ℝ)
    have hgLo_nn : ∀ x ≥ 0, 0 ≤ gLo x := fun x hx =>
      mul_nonneg hΔ.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hx hΔ.le))
    have hgHi_nn : ∀ x ≥ 0, 0 ≤ gHi x := fun x hx =>
      mul_nonneg hΔ.le (le_trans (div_nonneg hx hΔ.le) (Int.le_ceil _))
    let νLo := μw_lo.productPushforward μwr_lo gLo hgLo_nn
    let νHi := μw_hi.productPushforward μwr_hi gHi hgHi_nn
    (νLo.integral fun p₁ => νLo.integral fun p₂ => psiNMinus n A p₁ p₂) ≤ probCyclic n w wr f A ∧
    probCyclic n w wr f A ≤ (νHi.integral fun p₁ => νHi.integral fun p₂ => psiNPlus n A p₁ p₂) := by
  exact cyclic_measure_domination_general hf hA hw_lo hw_hi hwr_lo hwr_hi _ _ _
    (fun x _ => by have h := (le_div_iff₀ hΔ).mp (Int.floor_le (x / ΔP)); linarith) _
    (fun x _ => by have h := (div_le_iff₀ hΔ).mp (Int.le_ceil (x / ΔP)); linarith)

/-! ### Radial grid construction for `μ_w⁻` and `μ_w⁺` (Section B.3) -/

/-- Lower-bound discrete measure `μ_w⁻` placing mass `mLo k` at `r k`. -/
def radialGridMeasLo (M : ℕ) (r mLo : Fin (M + 1) → ℝ)
    (hr_nn : ∀ k, 0 ≤ r k) (hm_nn : ∀ k, 0 ≤ mLo k) : DiscMeas where
  M := M + 1
  pt := r
  wt := mLo
  pt_nonneg := hr_nn
  wt_nonneg := hm_nn

/-- Upper-bound discrete measure `μ_w⁺` placing mass `mHi k` at `r (k+1)` (and `mHi M` at `w`). -/
def radialGridMeasHi (M : ℕ) (w : ℕ) (r mHi : Fin (M + 1) → ℝ)
    (hr_nn : ∀ k, 0 ≤ r k) (hm_nn : ∀ k, 0 ≤ mHi k) : DiscMeas where
  M := M + 1
  pt k := if hk : k.val < M then r ⟨k.val + 1, by omega⟩ else (w : ℝ)
  wt := mHi
  pt_nonneg k := by split_ifs; exact hr_nn _; exact Nat.cast_nonneg w
  wt_nonneg := hm_nn

/-- **Section B.3 Radial Grid Construction**: Telescoping verification that `radialGridMeasLo`
and `radialGridMeasHi` satisfy `eq:meas-dom` for all `t ≥ 0`. -/
theorem radial_grid_measures_dom {n w M : ℕ} [NeZero n] (f : ZMod n)
    (r FL FH mLo mHi : Fin (M + 1) → ℝ)
    (hr0 : r ⟨0, Nat.zero_lt_succ M⟩ = 0)
    (hr_mono : StrictMono r)
    (hFL_le : ∀ k, FL k ≤ probSingle n w (fun S => r k ≤ ‖fourierCoeff n f S‖))
    (hFH_ge : ∀ k, probSingle n w (fun S => r k ≤ ‖fourierCoeff n f S‖) ≤ FH k)
    (hmLo_nn : ∀ k, 0 ≤ mLo k)
    (hmLo_step : ∀ k : Fin M, mLo ⟨k.val, by omega⟩ ≤ FL ⟨k.val, by omega⟩ - FL ⟨k.val + 1, by omega⟩)
    (hmLo_last : mLo ⟨M, Nat.lt_succ_self M⟩ ≤ FL ⟨M, Nat.lt_succ_self M⟩)
    (hmHi_nn : ∀ k, 0 ≤ mHi k)
    (hmHi_step : ∀ k : Fin M, FH ⟨k.val, by omega⟩ - FH ⟨k.val + 1, by omega⟩ ≤ mHi ⟨k.val, by omega⟩)
    (hmHi_last : FH ⟨M, Nat.lt_succ_self M⟩ ≤ mHi ⟨M, Nat.lt_succ_self M⟩) :
    have hr_nn : ∀ k, 0 ≤ r k := fun k => hr0 ▸ hr_mono.monotone (Nat.zero_le k.val)
    (∀ t ≥ 0, (radialGridMeasLo M r mLo hr_nn hmLo_nn).tail t ≤
      probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖)) ∧
    (∀ t ≥ 0, probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖) ≤
      (radialGridMeasHi M w r mHi hr_nn hmHi_nn).tail t) := by
  have hr_nn : ∀ k, 0 ≤ r k := fun k => hr0 ▸ hr_mono.monotone (Nat.zero_le k.val)
  have htele_lo : ∀ j : Fin (M + 1),
      (∑ k : Fin (M + 1), if j.val ≤ k.val then mLo k else 0) ≤ FL j := by
    intro j
    have haux : ∀ d : ℕ, ∀ (hd : d ≤ M),
        (∑ k : Fin (M + 1), if M - d ≤ k.val then mLo k else 0) ≤ FL ⟨M - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have honly : ∀ k : Fin (M + 1), (if M - 0 ≤ k.val then mLo k else 0) =
            (if k = ⟨M, Nat.lt_succ_self M⟩ then mLo ⟨M, Nat.lt_succ_self M⟩ else 0) := by
          intro k
          by_cases hk : k = ⟨M, Nat.lt_succ_self M⟩
          · subst hk; simp
          · have hklt : k.val < M := by
              have h1 := k.isLt
              have h2 : k.val ≠ M := fun h => hk (Fin.ext h)
              omega
            simp [hk, not_le.mpr hklt]
        simp_rw [honly]
        rw [Finset.sum_ite_eq']
        simpa using hmLo_last
      | succ d ih =>
        intro hd
        have hd' : d ≤ M := by omega
        have hsplit : ∀ k : Fin (M + 1),
            (if M - (d + 1) ≤ k.val then mLo k else 0) =
            (if M - d ≤ k.val then mLo k else 0) +
            (if k = ⟨M - (d + 1), by omega⟩ then mLo ⟨M - (d + 1), by omega⟩ else 0) := by
          intro k
          by_cases hk : k = ⟨M - (d + 1), by omega⟩
          · subst hk; simp [show ¬ M - d ≤ M - (d + 1) by omega]
          · simp only [hk, ↓reduceIte, add_zero]
            have hne : k.val ≠ M - (d + 1) := fun h => hk (Fin.ext h)
            have hiff : M - (d + 1) ≤ k.val ↔ M - d ≤ k.val := by omega
            simp [hiff]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hstep := hmLo_step ⟨M - (d + 1), by omega⟩
        have heq : M - (d + 1) + 1 = M - d := by omega
        have h1 := ih hd'
        have hstep' : mLo ⟨M - (d + 1), by omega⟩ ≤ FL ⟨M - (d + 1), by omega⟩ - FL ⟨M - d, by omega⟩ := by
          simpa [heq] using hstep
        linarith
    have := haux (M - j.val) (Nat.sub_le M j.val)
    have heq : M - (M - j.val) = j.val := Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)
    simpa [heq] using this
  have htele_hi : ∀ j : Fin (M + 1),
      FH j ≤ ∑ k : Fin (M + 1), if j.val ≤ k.val then mHi k else 0 := by
    intro j
    have haux : ∀ d : ℕ, ∀ (hd : d ≤ M),
        FH ⟨M - d, by omega⟩ ≤ ∑ k : Fin (M + 1), if M - d ≤ k.val then mHi k else 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        have honly : ∀ k : Fin (M + 1), (if M - 0 ≤ k.val then mHi k else 0) =
            (if k = ⟨M, Nat.lt_succ_self M⟩ then mHi ⟨M, Nat.lt_succ_self M⟩ else 0) := by
          intro k
          by_cases hk : k = ⟨M, Nat.lt_succ_self M⟩
          · subst hk; simp
          · have hklt : k.val < M := by
              have h1 := k.isLt
              have h2 : k.val ≠ M := fun h => hk (Fin.ext h)
              omega
            simp [hk, not_le.mpr hklt]
        simp_rw [honly]
        rw [Finset.sum_ite_eq']
        simpa using hmHi_last
      | succ d ih =>
        intro hd
        have hd' : d ≤ M := by omega
        have hsplit : ∀ k : Fin (M + 1),
            (if M - (d + 1) ≤ k.val then mHi k else 0) =
            (if M - d ≤ k.val then mHi k else 0) +
            (if k = ⟨M - (d + 1), by omega⟩ then mHi ⟨M - (d + 1), by omega⟩ else 0) := by
          intro k
          by_cases hk : k = ⟨M - (d + 1), by omega⟩
          · subst hk; simp [show ¬ M - d ≤ M - (d + 1) by omega]
          · simp only [hk, ↓reduceIte, add_zero]
            have hne : k.val ≠ M - (d + 1) := fun h => hk (Fin.ext h)
            have hiff : M - (d + 1) ≤ k.val ↔ M - d ≤ k.val := by omega
            simp [hiff]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hstep := hmHi_step ⟨M - (d + 1), by omega⟩
        have heq : M - (d + 1) + 1 = M - d := by omega
        have h1 := ih hd'
        have hstep' : FH ⟨M - (d + 1), by omega⟩ - FH ⟨M - d, by omega⟩ ≤ mHi ⟨M - (d + 1), by omega⟩ := by
          simpa [heq] using hstep
        linarith
    have := haux (M - j.val) (Nat.sub_le M j.val)
    have heq : M - (M - j.val) = j.val := Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt)
    simpa [heq] using this
  have hprob_anti : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      probSingle n w (fun S => t₂ ≤ ‖fourierCoeff n f S‖) ≤
      probSingle n w (fun S => t₁ ≤ ‖fourierCoeff n f S‖) := by
    intro t₁ t₂ h12
    unfold probSingle
    refine expectSingle_mono fun S _ => ?_
    split_ifs with h2 h1
    · exact le_rfl
    · exfalso; exact h1 (h12.trans h2)
    · norm_num
    · exact le_rfl
  constructor
  · intro t _
    by_cases hgt : r ⟨M, Nat.lt_succ_self M⟩ < t
    · have hzero : (radialGridMeasLo M r mLo hr_nn hmLo_nn).tail t = 0 := by
        unfold DiscMeas.tail radialGridMeasLo
        apply Finset.sum_eq_zero
        intro k _
        have hle : r k ≤ r ⟨M, Nat.lt_succ_self M⟩ := hr_mono.monotone (Nat.le_of_lt_succ k.isLt)
        simp [not_le.mpr (lt_of_le_of_lt hle hgt)]
      rw [hzero]
      exact expectSingle_nonneg fun S _ => by split_ifs <;> norm_num
    · push Not at hgt
      let S_ge : Finset (Fin (M + 1)) := Finset.univ.filter (fun k => t ≤ r k)
      have hSne : S_ge.Nonempty := ⟨⟨M, Nat.lt_succ_self M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
      let j := S_ge.min' hSne
      have hj_ge : t ≤ r j := (Finset.mem_filter.mp (Finset.min'_mem S_ge hSne)).2
      have hiff : ∀ k : Fin (M + 1), t ≤ r k ↔ j.val ≤ k.val := by
        intro k
        constructor
        · intro hk
          exact Finset.min'_le S_ge k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        · intro hjk
          exact hj_ge.trans (hr_mono.monotone hjk)
      have htail_eq : (radialGridMeasLo M r mLo hr_nn hmLo_nn).tail t =
          ∑ k : Fin (M + 1), if j.val ≤ k.val then mLo k else 0 := by
        unfold DiscMeas.tail radialGridMeasLo
        refine Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      rw [htail_eq]
      exact (htele_lo j).trans ((hFL_le j).trans (hprob_anti hj_ge))
  · intro t ht
    by_cases hgtw : (w : ℝ) < t
    · have hzero : probSingle n w (fun S => t ≤ ‖fourierCoeff n f S‖) = 0 := by
        unfold probSingle expectSingle
        rw [Finset.sum_eq_zero, zero_div]
        intro S hS
        simp only [R_w, Finset.mem_powersetCard] at hS
        have hle : ‖fourierCoeff n f S‖ ≤ (w : ℝ) := by
          have := norm_fourierCoeff_le n f S
          rwa [hS.2] at this
        simp [not_le.mpr (lt_of_le_of_lt hle hgtw)]
      rw [hzero]
      exact DiscMeas.tail_nonneg _ t
    · push Not at hgtw
      let S_le : Finset (Fin (M + 1)) := Finset.univ.filter (fun k => r k ≤ t)
      have hSne : S_le.Nonempty := ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0 ▸ ht⟩⟩
      let j := S_le.max' hSne
      have hj_le : r j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S_le hSne)).2
      have hge : ∀ k : Fin (M + 1), j.val ≤ k.val →
          t ≤ (radialGridMeasHi M w r mHi hr_nn hmHi_nn).pt k := by
        intro k hjk
        dsimp only [radialGridMeasHi]
        split_ifs with hk
        · by_contra hlt
          push Not at hlt
          have hmem : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) ∈ S_le :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
          have hle_j : k.val + 1 ≤ j.val := Finset.le_max' S_le ⟨k.val + 1, by omega⟩ hmem
          omega
        · exact hgtw
      have htail_ge : (∑ k : Fin (M + 1), if j.val ≤ k.val then mHi k else 0) ≤
          (radialGridMeasHi M w r mHi hr_nn hmHi_nn).tail t := by
        unfold DiscMeas.tail
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (hge k h1)
        · exact hmHi_nn k
        · exact le_rfl
      exact ((hprob_anti hj_le).trans (hFH_ge j)).trans ((htele_hi j).trans htail_ge)

end FourierBounds
