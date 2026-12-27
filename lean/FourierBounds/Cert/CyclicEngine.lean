module

public import FourierBounds.AbelInversion
public import FourierBounds.MeasureDom
public import FourierBounds.Cert.Model2Engine

/-!
# Certified Cyclic Two-Sided Bound & Gaussian Lower-Bound Engine

Implements:
1. `BinTree α`: `O(log N)` functional lookup/update binary tree for `decide +kernel`.
2. `CosBinCert` / `verifyCosineBins`: `O(L)` frequency-independent cosine quantization verifier
   certifying `CosQuant n f L m δc` and exact `binCount n m v` for all `f : ZMod n, f ≠ 0`.
3. `TiltLoCert` / `TiltHiCert` / `verifyTiltLo` / `verifyTiltHi`: per-tilt 2D Kronecker DP
   verifiers running each `MergePlan` once, extracting row `w`, and certifying all Abel
   survival lower/upper queries assigned to that tilt via `sliceSum86`.
4. `AcosTableCert` & `Cyclic2DCert` / `verifyCyclic2D`: 2D product-grid verifier connecting
   `radial_grid_measures_dom` and `cyclic_measure_domination_general` to certify
   `lCycLo ≤ probCyclic n w wr f (threshA n w wr η) ≤ uCycHi`.
5. `GaussLowerCert` / `verifyGaussLower`: certified lower Riemann sum for `gaussTailPG η`.
-/

@[expose] public section

namespace FourierBounds.Cert

open Finset

/-! ### Section 0: `BinTree` (`O(log N)` kernel-friendly table) & `Dyad.subHi` -/

/-- Complete binary tree for `O(log N)` functional lookup and update in `decide +kernel`. -/
inductive BinTree (α : Type) where
  | leaf (v : α)
  | node (l r : BinTree α)
  deriving Repr

namespace BinTree

/-- Depth-indexed uniformity predicate for `BinTree`. -/
def Full {α : Type} : ℕ → BinTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Full d l ∧ Full d r
  | _, _ => False

/-- LSB-indexed lookup (`O(depth)` in kernel). -/
def get {α : Type} : BinTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

/-- LSB-indexed point update (`O(depth)` allocations in kernel). -/
def update {α : Type} (f : α → α) : BinTree α → ℕ → BinTree α
  | .leaf v, _ => .leaf (f v)
  | .node l r, i =>
    if i % 2 == 0 then .node (l.update f (i / 2)) r
    else .node l (r.update f (i / 2))

/-- Build a full tree of depth `d` with `get (ofFn f d base step) i = f (base + (i % 2^d) * step)`. -/
def ofFn {α : Type} (f : ℕ → α) : ℕ → ℕ → ℕ → BinTree α
  | 0, base, _ => .leaf (f base)
  | d + 1, base, step => .node (ofFn f d base (2 * step)) (ofFn f d (base + step) (2 * step))

lemma full_ofFn {α : Type} (f : ℕ → α) : ∀ (d base step : ℕ), Full d (ofFn f d base step)
  | 0, _, _ => trivial
  | d + 1, base, step => ⟨full_ofFn f d base (2 * step), full_ofFn f d (base + step) (2 * step)⟩

lemma full_update {α : Type} (f : α → α) : ∀ {d : ℕ} {t : BinTree α} (i : ℕ),
    Full d t → Full d (t.update f i)
  | 0, .leaf _, _, _ => trivial
  | d + 1, .node l r, i, ⟨hl, hr⟩ => by
    unfold update
    split_ifs
    · exact ⟨full_update f (i / 2) hl, hr⟩
    · exact ⟨hl, full_update f (i / 2) hr⟩

lemma get_ofFn {α : Type} (f : ℕ → α) :
    ∀ (d base step i : ℕ), (ofFn f d base step).get i = f (base + (i % 2 ^ d) * step)
  | 0, base, _, i => by simp [ofFn, get, Nat.mod_one]
  | d + 1, base, step, i => by
    unfold ofFn get
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hmod : i % (2 * 2 ^ d) = 2 * ((i / 2) % 2 ^ d) + i % 2 := by
      have h1 := Nat.div_add_mod i 2
      have h2 := Nat.div_add_mod (i / 2) (2 ^ d)
      have h3 := Nat.div_add_mod i (2 * 2 ^ d)
      have h4 : i / (2 * 2 ^ d) = (i / 2) / 2 ^ d := (Nat.div_div_eq_div_mul i 2 (2 ^ d)).symm
      rw [h4] at h3
      have hlt : 2 * ((i / 2) % 2 ^ d) + i % 2 < 2 * 2 ^ d := by
        have := Nat.mod_lt (i / 2) (Nat.two_pow_pos d)
        have := Nat.mod_lt i (by decide : 0 < 2)
        omega
      have heq : 2 * 2 ^ d * (i / 2 / 2 ^ d) + (2 * ((i / 2) % 2 ^ d) + i % 2) = i := by linarith
      omega
    by_cases hev : i % 2 = 0
    · simp only [beq_iff_eq, hev, ↓reduceIte]
      rw [get_ofFn f d base (2 * step) (i / 2), hpow, hmod, hev, add_zero]
      congr 1; ring
    · have hodd : i % 2 = 1 := by omega
      simp only [beq_iff_eq, hev, ↓reduceIte]
      rw [get_ofFn f d (base + step) (2 * step) (i / 2), hpow, hmod, hodd]
      congr 1; ring

lemma get_update {α : Type} (f : α → α) :
    ∀ {d : ℕ} {t : BinTree α} (_ht : Full d t) {i j : ℕ} (_hi : i < 2 ^ d) (_hj : j < 2 ^ d),
      (t.update f i).get j = if j = i then f (t.get i) else t.get j
  | 0, .leaf v, _, i, j, hi, hj => by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [update, get]
  | d + 1, .node l r, ⟨hl, hr⟩, i, j, hi, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hi2 : i / 2 < 2 ^ d := by omega
    have hj2 : j / 2 < 2 ^ d := by omega
    unfold update
    by_cases hi_ev : i % 2 = 0 <;> by_cases hj_ev : j % 2 = 0
    · simp only [beq_iff_eq, hi_ev, ↓reduceIte, get, hj_ev]
      rw [get_update f hl hi2 hj2]
      have hiff : j / 2 = i / 2 ↔ j = i := by omega
      simp only [hiff]
    · simp only [beq_iff_eq, hi_ev, ↓reduceIte, get, hj_ev]
      have hne : j ≠ i := by omega
      simp [hne]
    · simp only [beq_iff_eq, hi_ev, ↓reduceIte, get, hj_ev]
      have hne : j ≠ i := by omega
      simp [hne]
    · simp only [beq_iff_eq, hi_ev, ↓reduceIte, get, hj_ev]
      rw [get_update f hr hi2 hj2]
      have hiff : j / 2 = i / 2 ↔ j = i := by omega
      simp only [hiff]

/-- Populate a `BinTree` from a `List` in one `O(N log N)` pass (zero `Array.getD` calls). -/
def ofListGo {α : Type} : List α → ℕ → BinTree α → BinTree α
  | [], _, t => t
  | x :: rest, i, t => ofListGo rest (i + 1) (t.update (fun _ => x) i)

def ofList {α : Type} (defVal : α) (d : ℕ) (xs : List α) : BinTree α :=
  ofListGo xs 0 (ofFn (fun _ => defVal) d 0 1)

lemma ofListGo_spec {α : Type} {d : ℕ} :
    ∀ (xs : List α) (i : ℕ) (t : BinTree α),
      Full d t → i + xs.length ≤ 2 ^ d →
      Full d (ofListGo xs i t) ∧
      ∀ j < 2 ^ d, (ofListGo xs i t).get j =
        if i ≤ j ∧ j < i + xs.length then xs.getD (j - i) (t.get j) else t.get j
  | [], i, t, hfull, _ => ⟨hfull, fun j _ => by simp [ofListGo]⟩
  | x :: rest, i, t, hfull, hlen => by
    unfold ofListGo
    have hi_lt : i < 2 ^ d := by simp only [List.length_cons] at hlen; omega
    have hfull' : Full d (t.update (fun _ => x) i) := full_update _ i hfull
    obtain ⟨hf, hg⟩ := ofListGo_spec rest (i + 1) (t.update (fun _ => x) i) hfull'
      (by simp only [List.length_cons] at hlen; omega)
    refine ⟨hf, fun j hj => ?_⟩
    rw [hg j hj, get_update _ hfull hi_lt hj]
    by_cases hji : j = i
    · subst hji
      have hcond1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + rest.length) := by omega
      have hcond2 : j ≤ j ∧ j < j + (x :: rest).length := by simp
      rw [ite_eq_right hcond1, ite_eq_left hcond2, ite_eq_left rfl]
      simp [List.getD]
    · by_cases hrange : i + 1 ≤ j ∧ j < i + 1 + rest.length
      · have hrange2 : i ≤ j ∧ j < i + (x :: rest).length := by simp only [List.length_cons]; omega
        have hsub : j - i = (j - (i + 1)) + 1 := by omega
        simp only [hrange, hrange2, hji, ↓reduceIte, hsub, List.getD_cons_succ]
      · have hrange2 : ¬ (i ≤ j ∧ j < i + (x :: rest).length) := by simp only [List.length_cons]; omega
        rw [ite_eq_right hrange, ite_eq_right hrange2, ite_eq_right hji]

lemma ofList_full {α : Type} (defVal : α) (d : ℕ) (xs : List α) (hlen : xs.length ≤ 2 ^ d) :
    Full d (ofList defVal d xs) :=
  (ofListGo_spec xs 0 (ofFn (fun _ => defVal) d 0 1) (full_ofFn _ d 0 1) (by omega)).1

lemma ofList_get {α : Type} (defVal : α) (d : ℕ) (xs : List α) (hlen : xs.length ≤ 2 ^ d)
    {j : ℕ} (hj : j < 2 ^ d) :
    (ofList defVal d xs).get j = xs.getD j defVal := by
  have h := (ofListGo_spec xs 0 (ofFn (fun _ => defVal) d 0 1) (full_ofFn _ d 0 1) (by omega)).2 j hj
  have hdef : (ofFn (fun _ => defVal) d 0 1).get j = defVal := by rw [get_ofFn]
  rw [hdef] at h
  unfold ofList; rw [h]
  by_cases hlt : j < xs.length
  · simp [hlt]
  · simp only [Nat.zero_le, Nat.zero_add, hlt, and_false, ↓reduceIte]
    have hnone : xs[j]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD, hnone]

end BinTree

/-- Nonnegative saturating dyadic subtraction rounded UP to `p` bits (`max 0 (a - b) ≤ subHi p a b`). -/
def Dyad.subHi (p : ℕ) (a b : Dyad) : Dyad :=
  let eMin := min a.e b.e
  let am := a.m <<< (a.e - eMin).toNat
  let bm := b.m <<< (b.e - eMin).toNat
  if am ≤ bm then Dyad.zero else Dyad.roundUp p ⟨am - bm, eMin⟩

lemma Dyad.val_sub_le_subHi (p : ℕ) (a b : Dyad) : a.val - b.val ≤ (a.subHi p b).val := by
  unfold Dyad.subHi
  dsimp only
  set eMin := min a.e b.e
  set am := a.m <<< (a.e - eMin).toNat
  set bm := b.m <<< (b.e - eMin).toNat
  have ha_eq : a.val = (am : ℝ) * (2 : ℝ) ^ eMin := by
    unfold Dyad.val; dsimp only [am]
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast (2 : ℝ) (a.e - eMin).toNat,
      Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left a.e b.e)),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  have hb_eq : b.val = (bm : ℝ) * (2 : ℝ) ^ eMin := by
    unfold Dyad.val; dsimp only [bm]
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
      ← zpow_natCast (2 : ℝ) (b.e - eMin).toNat,
      Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right a.e b.e)),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
  rw [ha_eq, hb_eq, ← sub_mul]
  split_ifs with hle
  · simp only [Dyad.zero, Dyad.val, Nat.cast_zero, zero_mul]
    have hsub : (am : ℝ) - (bm : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hle)
    exact mul_nonpos_of_nonpos_of_nonneg hsub (by positivity)
  · push Not at hle
    have hcast : ((am : ℝ) - (bm : ℝ)) * (2 : ℝ) ^ eMin = (⟨am - bm, eMin⟩ : Dyad).val := by
      unfold Dyad.val; rw [Nat.cast_sub hle.le]
    rw [hcast]
    exact Dyad.val_le_roundUp p ⟨am - bm, eMin⟩

/-! ### Section 1: Frequency-Independent `O(L)` Cosine Binning Verifier -/

/-- Exact rational versions of `piLo` and `piHi` from `ElemBounds.lean`. -/
def piLoQ : ℚ := (piLo.m : ℚ) * (2 : ℚ) ^ piLo.e
def piHiQ : ℚ := (piHi.m : ℚ) * (2 : ℚ) ^ piHi.e

lemma piLoQ_le_pi : (piLoQ : ℝ) ≤ Real.pi := by
  have h : (piLoQ : ℝ) = piLo.val := by unfold piLoQ Dyad.val; push_cast; rfl
  rw [h]; exact piLo_le_pi

lemma pi_le_piHiQ : Real.pi ≤ (piHiQ : ℝ) := by
  have h : (piHiQ : ℝ) = piHi.val := by unfold piHiQ Dyad.val; push_cast; rfl
  rw [h]; exact pi_le_piHi

lemma piLoQ_pos : (0 : ℚ) < piLoQ := by norm_num [piLoQ, piLo]
lemma piHiQ_pos : (0 : ℚ) < piHiQ := by norm_num [piHiQ, piHi]
lemma piHiQ_lt_four : piHiQ < 4 := by norm_num [piHiQ, piHi]
lemma piHiQ_div2_lt_pi : (piHiQ : ℝ) / 2 ≤ Real.pi := by
  have h1 : piHiQ / 2 ≤ piLoQ := by norm_num [piLoQ, piHiQ, piLo, piHi]
  have h2 : ((piHiQ / 2 : ℚ) : ℝ) ≤ (piLoQ : ℝ) := by exact_mod_cast h1
  push_cast at h2; exact h2.trans piLoQ_le_pi

/-- Certified rational lower bound on `cos(2π k / n)` for `0 ≤ 2k < n`. -/
def cosAngleLoQ (n k : ℕ) : ℚ :=
  if 4 * k ≤ n then
    cosTaylorLoQ (2 * piHiQ * (k : ℚ) / (n : ℚ))
  else
    -cosTaylorHiQ (piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ))

/-- Certified rational upper bound on `cos(2π k / n)` for `0 ≤ 2k < n`. -/
def cosAngleHiQ (n k : ℕ) : ℚ :=
  if 4 * k ≤ n then
    cosTaylorHiQ (2 * piLoQ * (k : ℚ) / (n : ℚ))
  else
    -cosTaylorLoQ (piHiQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ))

lemma cosAngleLoQ_le {n k : ℕ} (hn : 3 ≤ n) (hk : 2 * k < n) :
    (cosAngleLoQ n k : ℝ) ≤ Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold cosAngleLoQ
  split_ifs with h4
  · set xHi : ℚ := 2 * piHiQ * (k : ℚ) / (n : ℚ)
    have hxHi_nn : 0 ≤ xHi := by dsimp [xHi]; have := piHiQ_pos; positivity
    have h1 := cosTaylorLoQ_le hxHi_nn
    have hle : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ (xHi : ℝ) := by
      dsimp only [xHi]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_le_piHiQ (by norm_num)) (Nat.cast_nonneg k)) hnR.le
    have hxHi_pi : (xHi : ℝ) ≤ Real.pi := by
      dsimp only [xHi]; push_cast
      have h4R : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      have h2 : 2 * (piHiQ : ℝ) * (k : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
        rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
        have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
        nlinarith
      exact h2.trans piHiQ_div2_lt_pi
    exact h1.trans (Real.strictAntiOn_cos.antitoneOn ⟨by positivity, (hle.trans hxHi_pi)⟩ ⟨by exact_mod_cast hxHi_nn, hxHi_pi⟩ hle)
  · push Not at h4
    set yLo : ℚ := piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ)
    have hyLo_nn : 0 ≤ yLo := by dsimp [yLo]; have := piLoQ_pos; positivity
    have h1 := le_cosTaylorHiQ hyLo_nn
    have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub, Rat.cast_neg]
    have hle : (yLo : ℝ) ≤ Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [yLo]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piLoQ_le_pi (Nat.cast_nonneg _)) hnR.le
    have hy_pi : Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : ((n - 2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨by exact_mod_cast hyLo_nn, hle.trans hy_pi⟩ ⟨by positivity, hy_pi⟩ hle
    linarith

lemma le_cosAngleHiQ {n k : ℕ} (hn : 3 ≤ n) (hk : 2 * k < n) :
    Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) ≤ (cosAngleHiQ n k : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold cosAngleHiQ
  split_ifs with h4
  · set xLo : ℚ := 2 * piLoQ * (k : ℚ) / (n : ℚ)
    have hxLo_nn : 0 ≤ xLo := by dsimp [xLo]; have := piLoQ_pos; positivity
    have h1 := le_cosTaylorHiQ hxLo_nn
    have hle : (xLo : ℝ) ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
      dsimp only [xLo]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left piLoQ_le_pi (by norm_num)) (Nat.cast_nonneg k)) hnR.le
    have hx_pi : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
      nlinarith [Real.pi_pos]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨by exact_mod_cast hxLo_nn, hle.trans hx_pi⟩ ⟨by positivity, hx_pi⟩ hle).trans h1
  · push Not at h4
    set yHi : ℚ := piHiQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ)
    have hyHi_nn : 0 ≤ yHi := by dsimp [yHi]; have := piHiQ_pos; positivity
    have h1 := cosTaylorLoQ_le hyHi_nn
    have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub, Rat.cast_neg]
    have hle : Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) ≤ (yHi : ℝ) := by
      dsimp only [yHi]; push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_le_piHiQ (Nat.cast_nonneg _)) hnR.le
    have hyHi_pi : (yHi : ℝ) ≤ Real.pi := by
      dsimp only [yHi]; push_cast
      have h2n : 2 * (n - 2 * k) ≤ n := by omega
      have h2nR : (2 : ℝ) * ((n - 2 * k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
      have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
      have h2 : (piHiQ : ℝ) * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
        rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]; nlinarith
      exact h2.trans piHiQ_div2_lt_pi
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hyHi_pi⟩ ⟨by exact_mod_cast hyHi_nn, hyHi_pi⟩ hle
    linarith

/-- Frequency-independent cosine binning certificate for prime odd `n`.
`bounds` has length `2 * L + 2` with `0 = bounds[0] ≤ ... ≤ bounds[2*L + 1] = (n - 1)/2 + 1`,
assigning `k ∈ [bounds[idx], bounds[idx + 1])` to bin `v = L - idx`. -/
structure CosBinCert where
  n : ℕ
  L : ℕ
  δc : ℚ
  bounds : Array ℕ
  deriving Repr

/-- Exact bin multiplicity `N_v` determined by `cert.bounds` (independent of `f ≠ 0`). -/
def CosBinCert.countOf (cert : CosBinCert) (v : ℤ) : ℕ :=
  if -(cert.L : ℤ) ≤ v ∧ v ≤ (cert.L : ℤ) then
    let idx := ((cert.L : ℤ) - v).toNat
    let a := cert.bounds.getD idx 0
    let b := cert.bounds.getD (idx + 1) 0
    if a == 0 && 0 < b then 2 * (b - a) - 1 else 2 * (b - a)
  else 0

/-- Single-pass `O(L)` conversion of `bounds.toList` into `[countOf (-L), ..., countOf L]`. -/
def boundsToCountsRev : List ℕ → List ℕ → List ℕ
  | a :: b :: rest, acc =>
    let c := if a == 0 && 0 < b then 2 * (b - a) - 1 else 2 * (b - a)
    boundsToCountsRev (b :: rest) (c :: acc)
  | _, acc => acc

lemma boundsToCountsRev_spec :
    ∀ (xs acc : List ℕ),
      (boundsToCountsRev xs acc).length = (xs.length - 1) + acc.length ∧
      ∀ i < (xs.length - 1) + acc.length,
        (boundsToCountsRev xs acc).getD i 0 =
          if i < xs.length - 1 then
            let j := xs.length - 2 - i
            let a := xs.getD j 0
            let b := xs.getD (j + 1) 0
            if a == 0 && 0 < b then 2 * (b - a) - 1 else 2 * (b - a)
          else acc.getD (i - (xs.length - 1)) 0
  | [], acc => ⟨by simp [boundsToCountsRev], fun i _ => by simp [boundsToCountsRev]⟩
  | [_], acc => ⟨by simp [boundsToCountsRev], fun i _ => by simp [boundsToCountsRev]⟩
  | a :: b :: rest, acc => by
    unfold boundsToCountsRev
    set c := if a == 0 && 0 < b then 2 * (b - a) - 1 else 2 * (b - a)
    obtain ⟨hlen, hget⟩ := boundsToCountsRev_spec (b :: rest) (c :: acc)
    have hlen' : (boundsToCountsRev (b :: rest) (c :: acc)).length = (a :: b :: rest).length - 1 + acc.length := by
      simp only [List.length_cons] at hlen ⊢; omega
    refine ⟨hlen', fun i hi => ?_⟩
    have hi' : i < (b :: rest).length - 1 + (c :: acc).length := by
      simp only [List.length_cons] at hi ⊢; omega
    rw [hget i hi']
    simp only [List.length_cons]
    by_cases h1 : i < rest.length
    · have hlt1 : i < rest.length + 1 - 1 := by omega
      have hlt2 : i < rest.length + 1 + 1 - 1 := by omega
      simp only [hlt1, hlt2, ↓reduceIte]
      have hj : rest.length + 1 + 1 - 2 - i = (rest.length + 1 - 2 - i) + 1 := by omega
      simp only [hj, List.getD_cons_succ]
    · by_cases h2 : i = rest.length
      · subst h2
        have hlt1 : ¬ (rest.length < rest.length + 1 - 1) := by omega
        have hlt2 : rest.length < rest.length + 1 + 1 - 1 := by omega
        simp only [hlt1, hlt2, ↓reduceIte, show rest.length - (rest.length + 1 - 1) = 0 by omega,
          show rest.length + 1 + 1 - 2 - rest.length = 0 by omega, List.getD_cons_zero]
        rfl
      · have hlt1 : ¬ (i < rest.length + 1 - 1) := by omega
        have hlt2 : ¬ (i < rest.length + 1 + 1 - 1) := by omega
        simp only [hlt1, hlt2, ↓reduceIte,
          show i - (rest.length + 1 - 1) = (i - (rest.length + 1 + 1 - 1)) + 1 by omega,
          List.getD_cons_succ]

/-- `O(L log L)` precomputed `BinTree` lookup for `cert.countOf` (eliminates `O(L^2)` `Array.getD`). -/
def CosBinCert.toCountTree (cert : CosBinCert) : BinTree ℕ :=
  BinTree.ofList 0 11 (boundsToCountsRev cert.bounds.toList [])

def CosBinCert.toCountFn (cert : CosBinCert) (cntTree : BinTree ℕ) (v : ℤ) : ℕ :=
  if -(cert.L : ℤ) ≤ v ∧ v ≤ (cert.L : ℤ) then
    cntTree.get (v + (cert.L : ℤ)).toNat
  else 0

lemma array_getD_eq_toList_getD {α : Type} (arr : Array α) (i : ℕ) (d : α) :
    arr.getD i d = arr.toList.getD i d := by
  simp only [Array.getD, List.getD, Array.getElem?_toList]
  by_cases h : i < arr.size
  · simp [h]
  · simp [h]

lemma CosBinCert.toCountFn_eq_countOf (cert : CosBinCert)
    (hsize : cert.bounds.size = 2 * cert.L + 2) (hL2048 : 2 * cert.L + 1 ≤ 2048) (v : ℤ) :
    cert.toCountFn cert.toCountTree v = cert.countOf v := by
  unfold CosBinCert.toCountFn CosBinCert.countOf CosBinCert.toCountTree
  split_ifs with hv
  · set i := (v + (cert.L : ℤ)).toNat
    have hi : i < 2 * cert.L + 1 := by omega
    obtain ⟨hlen, hget⟩ := boundsToCountsRev_spec cert.bounds.toList []
    have hblen : cert.bounds.toList.length = 2 * cert.L + 2 := by simpa [Array.length_toList] using hsize
    have hclen : (boundsToCountsRev cert.bounds.toList []).length ≤ 2 ^ 11 := by rw [hlen, hblen]; simp; omega
    rw [BinTree.ofList_get 0 11 _ hclen (by omega : i < 2 ^ 11),
      hget i (by rw [hblen]; simp; omega)]
    have hlt : i < cert.bounds.toList.length - 1 := by rw [hblen]; omega
    simp only [hlt, ↓reduceIte]
    have hj : cert.bounds.toList.length - 2 - i = ((cert.L : ℤ) - v).toNat := by rw [hblen]; omega
    rw [hj, array_getD_eq_toList_getD, array_getD_eq_toList_getD]
  · rfl

/-- Pure-`ℕ` check for `(v : ℝ) / (L : ℝ) ≤ cos(2π k / n)` using GMP-accelerated `cosTaylorLoNat`/`HiNat`. -/
def cosAngleLoIntGe (n L : ℕ) (v : ℤ) (k : ℕ) : Bool :=
  let q : ℕ := n * (1 <<< 64)
  if 4 * k ≤ n then
    let (pos, neg, den) := cosTaylorLoNat (2 * piHi.m * k) q
    if 0 ≤ v then
      decide (v.toNat * den + neg * L ≤ pos * L)
    else
      decide (neg * L ≤ pos * L + (-v).toNat * den)
  else
    let (pos, neg, den) := cosTaylorHiNat (piLo.m * (n - 2 * k)) q
    if 0 ≤ v then
      decide (v.toNat * den + pos * L ≤ neg * L)
    else
      decide (pos * L ≤ neg * L + (-v).toNat * den)

/-- Pure-`ℕ` check for `cos(2π a / n) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ)` using GMP-accelerated `cosTaylorLoNat`/`HiNat`. -/
def cosAngleHiIntLe (n L : ℕ) (v : ℤ) (δc : ℚ) (a : ℕ) : Bool :=
  let q : ℕ := n * (1 <<< 64)
  let rhsNum : ℤ := v * (δc.den : ℤ) + δc.num * (L : ℤ)
  let rhsDen : ℕ := L * δc.den
  if 4 * a ≤ n then
    let (pos, neg, den) := cosTaylorHiNat (2 * piLo.m * a) q
    if 0 ≤ rhsNum then
      decide (pos * rhsDen ≤ rhsNum.toNat * den + neg * rhsDen)
    else
      decide (pos * rhsDen + (-rhsNum).toNat * den ≤ neg * rhsDen)
  else
    let (pos, neg, den) := cosTaylorLoNat (piHi.m * (n - 2 * a)) q
    if 0 ≤ rhsNum then
      decide (neg * rhsDen ≤ rhsNum.toNat * den + pos * rhsDen)
    else
      decide (neg * rhsDen + (-rhsNum).toNat * den ≤ pos * rhsDen)

lemma cosAngleLoIntGe_sound {n L k : ℕ} {v : ℤ} (hn : 3 ≤ n) (hL : 0 < L) (hk : 2 * k < n)
    (hc : cosAngleLoIntGe n L v k = true) :
    (v : ℝ) / (L : ℝ) ≤ Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hq : 0 < n * (1 <<< 64) := Nat.mul_pos (by omega) (by decide)
  have hqR : ((n * (1 <<< 64) : ℕ) : ℝ) = (n : ℝ) * ((2 : ℝ) ^ (64 : ℕ)) := by
    rw [Nat.cast_mul]; congr 1; norm_num
  unfold cosAngleLoIntGe at hc
  dsimp only at hc
  split_ifs at hc with h4 hv hv
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorLoNat; dsimp only; positivity
    have hv_eq : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv
    have hdiv : (v : ℝ) / (L : ℝ) ≤
        (((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).1 : ℝ) -
         ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) := by
      rw [div_le_div_iff₀ hLR hden_pos]
      have hcR : (v.toNat : ℝ) * ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) +
          ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.1 : ℝ) * (L : ℝ) ≤
          ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).1 : ℝ) * (L : ℝ) := by exact_mod_cast hc
      rw [hv_eq] at hcR; linarith
    have htay := cosTaylorLoNat_le (p := 2 * piHi.m * k) (q := n * (1 <<< 64)) hq
    have harg : ((2 * piHi.m * k : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piHiQ, piHi]; push_cast; ring
    rw [harg] at htay
    have hle_cos : Real.cos ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hxHi_nn : (0 : ℝ) ≤ ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
        have := piHiQ_pos; push_cast; positivity
      have hle : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_le_piHiQ (by norm_num)) (Nat.cast_nonneg k)) hnR.le
      have hxHi_pi : ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi := by
        push_cast
        have h4R : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
        have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
        have h2 : 2 * (piHiQ : ℝ) * (k : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
          rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]; nlinarith
        exact h2.trans piHiQ_div2_lt_pi
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hxHi_pi⟩ ⟨hxHi_nn, hxHi_pi⟩ hle
    exact (hdiv.trans htay).trans hle_cos
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorLoNat; dsimp only; positivity
    have hv_eq : (((-v).toNat : ℕ) : ℝ) = -(v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdiv : (v : ℝ) / (L : ℝ) ≤
        (((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).1 : ℝ) -
         ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) := by
      rw [div_le_div_iff₀ hLR hden_pos]
      have hcR : ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.1 : ℝ) * (L : ℝ) ≤
          ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).1 : ℝ) * (L : ℝ) +
          ((-v).toNat : ℝ) * ((cosTaylorLoNat (2 * piHi.m * k) (n * (1 <<< 64))).2.2 : ℝ) := by exact_mod_cast hc
      rw [hv_eq] at hcR; linarith
    have htay := cosTaylorLoNat_le (p := 2 * piHi.m * k) (q := n * (1 <<< 64)) hq
    have harg : ((2 * piHi.m * k : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piHiQ, piHi]; push_cast; ring
    rw [harg] at htay
    have hle_cos : Real.cos ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hxHi_nn : (0 : ℝ) ≤ ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
        have := piHiQ_pos; push_cast; positivity
      have hle : 2 * Real.pi * (k : ℝ) / (n : ℝ) ≤ ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_le_piHiQ (by norm_num)) (Nat.cast_nonneg k)) hnR.le
      have hxHi_pi : ((2 * piHiQ * (k : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi := by
        push_cast
        have h4R : (4 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
        have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
        have h2 : 2 * (piHiQ : ℝ) * (k : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
          rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]; nlinarith
        exact h2.trans piHiQ_div2_lt_pi
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hxHi_pi⟩ ⟨hxHi_nn, hxHi_pi⟩ hle
    exact (hdiv.trans htay).trans hle_cos
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorHiNat; dsimp only; positivity
    have hv_eq : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv
    have hdiv : (v : ℝ) / (L : ℝ) ≤
        -((((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).1 : ℝ) -
           ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.1 : ℝ)) /
          ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ)) := by
      rw [← neg_div, div_le_div_iff₀ hLR hden_pos]
      have hcR : (v.toNat : ℝ) * ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ) +
          ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).1 : ℝ) * (L : ℝ) ≤
          ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.1 : ℝ) * (L : ℝ) := by exact_mod_cast hc
      rw [hv_eq] at hcR; linarith
    have htay := le_cosTaylorHiNat (p := piLo.m * (n - 2 * k)) (q := n * (1 <<< 64)) hq
    have harg : ((piLo.m * (n - 2 * k) : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piLoQ, piLo]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub]
    have hyLo_nn : (0 : ℝ) ≤ ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piLoQ_pos; push_cast; positivity
    have hle : ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piLoQ_le_pi (Nat.cast_nonneg _)) hnR.le
    have hy_pi : Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : ((n - 2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hyLo_nn, hle.trans hy_pi⟩ ⟨by positivity, hy_pi⟩ hle
    linarith
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorHiNat; dsimp only; positivity
    have hv_eq : (((-v).toNat : ℕ) : ℝ) = -(v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdiv : (v : ℝ) / (L : ℝ) ≤
        -((((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).1 : ℝ) -
           ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.1 : ℝ)) /
          ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ)) := by
      rw [← neg_div, div_le_div_iff₀ hLR hden_pos]
      have hcR : ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).1 : ℝ) * (L : ℝ) ≤
          ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.1 : ℝ) * (L : ℝ) +
          ((-v).toNat : ℝ) * ((cosTaylorHiNat (piLo.m * (n - 2 * k)) (n * (1 <<< 64))).2.2 : ℝ) := by exact_mod_cast hc
      rw [hv_eq] at hcR; linarith
    have htay := le_cosTaylorHiNat (p := piLo.m * (n - 2 * k)) (q := n * (1 <<< 64)) hq
    have harg : ((piLo.m * (n - 2 * k) : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piLoQ, piLo]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub]
    have hyLo_nn : (0 : ℝ) ≤ ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piLoQ_pos; push_cast; positivity
    have hle : ((piLoQ * ((n - 2 * k : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piLoQ_le_pi (Nat.cast_nonneg _)) hnR.le
    have hy_pi : Real.pi * ((n - 2 * k : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : ((n - 2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hyLo_nn, hle.trans hy_pi⟩ ⟨by positivity, hy_pi⟩ hle
    linarith

lemma cosAngleHiIntLe_sound {n L a : ℕ} {v : ℤ} {δc : ℚ} (hn : 3 ≤ n) (hL : 0 < L) (ha : 2 * a < n)
    (hc : cosAngleHiIntLe n L v δc a = true) :
    Real.cos (2 * Real.pi * (a : ℝ) / (n : ℝ)) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδden : (0 : ℝ) < (δc.den : ℝ) := Nat.cast_pos.mpr δc.den_pos
  have hrhsDen : (0 : ℝ) < ((L * δc.den : ℕ) : ℝ) := by push_cast; positivity
  set rhsNum : ℤ := v * (δc.den : ℤ) + δc.num * (L : ℤ)
  have hrhs_eq : (rhsNum : ℝ) / ((L * δc.den : ℕ) : ℝ) = (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
    dsimp [rhsNum]; rw [Rat.cast_def]; push_cast; field_simp [hLR.ne', hδden.ne']
  have hq : 0 < n * (1 <<< 64) := Nat.mul_pos (by omega) (by decide)
  have hqR : ((n * (1 <<< 64) : ℕ) : ℝ) = (n : ℝ) * ((2 : ℝ) ^ (64 : ℕ)) := by
    rw [Nat.cast_mul]; congr 1; norm_num
  unfold cosAngleHiIntLe at hc
  dsimp only at hc
  split_ifs at hc with h4 hr hr
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorHiNat; dsimp only; positivity
    have hr_eq : ((rhsNum.toNat : ℕ) : ℝ) = (rhsNum : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr
    have hdiv : (((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).1 : ℝ) -
        ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
      rw [← hrhs_eq, div_le_div_iff₀ hden_pos hrhsDen]
      have hcR : ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).1 : ℝ) * ((L * δc.den : ℕ) : ℝ) ≤
          (rhsNum.toNat : ℝ) * ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) +
          ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.1 : ℝ) * ((L * δc.den : ℕ) : ℝ) := by exact_mod_cast hc
      rw [hr_eq] at hcR; linarith
    have htay := le_cosTaylorHiNat (p := 2 * piLo.m * a) (q := n * (1 <<< 64)) hq
    have harg : ((2 * piLo.m * a : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piLoQ, piLo]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxLo_nn : (0 : ℝ) ≤ ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piLoQ_pos; push_cast; positivity
    have hle : ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ 2 * Real.pi * (a : ℝ) / (n : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left piLoQ_le_pi (by norm_num)) (Nat.cast_nonneg a)) hnR.le
    have hx_pi : 2 * Real.pi * (a : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha.le
      nlinarith [Real.pi_pos]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨hxLo_nn, hle.trans hx_pi⟩ ⟨by positivity, hx_pi⟩ hle).trans (htay.trans hdiv)
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorHiNat; dsimp only; positivity
    have hr_eq : (((-rhsNum).toNat : ℕ) : ℝ) = -(rhsNum : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdiv : (((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).1 : ℝ) -
        ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
      rw [← hrhs_eq, div_le_div_iff₀ hden_pos hrhsDen]
      have hcR : ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).1 : ℝ) * ((L * δc.den : ℕ) : ℝ) +
          ((-rhsNum).toNat : ℝ) * ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.2 : ℝ) ≤
          ((cosTaylorHiNat (2 * piLo.m * a) (n * (1 <<< 64))).2.1 : ℝ) * ((L * δc.den : ℕ) : ℝ) := by exact_mod_cast hc
      rw [hr_eq] at hcR; linarith
    have htay := le_cosTaylorHiNat (p := 2 * piLo.m * a) (q := n * (1 <<< 64)) hq
    have harg : ((2 * piLo.m * a : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piLoQ, piLo]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxLo_nn : (0 : ℝ) ≤ ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piLoQ_pos; push_cast; positivity
    have hle : ((2 * piLoQ * (a : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ 2 * Real.pi * (a : ℝ) / (n : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left piLoQ_le_pi (by norm_num)) (Nat.cast_nonneg a)) hnR.le
    have hx_pi : 2 * Real.pi * (a : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hnR]
      have : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha.le
      nlinarith [Real.pi_pos]
    exact (Real.strictAntiOn_cos.antitoneOn ⟨hxLo_nn, hle.trans hx_pi⟩ ⟨by positivity, hx_pi⟩ hle).trans (htay.trans hdiv)
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorLoNat; dsimp only; positivity
    have hr_eq : ((rhsNum.toNat : ℕ) : ℝ) = (rhsNum : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr
    have hdiv : -((((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).1 : ℝ) -
        ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ)) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
      rw [← hrhs_eq, ← neg_div, div_le_div_iff₀ hden_pos hrhsDen]
      have hcR : ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.1 : ℝ) * ((L * δc.den : ℕ) : ℝ) ≤
          (rhsNum.toNat : ℝ) * ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ) +
          ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).1 : ℝ) * ((L * δc.den : ℕ) : ℝ) := by exact_mod_cast hc
      rw [hr_eq] at hcR; linarith
    have htay := cosTaylorLoNat_le (p := piHi.m * (n - 2 * a)) (q := n * (1 <<< 64)) hq
    have harg : ((piHi.m * (n - 2 * a) : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piHiQ, piHi]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n - 2 * a : ℕ) : ℝ) = (n : ℝ) - 2 * (a : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * a ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (a : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub]
    have hyHi_nn : (0 : ℝ) ≤ ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piHiQ_pos; push_cast; positivity
    have hle : Real.pi * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) ≤ ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_le_piHiQ (Nat.cast_nonneg _)) hnR.le
    have hyHi_pi : ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi := by
      push_cast
      have h2n : 2 * (n - 2 * a) ≤ n := by omega
      have h2nR : (2 : ℝ) * ((n - 2 * a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
      have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
      have h2 : (piHiQ : ℝ) * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
        rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]; nlinarith
      exact h2.trans piHiQ_div2_lt_pi
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hyHi_pi⟩ ⟨hyHi_nn, hyHi_pi⟩ hle
    linarith
  · rw [decide_eq_true_eq] at hc
    have hden_pos : (0 : ℝ) < ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ) := by
      unfold cosTaylorLoNat; dsimp only; positivity
    have hr_eq : (((-rhsNum).toNat : ℕ) : ℝ) = -(rhsNum : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hdiv : -((((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).1 : ℝ) -
        ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.1 : ℝ)) /
        ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ)) ≤ (v : ℝ) / (L : ℝ) + (δc : ℝ) := by
      rw [← hrhs_eq, ← neg_div, div_le_div_iff₀ hden_pos hrhsDen]
      have hcR : ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.1 : ℝ) * ((L * δc.den : ℕ) : ℝ) +
          ((-rhsNum).toNat : ℝ) * ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).2.2 : ℝ) ≤
          ((cosTaylorLoNat (piHi.m * (n - 2 * a)) (n * (1 <<< 64))).1 : ℝ) * ((L * δc.den : ℕ) : ℝ) := by exact_mod_cast hc
      rw [hr_eq] at hcR; linarith
    have htay := cosTaylorLoNat_le (p := piHi.m * (n - 2 * a)) (q := n * (1 <<< 64)) hq
    have harg : ((piHi.m * (n - 2 * a) : ℕ) : ℝ) / ((n * (1 <<< 64) : ℕ) : ℝ) =
        ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      rw [hqR]; simp only [piHiQ, piHi]; push_cast; ring
    rw [harg] at htay
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((n - 2 * a : ℕ) : ℝ) = (n : ℝ) - 2 * (a : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * a ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    have hangle : 2 * Real.pi * (a : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) := by
      rw [hsub]; field_simp [hnR.ne']; ring
    rw [hangle, Real.cos_pi_sub]
    have hyHi_nn : (0 : ℝ) ≤ ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      have := piHiQ_pos; push_cast; positivity
    have hle : Real.pi * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) ≤ ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_le_piHiQ (Nat.cast_nonneg _)) hnR.le
    have hyHi_pi : ((piHiQ * ((n - 2 * a : ℕ) : ℚ) / (n : ℚ) : ℚ) : ℝ) ≤ Real.pi := by
      push_cast
      have h2n : 2 * (n - 2 * a) ≤ n := by omega
      have h2nR : (2 : ℝ) * ((n - 2 * a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
      have hp : (0 : ℝ) ≤ (piHiQ : ℝ) := le_trans Real.pi_pos.le pi_le_piHiQ
      have h2 : (piHiQ : ℝ) * ((n - 2 * a : ℕ) : ℝ) / (n : ℝ) ≤ (piHiQ : ℝ) / 2 := by
        rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]; nlinarith
      exact h2.trans piHiQ_div2_lt_pi
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hyHi_pi⟩ ⟨hyHi_nn, hyHi_pi⟩ hle
    linarith

/-- Linear `O(L)` list walker checking monotonicity and endpoint cosine bounds for `idx = 0..2*L`. -/
def verifyCosineBinsList (n L : ℕ) (δc : ℚ) : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | idx, a :: b :: rest =>
    let v : ℤ := (L : ℤ) - (idx : ℤ)
    let ok := decide (a ≤ b) &&
      (if a < b then
        cosAngleLoIntGe n L v (b - 1) && cosAngleHiIntLe n L v δc a
      else true)
    if ok then verifyCosineBinsList n L δc (idx + 1) (b :: rest) else false

/-- `O(L)` verifier for `CosBinCert` (single pass over `bounds.toList`, zero `O(L^2)` `Array.getD`). -/
def verifyCosineBins (cert : CosBinCert) : Bool :=
  let n := cert.n; let L := cert.L
  decide (3 ≤ n) && (n % 2 == 1) && decide (0 < L) && decide (0 ≤ cert.δc) &&
  (cert.bounds.size == 2 * L + 2) &&
  (cert.bounds.getD 0 1 == 0) &&
  (cert.bounds.getD (2 * L + 1) 0 == (n - 1) / 2 + 1) &&
  verifyCosineBinsList n L cert.δc 0 cert.bounds.toList

/-- Find the bin index `idx ∈ [0, 2*L]` containing `k ∈ [0, (n-1)/2]`. -/
def findCosBinIdx (bounds : Array ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, idx => idx
  | rem + 1, idx =>
    if k < bounds.getD (idx + 1) 0 then idx
    else findCosBinIdx bounds k rem (idx + 1)

lemma verifyCosineBinsList_spec {n L : ℕ} {δc : ℚ} :
    ∀ (xs : List ℕ) (idx : ℕ), verifyCosineBinsList n L δc idx xs = true →
      ∀ i < xs.length - 1,
        let a := xs.getD i 0
        let b := xs.getD (i + 1) 0
        let v : ℤ := (L : ℤ) - ((idx + i : ℕ) : ℤ)
        a ≤ b ∧ (a < b → cosAngleLoIntGe n L v (b - 1) = true ∧
          cosAngleHiIntLe n L v δc a = true)
  | [], _, _, _, hi => by simp at hi
  | [_], _, _, _, hi => by simp at hi
  | a :: b :: rest, idx, hgo, i, hi => by
    unfold verifyCosineBinsList at hgo
    set v0 : ℤ := (L : ℤ) - (idx : ℤ)
    set ok0 : Bool := decide (a ≤ b) &&
      (if a < b then cosAngleLoIntGe n L v0 (b - 1) && cosAngleHiIntLe n L v0 δc a else true)
    have hcond : (if ok0 then verifyCosineBinsList n L δc (idx + 1) (b :: rest) else false) = true := hgo
    split_ifs at hcond with hok
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
      simp only [ok0, Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1, fun hlt => ?_⟩
      have h2 := hok.2
      dsimp only [v0] at h2
      simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h2
      exact h2
    | succ i' =>
      have hi' : i' < (b :: rest).length - 1 := by simp only [List.length_cons] at hi ⊢; omega
      have hsub := verifyCosineBinsList_spec (b :: rest) (idx + 1) hcond i' hi'
      simpa only [show idx + 1 + i' = idx + (i' + 1) by omega, List.getD_cons_succ] using hsub

lemma findCosBinIdx_spec (bounds : Array ℕ) (k : ℕ) :
    ∀ (rem idx : ℕ),
      bounds.getD idx 0 ≤ k → k < bounds.getD (idx + rem) 0 →
      (∀ i, idx ≤ i → i < idx + rem → bounds.getD i 0 ≤ bounds.getD (i + 1) 0) →
      let r := findCosBinIdx bounds k rem idx
      idx ≤ r ∧ r < idx + rem ∧ bounds.getD r 0 ≤ k ∧ k < bounds.getD (r + 1) 0
  | 0, idx, hlo, hhi, _ => by rw [Nat.add_zero] at hhi; omega
  | rem + 1, idx, hlo, hhi, hmono => by
    unfold findCosBinIdx
    split_ifs with hlt
    · exact ⟨le_rfl, by omega, hlo, hlt⟩
    · push Not at hlt
      have hsub := findCosBinIdx_spec bounds k rem (idx + 1) hlt
        (by rwa [show idx + 1 + rem = idx + (rem + 1) by omega])
        (fun i hi1 hi2 => hmono i (by omega) (by omega))
      exact ⟨by have := hsub.1; omega, by have := hsub.2.1; omega, hsub.2.2.1, hsub.2.2.2⟩

lemma bounds_mono_le {bounds : Array ℕ} {M : ℕ}
    (hstep : ∀ i < M, bounds.getD i 0 ≤ bounds.getD (i + 1) 0) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ M → bounds.getD i 0 ≤ bounds.getD j 0 := by
  intro i j hij hjM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans (hstep (i + d) (by omega))

/-- Soundness of `verifyCosineBins`: certifies `CosQuant`, range `[-L, L]`, and exact
frequency-independent bin multiplicities `binCount n m v = cert.countOf v` for ALL `f ≠ 0`. -/
theorem verifyCosineBins_sound (cert : CosBinCert) [Fact (Nat.Prime cert.n)]
    (f : ZMod cert.n) (hf : f ≠ 0) (hc : verifyCosineBins cert = true) :
    ∃ m : ZMod cert.n → ℤ,
      CosQuant cert.n f cert.L m (cert.δc : ℝ) ∧
      (∀ j : ZMod cert.n, m j ∈ Finset.Icc (-(cert.L : ℤ)) (cert.L : ℤ)) ∧
      (∀ v : ℤ, binCount cert.n m v = cert.countOf v) := by
  unfold verifyCosineBins at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hn3, hnOdd⟩, hL⟩, hδc⟩, hsize⟩, hb0⟩, hbEnd⟩, hgo⟩ := hc
  set H := (cert.n - 1) / 2
  have hn_pos : 0 < cert.n := by omega
  have h2H : 2 * H + 1 = cert.n := by omega
  have hspecL := verifyCosineBinsList_spec cert.bounds.toList 0 hgo
  have hspec : ∀ i, 0 ≤ i → i < 0 + (2 * cert.L + 1) →
      let a := cert.bounds.getD i 0
      let b := cert.bounds.getD (i + 1) 0
      let v : ℤ := (cert.L : ℤ) - (i : ℤ)
      a ≤ b ∧ (a < b → cosAngleLoIntGe cert.n cert.L v (b - 1) = true ∧
        cosAngleHiIntLe cert.n cert.L v cert.δc a = true) := fun i _ hi => by
    have hi' : i < cert.bounds.toList.length - 1 := by rw [Array.length_toList, hsize]; omega
    simpa only [Nat.zero_add, array_getD_eq_toList_getD] using hspecL i hi'
  have hmono : ∀ i < 2 * cert.L + 1, cert.bounds.getD i 0 ≤ cert.bounds.getD (i + 1) 0 :=
    fun i hi => (hspec i (Nat.zero_le _) (by omega)).1
  have h0_eq : cert.bounds.getD 0 0 = 0 := by
    have hlt0 : 0 < cert.bounds.size := by omega
    simp only [Array.getD, hlt0, ↓reduceDIte] at hb0 ⊢; exact hb0
  let foldK : ZMod cert.n → ℕ := fun j => min (f * j).val (cert.n - (f * j).val)
  have hfoldK_le : ∀ j : ZMod cert.n, foldK j ≤ H := fun j => by
    have hlt : (f * j).val < cert.n := ZMod.val_lt (f * j)
    dsimp only [foldK]; omega
  let idxOf : ZMod cert.n → ℕ := fun j => findCosBinIdx cert.bounds (foldK j) (2 * cert.L + 1) 0
  let m : ZMod cert.n → ℤ := fun j => (cert.L : ℤ) - (idxOf j : ℤ)
  have hidx_spec : ∀ j : ZMod cert.n,
      idxOf j < 2 * cert.L + 1 ∧ cert.bounds.getD (idxOf j) 0 ≤ foldK j ∧
      foldK j < cert.bounds.getD (idxOf j + 1) 0 := fun j => by
    have h := findCosBinIdx_spec cert.bounds (foldK j) (2 * cert.L + 1) 0
      (by rw [h0_eq]; exact Nat.zero_le _) (by simp only [Nat.zero_add, hbEnd]; have := hfoldK_le j; omega)
      (fun i _ hi => hmono i (by omega))
    exact ⟨by simpa using h.2.1, h.2.2.1, h.2.2.2⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · -- `CosQuant`
    intro j
    obtain ⟨hilt, hge, hlt⟩ := hidx_spec j
    have hcos_fold : Real.cos (2 * Real.pi * ((f * j).val : ℝ) / (cert.n : ℝ)) =
        Real.cos (2 * Real.pi * (foldK j : ℝ) / (cert.n : ℝ)) := by
      dsimp only [foldK]
      by_cases hle : (f * j).val ≤ cert.n - (f * j).val
      · rw [min_eq_left hle]
      · push Not at hle
        rw [min_eq_right hle.le]
        have hlt_n : (f * j).val < cert.n := ZMod.val_lt (f * j)
        have hsub : ((cert.n - (f * j).val : ℕ) : ℝ) = (cert.n : ℝ) - ((f * j).val : ℝ) := Nat.cast_sub hlt_n.le
        rw [hsub]
        have heq : 2 * Real.pi * ((cert.n : ℝ) - ((f * j).val : ℝ)) / (cert.n : ℝ) =
            2 * Real.pi - 2 * Real.pi * ((f * j).val : ℝ) / (cert.n : ℝ) := by
          have hnR : (cert.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          field_simp [hnR]
        rw [heq, Real.cos_two_pi_sub]
    rw [hcos_fold]
    set a := cert.bounds.getD (idxOf j) 0
    set b := cert.bounds.getD (idxOf j + 1) 0
    have hab : a < b := by omega
    have hb_le : b ≤ H + 1 := by
      have := bounds_mono_le hmono (show idxOf j + 1 ≤ 2 * cert.L + 1 by omega) le_rfl
      omega
    have h2b : 2 * (b - 1) < cert.n := by omega
    have h2a : 2 * a < cert.n := by omega
    obtain ⟨hloQ, hhiQ⟩ := (hspec (idxOf j) (Nat.zero_le _) (by omega)).2 hab
    have hangle_le1 : 2 * Real.pi * (a : ℝ) / (cert.n : ℝ) ≤ 2 * Real.pi * (foldK j : ℝ) / (cert.n : ℝ) := by
      gcongr
    have hangle_le2 : 2 * Real.pi * (foldK j : ℝ) / (cert.n : ℝ) ≤ 2 * Real.pi * ((b - 1 : ℕ) : ℝ) / (cert.n : ℝ) := by
      gcongr; exact_mod_cast (show foldK j ≤ b - 1 by omega)
    have hangle_pi : 2 * Real.pi * ((b - 1 : ℕ) : ℝ) / (cert.n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have : (2 : ℝ) * ((b - 1 : ℕ) : ℝ) ≤ (cert.n : ℝ) := by exact_mod_cast h2b.le
      nlinarith [Real.pi_pos]
    constructor
    · have h2 := cosAngleLoIntGe_sound hn3 hL h2b hloQ
      have h3 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hangle_le2.trans hangle_pi⟩ ⟨by positivity, hangle_pi⟩ hangle_le2
      exact h2.trans h3
    · have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hangle_le1.trans (hangle_le2.trans hangle_pi)⟩
        ⟨by positivity, hangle_le2.trans hangle_pi⟩ hangle_le1
      have h2 := cosAngleHiIntLe_sound hn3 hL h2a hhiQ
      exact h1.trans h2
  · -- Range `m j ∈ Icc (-L) L`
    intro j
    have hilt := (hidx_spec j).1
    simp only [Finset.mem_Icc, m]; omega
  · -- Exact `binCount n m v = cert.countOf v`
    intro v
    unfold binCount CosBinCert.countOf
    by_cases hv : -(cert.L : ℤ) ≤ v ∧ v ≤ (cert.L : ℤ)
    · simp only [hv, and_self, ↓reduceIte]
      set idx := ((cert.L : ℤ) - v).toNat
      have hidx_lt : idx < 2 * cert.L + 1 := by omega
      set a := cert.bounds.getD idx 0
      set b := cert.bounds.getD (idx + 1) 0
      have hmem_iff : ∀ j : ZMod cert.n, m j = v ↔ a ≤ foldK j ∧ foldK j < b := fun j => by
        obtain ⟨hilt, hge, hlt⟩ := hidx_spec j
        constructor
        · intro hmj
          have heq : idxOf j = idx := by dsimp [m, idx] at hmj ⊢; omega
          dsimp only [a, b]; rw [← heq]; exact ⟨hge, hlt⟩
        · rintro ⟨hj1, hj2⟩
          have heq : idxOf j = idx := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have := bounds_mono_le hmono (show idxOf j + 1 ≤ idx by omega) (by omega)
              omega
            · have := bounds_mono_le hmono (show idx + 1 ≤ idxOf j by omega) (by omega)
              omega
          dsimp [m]; rw [heq]; omega
      have hfilt : Finset.univ.filter (fun j : ZMod cert.n => m j = v) =
          Finset.univ.filter (fun j : ZMod cert.n => a ≤ foldK j ∧ foldK j < b) :=
        Finset.filter_congr fun j _ => hmem_iff j
      rw [hfilt]
      let e : ZMod cert.n ≃ ZMod cert.n := Equiv.mulLeft₀ f hf
      have hbij : (Finset.univ.filter (fun j : ZMod cert.n => a ≤ foldK j ∧ foldK j < b)).card =
          (Finset.univ.filter (fun x : ZMod cert.n => a ≤ min x.val (cert.n - x.val) ∧ min x.val (cert.n - x.val) < b)).card := by
        refine Finset.card_nbij (fun j => f * j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro j₁ _ j₂ _ h; exact e.injective h
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, foldK]
          rwa [show f * e.symm x = x from e.apply_symm_apply x]
      rw [hbij]
      have hfib : (Finset.univ.filter (fun x : ZMod cert.n => a ≤ min x.val (cert.n - x.val) ∧ min x.val (cert.n - x.val) < b)).card =
          ∑ k ∈ Finset.Ico a b, (Finset.univ.filter (fun x : ZMod cert.n => min x.val (cert.n - x.val) = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
          exact ⟨fun h => ⟨min x.val (cert.n - x.val), h, rfl⟩, fun ⟨k, hk, heq⟩ => heq ▸ hk⟩
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_filter]; intro x _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hfib]
      have hb_le : b ≤ H + 1 := by
        have := bounds_mono_le hmono (show idx + 1 ≤ 2 * cert.L + 1 by omega) le_rfl
        omega
      have hfiber_card : ∀ k ∈ Finset.Ico a b,
          (Finset.univ.filter (fun x : ZMod cert.n => min x.val (cert.n - x.val) = k)).card =
            if k = 0 then 1 else 2 := by
        intro k hk
        have hkH : k ≤ H := by simp only [Finset.mem_Ico] at hk; omega
        by_cases hk0 : k = 0
        · subst hk0; simp only [↓reduceIte]
          have hset : Finset.univ.filter (fun x : ZMod cert.n => min x.val (cert.n - x.val) = 0) = {0} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            have hlt_n := ZMod.val_lt x
            constructor
            · intro hm
              have hx0 : x.val = 0 := by omega
              exact (ZMod.val_eq_zero x).mp hx0
            · rintro rfl; simp
          rw [hset, Finset.card_singleton]
        · simp only [hk0, ↓reduceIte]
          have hset : Finset.univ.filter (fun x : ZMod cert.n => min x.val (cert.n - x.val) = k) =
              {(k : ZMod cert.n), ((cert.n - k : ℕ) : ZMod cert.n)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            have hlt_n := ZMod.val_lt x
            have hk_lt : k < cert.n := by omega
            have hnk_lt : cert.n - k < cert.n := by omega
            constructor
            · intro hm
              have hdisj : x.val = k ∨ x.val = cert.n - k := by omega
              rcases hdisj with h1 | h2
              · left; rw [← h1, ZMod.natCast_zmod_val]
              · right; rw [← h2, ZMod.natCast_zmod_val]
            · rintro (rfl | rfl)
              · rw [ZMod.val_natCast_of_lt hk_lt]; omega
              · rw [ZMod.val_natCast_of_lt hnk_lt]; omega
          have hne_pair : (k : ZMod cert.n) ≠ ((cert.n - k : ℕ) : ZMod cert.n) := by
            intro heq
            have hv1 := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
            omega
          rw [hset, Finset.card_pair hne_pair]
      rw [Finset.sum_congr rfl hfiber_card]
      by_cases hab0 : a = 0 ∧ 0 < b
      · have hcond : (a == 0 && 0 < b) = true := by simp [hab0]
        rw [hcond]
        simp only [↓reduceIte, hab0.1, Nat.sub_zero]
        have hsplit : Finset.Ico 0 b = insert 0 (Finset.Ico 1 b) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [↓reduceIte]
        have hrest : ∑ k ∈ Finset.Ico 1 b, (if k = 0 then (1 : ℕ) else 2) = 2 * (b - 1) := by
          have hc' : ∀ k ∈ Finset.Ico 1 b, (if k = 0 then (1 : ℕ) else 2) = 2 := fun k hk => by
            simp only [Finset.mem_Ico] at hk; simp [show k ≠ 0 by omega]
          rw [Finset.sum_congr rfl hc', Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
        rw [hrest]; omega
      · have hcond : (a == 0 && 0 < b) = false := by
          by_cases ha0 : a = 0
          · have hb0' : b = 0 := by by_contra h; exact hab0 ⟨ha0, Nat.pos_of_ne_zero h⟩
            simp [ha0, hb0']
          · simp [ha0]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hc' : ∀ k ∈ Finset.Ico a b, (if k = 0 then (1 : ℕ) else 2) = 2 := fun k hk => by
          simp only [Finset.mem_Ico] at hk
          have : k ≠ 0 := by omega
          simp [this]
        rw [Finset.sum_congr rfl hc', Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
    · simp only [hv, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have hilt := (hidx_spec j).1
      dsimp only [m]; omega

/-! ### Section 2: `abelKernel` Witness Checks & Per-Tilt 2D DP Verifiers -/

lemma abelKernel_gt_r {r δ y : ℝ} (hδ : 0 < δ) (_hδr : δ < r) (hy : r < y) :
    abelKernel r δ y = (2 * y / δ) * (Real.arccos ((r - δ) / y) - Real.arccos (r / y)) := by
  have hy1 : ¬ y ≤ r - δ := by linarith
  unfold abelKernel
  simp only [hy1, ↓reduceIte, min_eq_left hy.le,
    Real.arcsin_eq_pi_div_two_sub_arccos]
  ring

/-- Certifies `θ ≤ Real.arccos x` via pure-`ℕ` `cosTaylorLoNat` (zero `ℤ` ops in kernel). -/
def checkArccosLo (x θ : ℚ) : Bool :=
  decide (0 ≤ θ.num) && decide (θ.num.toNat * (1 <<< 64) ≤ piLo.m * θ.den) &&
  let (pos, neg, den) := cosTaylorLoNat θ.num.toNat θ.den
  if 0 ≤ x.num then
    decide (x.num.toNat * den + neg * x.den ≤ pos * x.den)
  else
    decide (neg * x.den ≤ pos * x.den + (-x.num).toNat * den)

/-- Certifies `Real.arccos x ≤ θ` via pure-`ℕ` `cosTaylorHiNat` (zero `ℤ` ops in kernel). -/
def checkArccosHi (x θ : ℚ) : Bool :=
  decide (0 ≤ θ.num) && decide (θ.num.toNat * (1 <<< 64) ≤ piLo.m * θ.den) &&
  let (pos, neg, den) := cosTaylorHiNat θ.num.toNat θ.den
  if 0 ≤ x.num then
    decide (pos * x.den ≤ x.num.toNat * den + neg * x.den)
  else
    decide (pos * x.den + (-x.num).toNat * den ≤ neg * x.den)

lemma checkArccosLo_sound {x θ : ℚ} (h : checkArccosLo x θ = true) :
    (θ : ℝ) ≤ Real.arccos (x : ℝ) := by
  unfold checkArccosLo at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hpi⟩, hcos⟩ := h
  have hθden : (0 : ℝ) < (θ.den : ℝ) := Nat.cast_pos.mpr θ.den_pos
  have hxden : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
  have hθn : ((θ.num.toNat : ℕ) : ℝ) = (θ.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  have hθ_nn : (0 : ℝ) ≤ (θ : ℝ) := by rw [Rat.cast_def]; exact div_nonneg (by exact_mod_cast h0) hθden.le
  have hθ_pi : (θ : ℝ) ≤ Real.pi := by
    have h1 : (θ : ℝ) ≤ (piLoQ : ℝ) := by
      rw [Rat.cast_def]; simp only [piLoQ, piLo]; push_cast
      rw [show (2 : ℝ) ^ (-64 : ℤ) = ((2 : ℝ) ^ (64 : ℕ))⁻¹ by norm_num, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ hθden (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 : ℕ))]
      have hsh : ((1 <<< 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
      rw [← hθn, ← hsh]; exact_mod_cast hpi
    exact h1.trans piLoQ_le_pi
  refine arccos_ge_of_cos_ge hθ_nn hθ_pi ?_
  have hden_pos : (0 : ℝ) < ((cosTaylorLoNat θ.num.toNat θ.den).2.2 : ℝ) := by
    unfold cosTaylorLoNat; dsimp only; have : 0 < θ.den := θ.den_pos; positivity
  have htay := cosTaylorLoNat_le (p := θ.num.toNat) (q := θ.den) θ.den_pos
  rw [hθn, ← Rat.cast_def θ] at htay
  refine le_trans ?_ htay
  rw [Rat.cast_def, div_le_div_iff₀ hxden hden_pos]
  split_ifs at hcos with hx0
  · rw [decide_eq_true_eq] at hcos
    have hxn : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
    have hcR : (x.num.toNat : ℝ) * ((cosTaylorLoNat θ.num.toNat θ.den).2.2 : ℝ) +
        ((cosTaylorLoNat θ.num.toNat θ.den).2.1 : ℝ) * (x.den : ℝ) ≤
        ((cosTaylorLoNat θ.num.toNat θ.den).1 : ℝ) * (x.den : ℝ) := by exact_mod_cast hcos
    rw [hxn] at hcR; linarith
  · rw [decide_eq_true_eq] at hcos
    have hxn : (((-x.num).toNat : ℕ) : ℝ) = -(x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hcR : ((cosTaylorLoNat θ.num.toNat θ.den).2.1 : ℝ) * (x.den : ℝ) ≤
        ((cosTaylorLoNat θ.num.toNat θ.den).1 : ℝ) * (x.den : ℝ) +
        ((-x.num).toNat : ℝ) * ((cosTaylorLoNat θ.num.toNat θ.den).2.2 : ℝ) := by exact_mod_cast hcos
    rw [hxn] at hcR; linarith

lemma checkArccosHi_sound {x θ : ℚ} (h : checkArccosHi x θ = true) :
    Real.arccos (x : ℝ) ≤ (θ : ℝ) := by
  unfold checkArccosHi at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hpi⟩, hcos⟩ := h
  have hθden : (0 : ℝ) < (θ.den : ℝ) := Nat.cast_pos.mpr θ.den_pos
  have hxden : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
  have hθn : ((θ.num.toNat : ℕ) : ℝ) = (θ.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  have hθ_nn : (0 : ℝ) ≤ (θ : ℝ) := by rw [Rat.cast_def]; exact div_nonneg (by exact_mod_cast h0) hθden.le
  have hθ_pi : (θ : ℝ) ≤ Real.pi := by
    have h1 : (θ : ℝ) ≤ (piLoQ : ℝ) := by
      rw [Rat.cast_def]; simp only [piLoQ, piLo]; push_cast
      rw [show (2 : ℝ) ^ (-64 : ℤ) = ((2 : ℝ) ^ (64 : ℕ))⁻¹ by norm_num, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ hθden (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 : ℕ))]
      have hsh : ((1 <<< 64 : ℕ) : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by norm_num
      rw [← hθn, ← hsh]; exact_mod_cast hpi
    exact h1.trans piLoQ_le_pi
  refine arccos_le_of_cos_le hθ_nn hθ_pi ?_
  have hden_pos : (0 : ℝ) < ((cosTaylorHiNat θ.num.toNat θ.den).2.2 : ℝ) := by
    unfold cosTaylorHiNat; dsimp only; have : 0 < θ.den := θ.den_pos; positivity
  have htay := le_cosTaylorHiNat (p := θ.num.toNat) (q := θ.den) θ.den_pos
  rw [hθn, ← Rat.cast_def θ] at htay
  refine le_trans htay ?_
  rw [Rat.cast_def, div_le_div_iff₀ hden_pos hxden]
  split_ifs at hcos with hx0
  · rw [decide_eq_true_eq] at hcos
    have hxn : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx0
    have hcR : ((cosTaylorHiNat θ.num.toNat θ.den).1 : ℝ) * (x.den : ℝ) ≤
        (x.num.toNat : ℝ) * ((cosTaylorHiNat θ.num.toNat θ.den).2.2 : ℝ) +
        ((cosTaylorHiNat θ.num.toNat θ.den).2.1 : ℝ) * (x.den : ℝ) := by exact_mod_cast hcos
    rw [hxn] at hcR; linarith
  · rw [decide_eq_true_eq] at hcos
    have hxn : (((-x.num).toNat : ℕ) : ℝ) = -(x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hcR : ((cosTaylorHiNat θ.num.toNat θ.den).1 : ℝ) * (x.den : ℝ) +
        ((-x.num).toNat : ℝ) * ((cosTaylorHiNat θ.num.toNat θ.den).2.2 : ℝ) ≤
        ((cosTaylorHiNat θ.num.toNat θ.den).2.1 : ℝ) * (x.den : ℝ) := by exact_mod_cast hcos
    rw [hxn] at hcR; linarith

/-- Certifies `valLo.val ≤ abelKernel r δ y` at rational `(r, δ, y)`. -/
def checkAbelPtLo (r δ y θ1Lo θ2Hi : ℚ) (valLo : Dyad) : Bool :=
  if y ≤ r - δ then valLo.m == 0
  else if y ≤ r then
    checkArccosLo ((r - δ) / y) θ1Lo && valLo.le (ratToDyadLo (2 * y / δ * θ1Lo))
  else
    checkArccosLo ((r - δ) / y) θ1Lo && checkArccosHi (r / y) θ2Hi &&
    decide (θ2Hi ≤ θ1Lo) && valLo.le (ratToDyadLo (2 * y / δ * (θ1Lo - θ2Hi)))

/-- Certifies `abelKernel r δ y ≤ valHi.val` at rational `(r, δ, y)`. -/
def checkAbelPtHi (r δ y θ1Hi θ2Lo : ℚ) (valHi : Dyad) : Bool :=
  if y ≤ r - δ then true
  else if y ≤ r then
    checkArccosHi ((r - δ) / y) θ1Hi && (ratToDyadHi (2 * y / δ * θ1Hi)).le valHi
  else
    checkArccosHi ((r - δ) / y) θ1Hi && checkArccosLo (r / y) θ2Lo &&
    decide (θ2Lo ≤ θ1Hi) && (ratToDyadHi (2 * y / δ * (θ1Hi - θ2Lo))).le valHi

lemma checkAbelPtLo_sound {r δ y θ1Lo θ2Hi : ℚ} {valLo : Dyad}
    (hδ : 0 < δ) (hδr : δ < r) (hc : checkAbelPtLo r δ y θ1Lo θ2Hi valLo = true) :
    valLo.val ≤ abelKernel (r : ℝ) (δ : ℝ) (y : ℝ) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδrR : (δ : ℝ) < (r : ℝ) := by exact_mod_cast hδr
  unfold checkAbelPtLo at hc
  split_ifs at hc with h1 h2
  · simp only [beq_iff_eq] at hc
    rw [abelKernel_of_le (by exact_mod_cast h1)]; simp [Dyad.val, hc]
  · push Not at h1
    simp only [Bool.and_eq_true] at hc
    have h1R : (r : ℝ) - (δ : ℝ) < (y : ℝ) := by
      have : ((r - δ : ℚ) : ℝ) < (y : ℝ) := by exact_mod_cast h1
      simpa using this
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    rw [abelKernel_eq_arccos hδrR h1R (by exact_mod_cast h2)]
    have harc := checkArccosLo_sound hc.1
    have hθ0 : (0 : ℝ) ≤ (θ1Lo : ℝ) := by
      unfold checkArccosLo at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact_mod_cast Rat.num_nonneg.mp hc.1.1.1
    have hnn : (0 : ℝ) ≤ ((2 * y / δ * θ1Lo : ℚ) : ℝ) := by push_cast; positivity
    have hq := ratToDyadLo_le (2 * y / δ * θ1Lo)
    rw [max_eq_right hnn] at hq
    have hle1 := (Dyad.val_le_of_le hc.2).trans hq
    push_cast at hle1
    have hcast : (((r - δ) / y : ℚ) : ℝ) = ((r : ℝ) - (δ : ℝ)) / (y : ℝ) := by push_cast; rfl
    rw [hcast] at harc
    calc valLo.val ≤ 2 * (y : ℝ) / (δ : ℝ) * (θ1Lo : ℝ) := hle1
      _ ≤ 2 * (y : ℝ) / (δ : ℝ) * Real.arccos (((r : ℝ) - (δ : ℝ)) / (y : ℝ)) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
  · push Not at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h2R : (r : ℝ) < (y : ℝ) := by exact_mod_cast h2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    rw [abelKernel_gt_r hδR hδrR h2R]
    have harc1 := checkArccosLo_sound hc.1.1.1
    have harc2 := checkArccosHi_sound hc.1.1.2
    have hsub_nn : (0 : ℝ) ≤ (θ1Lo : ℝ) - (θ2Hi : ℝ) := by
      have : (θ2Hi : ℝ) ≤ (θ1Lo : ℝ) := by exact_mod_cast hc.1.2
      linarith
    have hnn : (0 : ℝ) ≤ ((2 * y / δ * (θ1Lo - θ2Hi) : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (by positivity) hsub_nn
    have hq := ratToDyadLo_le (2 * y / δ * (θ1Lo - θ2Hi))
    rw [max_eq_right hnn] at hq
    have hle1 := (Dyad.val_le_of_le hc.2).trans hq
    push_cast at hle1
    have hc1 : (((r - δ) / y : ℚ) : ℝ) = ((r : ℝ) - (δ : ℝ)) / (y : ℝ) := by push_cast; rfl
    have hc2 : ((r / y : ℚ) : ℝ) = (r : ℝ) / (y : ℝ) := by push_cast; rfl
    rw [hc1] at harc1; rw [hc2] at harc2
    calc valLo.val ≤ 2 * (y : ℝ) / (δ : ℝ) * ((θ1Lo : ℝ) - (θ2Hi : ℝ)) := hle1
      _ ≤ 2 * (y : ℝ) / (δ : ℝ) * (Real.arccos (((r : ℝ) - (δ : ℝ)) / (y : ℝ)) - Real.arccos ((r : ℝ) / (y : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma checkAbelPtHi_sound {r δ y θ1Hi θ2Lo : ℚ} {valHi : Dyad}
    (hδ : 0 < δ) (hδr : δ < r) (hc : checkAbelPtHi r δ y θ1Hi θ2Lo valHi = true) :
    abelKernel (r : ℝ) (δ : ℝ) (y : ℝ) ≤ valHi.val := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδrR : (δ : ℝ) < (r : ℝ) := by exact_mod_cast hδr
  unfold checkAbelPtHi at hc
  split_ifs at hc with h1 h2
  · have h1R : (y : ℝ) ≤ (r : ℝ) - (δ : ℝ) := by
      have : (y : ℝ) ≤ ((r - δ : ℚ) : ℝ) := by exact_mod_cast h1
      simpa using this
    rw [abelKernel_of_le h1R]; exact valHi.val_nonneg
  · push Not at h1
    simp only [Bool.and_eq_true] at hc
    have h1R : (r : ℝ) - (δ : ℝ) < (y : ℝ) := by
      have : ((r - δ : ℚ) : ℝ) < (y : ℝ) := by exact_mod_cast h1
      simpa using this
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    rw [abelKernel_eq_arccos hδrR h1R (by exact_mod_cast h2)]
    have harc := checkArccosHi_sound hc.1
    have hθ0 : 0 ≤ θ1Hi := by
      unfold checkArccosHi at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Rat.num_nonneg.mp hc.1.1.1
    have hyQ : 0 ≤ y := by linarith
    have hle1 := (le_ratToDyadHi (2 * y / δ * θ1Hi) (by positivity)).trans (Dyad.val_le_of_le hc.2)
    push_cast at hle1
    have hcast : (((r - δ) / y : ℚ) : ℝ) = ((r : ℝ) - (δ : ℝ)) / (y : ℝ) := by push_cast; rfl
    rw [hcast] at harc
    exact (mul_le_mul_of_nonneg_left harc (by positivity)).trans hle1
  · push Not at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h2R : (r : ℝ) < (y : ℝ) := by exact_mod_cast h2
    have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
    rw [abelKernel_gt_r hδR hδrR h2R]
    have harc1 := checkArccosHi_sound hc.1.1.1
    have harc2 := checkArccosLo_sound hc.1.1.2
    have hyQ : 0 ≤ y := by linarith
    have hle1 := (le_ratToDyadHi (2 * y / δ * (θ1Hi - θ2Lo))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hc.1.2))).trans (Dyad.val_le_of_le hc.2)
    push_cast at hle1
    have hc1 : (((r - δ) / y : ℚ) : ℝ) = ((r : ℝ) - (δ : ℝ)) / (y : ℝ) := by push_cast; rfl
    have hc2 : ((r / y : ℚ) : ℝ) = (r : ℝ) / (y : ℝ) := by push_cast; rfl
    rw [hc1] at harc1; rw [hc2] at harc2
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hle1

/-- Convert a `Dyad` to a `unit64`-scaled `ℕ` lower bound: `(dyadToU64Lo d : ℝ) / unit64 ≤ d.val`. -/
def dyadToU64Lo (d : Dyad) : ℕ :=
  if 0 ≤ d.e + 64 then d.m <<< (d.e + 64).toNat else d.m >>> (-(d.e + 64)).toNat

/-- Convert a `Dyad` to a `unit64`-scaled `ℕ` upper bound: `d.val ≤ (dyadToU64Hi d : ℝ) / unit64`. -/
def dyadToU64Hi (d : Dyad) : ℕ :=
  if 0 ≤ d.e + 64 then d.m <<< (d.e + 64).toNat
  else
    let s := (-(d.e + 64)).toNat
    (d.m + (1 <<< s) - 1) >>> s

lemma dyadToU64Lo_le (d : Dyad) : (dyadToU64Lo d : ℝ) / (unit64 : ℝ) ≤ d.val := by
  unfold dyadToU64Lo Dyad.val
  have hu : (unit64 : ℝ) = (2 : ℝ) ^ (64 : ℤ) := by unfold unit64; norm_num
  rw [hu, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 : ℤ))]
  split_ifs with h
  · rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg h, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · push Not at h
    set s := (-(d.e + 64)).toNat
    have hs : (s : ℤ) = -(d.e + 64) := Int.toNat_of_nonneg (by omega)
    rw [Nat.shiftRight_eq_div_pow]
    have hdiv : ((d.m / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (s : ℤ) ≤ (d.m : ℝ) := by
      rw [zpow_natCast]; exact_mod_cast Nat.div_mul_le_self d.m (2 ^ s)
    have hexp : (2 : ℝ) ^ d.e * (2 : ℝ) ^ (64 : ℤ) = ((2 : ℝ) ^ (s : ℤ))⁻¹ := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_neg, hs, neg_neg]
    rw [mul_assoc, hexp, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hdiv

lemma le_dyadToU64Hi (d : Dyad) : d.val ≤ (dyadToU64Hi d : ℝ) / (unit64 : ℝ) := by
  unfold dyadToU64Hi Dyad.val
  have hu : (unit64 : ℝ) = (2 : ℝ) ^ (64 : ℤ) := by unfold unit64; norm_num
  rw [hu, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (64 : ℤ))]
  split_ifs with h
  · rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg h, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · push Not at h
    set s := (-(d.e + 64)).toNat
    have hs : (s : ℤ) = -(d.e + 64) := Int.toNat_of_nonneg (by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hceil : d.m ≤ (d.m + 2 ^ s - 1) / 2 ^ s * 2 ^ s := by
      have hpos : 0 < 2 ^ s := by positivity
      have h1 := Nat.div_add_mod (d.m + 2 ^ s - 1) (2 ^ s)
      have h2 := Nat.mod_lt (d.m + 2 ^ s - 1) hpos
      rw [mul_comm] at h1; omega
    have hceilR : (d.m : ℝ) ≤ (((d.m + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (s : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast hceil
    have hexp : (2 : ℝ) ^ d.e * (2 : ℝ) ^ (64 : ℤ) = ((2 : ℝ) ^ (s : ℤ))⁻¹ := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_neg, hs, neg_neg]
    rw [mul_assoc, hexp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hceilR

/-- Pure-`Nat` `unit64` fixed-point builder for `qTab` (`BinTree` of depth 11) and `(ZLo, ZHi)`. -/
def buildTiltTablesGo (L : ℕ) (cnt : ℤ → ℕ) (tLo tHi eStepLo eStepHi : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Dyad → Dyad → BinTree (Dyad × Dyad × Dyad × Dyad) →
    Option (BinTree (Dyad × Dyad × Dyad × Dyad) × Dyad × Dyad)
  | 0, _, _, _, zLo, zHi, tree => some (tree, zLo, zHi)
  | rem + 1, i, eLo, eHi, zLo, zHi, tree =>
    let v : ℤ := (i : ℤ) - (L : ℤ)
    let c := cnt v
    let eLoNext := (eLo * eStepLo) >>> 64
    let eHiNext := (eHi * eStepHi + unit64 - 1) >>> 64
    if c == 0 then
      buildTiltTablesGo L cnt tLo tHi eStepLo eStepHi rem (i + 1) eLoNext eHiNext zLo zHi tree
    else if c < 2 ^ 16 then
      let teLo := (tLo * eLo) >>> 64
      let teHi := (tHi * eHi + unit64 - 1) >>> 64
      let dLo := unit64 + teLo
      let dHi := unit64 + teHi
      let qLo : Dyad := ⟨(teLo <<< 56) / dLo, -56⟩
      let qHi : Dyad := ⟨((teHi <<< 56) + dHi - 1) / dHi, -56⟩
      let oqLo : Dyad := ⟨(unit64 <<< 56) / dHi, -56⟩
      let oqHi : Dyad := ⟨((unit64 <<< 56) + dLo - 1) / dLo, -56⟩
      let zLo' := zLo.mulLo 64 (Dyad.powLoAux 64 16 ⟨dLo, -64⟩ c)
      let zHi' := zHi.mulHi 64 (Dyad.powHiAux 64 16 ⟨dHi, -64⟩ c)
      let tree' := tree.update (fun _ => (qLo, qHi, oqLo, oqHi)) i
      buildTiltTablesGo L cnt tLo tHi eStepLo eStepHi rem (i + 1) eLoNext eHiNext zLo' zHi' tree'
    else none

/-- Build `qTree`, `ZLo`, `ZHi` for tilt `(κ, T)` on bins `v ∈ [-L, L]` (`2 * L + 1 ≤ 2048`). -/
def buildTiltTables (L : ℕ) (cnt : ℤ → ℕ) (κ T : ℚ) :
    Option (BinTree (Dyad × Dyad × Dyad × Dyad) × Dyad × Dyad) :=
  if 2 * L + 1 ≤ 2048 then
    let eStartLo := dyadToU64Lo (expLoQ (-κ))
    let eStartHi := dyadToU64Hi (expHiQ (-κ))
    let eStepLo := dyadToU64Lo (expLoQ (κ / (L : ℚ)))
    let eStepHi := dyadToU64Hi (expHiQ (κ / (L : ℚ)))
    let tLo := dyadToU64Lo (ratToDyadLo T)
    let tHi := dyadToU64Hi (ratToDyadHi T)
    let init := BinTree.ofFn (fun _ => (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one)) 11 0 1
    buildTiltTablesGo L cnt tLo tHi eStepLo eStepHi (2 * L + 1) 0 eStartLo eStartHi Dyad.one Dyad.one init
  else none

/-- Pure-`Nat` `unit64` single-bin `q` and `1 - q` enclosure lemma. -/
lemma tilt_entry_u64_bounds {L : ℕ} {κ T : ℝ} (hT : 0 < T) (v : ℤ)
    {tLo tHi eLo eHi : ℕ}
    (htLo : (tLo : ℝ) / (unit64 : ℝ) ≤ T) (htHi : T ≤ (tHi : ℝ) / (unit64 : ℝ))
    (heLo : (eLo : ℝ) / (unit64 : ℝ) ≤ Real.exp (κ * (v : ℝ) / (L : ℝ)))
    (heHi : Real.exp (κ * (v : ℝ) / (L : ℝ)) ≤ (eHi : ℝ) / (unit64 : ℝ)) :
    let teLo := (tLo * eLo) >>> 64
    let teHi := (tHi * eHi + unit64 - 1) >>> 64
    let dLo := unit64 + teLo
    let dHi := unit64 + teHi
    (⟨(teLo <<< 56) / dLo, -56⟩ : Dyad).val ≤ tiltedQ L κ T v ∧
    tiltedQ L κ T v ≤ (⟨((teHi <<< 56) + dHi - 1) / dHi, -56⟩ : Dyad).val ∧
    (⟨(unit64 <<< 56) / dHi, -56⟩ : Dyad).val ≤ (1 : ℝ) - tiltedQ L κ T v ∧
    (1 : ℝ) - tiltedQ L κ T v ≤ (⟨((unit64 <<< 56) + dLo - 1) / dLo, -56⟩ : Dyad).val ∧
    (⟨dLo, -64⟩ : Dyad).val ≤ 1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ)) ∧
    1 + T * Real.exp (κ * (v : ℝ) / (L : ℝ)) ≤ (⟨dHi, -64⟩ : Dyad).val := by
  intro teLo teHi dLo dHi
  have hu_pos : (0 : ℝ) < (unit64 : ℝ) := by unfold unit64; positivity
  have hu_eq : (unit64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by unfold unit64; norm_num
  have h56_pos : (0 : ℝ) < (2 : ℝ) ^ (56 : ℕ) := by positivity
  set x : ℝ := T * Real.exp (κ * (v : ℝ) / (L : ℝ))
  have hx_pos : 0 < x := by positivity
  have hteLo : (teLo : ℝ) / (unit64 : ℝ) ≤ x := by
    have h1 : ((tLo * eLo / 2 ^ 64 : ℕ) : ℝ) * (unit64 : ℝ) ≤ (tLo : ℝ) * (eLo : ℝ) := by
      rw [hu_eq]; exact_mod_cast Nat.div_mul_le_self (tLo * eLo) (2 ^ 64)
    have h2 : (teLo : ℝ) / (unit64 : ℝ) ≤ ((tLo : ℝ) / (unit64 : ℝ)) * ((eLo : ℝ) / (unit64 : ℝ)) := by
      dsimp only [teLo]; rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm, div_le_div_iff₀ hu_pos (by positivity)]
      nlinarith
    exact h2.trans (mul_le_mul htLo heLo (by positivity) hT.le)
  have hteHi : x ≤ (teHi : ℝ) / (unit64 : ℝ) := by
    have hceil : tHi * eHi ≤ (tHi * eHi + unit64 - 1) / 2 ^ 64 * 2 ^ 64 := by
      have hpos : 0 < 2 ^ 64 := by positivity
      have h1 := Nat.div_add_mod (tHi * eHi + unit64 - 1) (2 ^ 64)
      have h2 := Nat.mod_lt (tHi * eHi + unit64 - 1) hpos
      have huN : unit64 = 2 ^ 64 := rfl
      rw [mul_comm] at h1; omega
    have h1 : (tHi : ℝ) * (eHi : ℝ) ≤ (teHi : ℝ) * (unit64 : ℝ) := by
      dsimp only [teHi]; rw [Nat.shiftRight_eq_div_pow, hu_eq]; exact_mod_cast hceil
    have h2 : ((tHi : ℝ) / (unit64 : ℝ)) * ((eHi : ℝ) / (unit64 : ℝ)) ≤ (teHi : ℝ) / (unit64 : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hu_pos]; nlinarith
    exact (mul_le_mul htHi heHi (Real.exp_pos _).le (by positivity)).trans h2
  have hdLo_pos : (0 : ℝ) < (dLo : ℝ) := by dsimp only [dLo]; unfold unit64; positivity
  have hdHi_pos : (0 : ℝ) < (dHi : ℝ) := by dsimp only [dHi]; unfold unit64; positivity
  have hdiv_lo : ∀ (a b : ℕ), 0 < b → (⟨(a <<< 56) / b, -56⟩ : Dyad).val ≤ (a : ℝ) / (b : ℝ) := by
    intro a b hb
    unfold Dyad.val
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have h1 : (((a * 2 ^ 56) / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) * (2 : ℝ) ^ (56 : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (a * 2 ^ 56) b
    rw [Nat.shiftLeft_eq, show (2 : ℝ) ^ (-56 : ℤ) = ((2 : ℝ) ^ (56 : ℕ))⁻¹ by norm_num,
        ← div_eq_mul_inv, div_le_div_iff₀ h56_pos hbR]
    exact h1
  have hdiv_hi : ∀ (a b : ℕ), 0 < b → (a : ℝ) / (b : ℝ) ≤ (⟨((a <<< 56) + b - 1) / b, -56⟩ : Dyad).val := by
    intro a b hb
    unfold Dyad.val
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hceil : a * 2 ^ 56 ≤ (a * 2 ^ 56 + b - 1) / b * b := by
      have h1 := Nat.div_add_mod (a * 2 ^ 56 + b - 1) b
      have h2 := Nat.mod_lt (a * 2 ^ 56 + b - 1) hb
      rw [mul_comm] at h1; omega
    have h1 : (a : ℝ) * (2 : ℝ) ^ (56 : ℕ) ≤ (((a * 2 ^ 56 + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by
      exact_mod_cast hceil
    rw [Nat.shiftLeft_eq, show (2 : ℝ) ^ (-56 : ℤ) = ((2 : ℝ) ^ (56 : ℕ))⁻¹ by norm_num,
        ← div_eq_mul_inv, div_le_div_iff₀ hbR h56_pos]
    exact h1
  have hmono_frac : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / (1 + a) ≤ b / (1 + b) := fun {a b} ha hab => by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hdLo_val : (⟨dLo, -64⟩ : Dyad).val = 1 + (teLo : ℝ) / (unit64 : ℝ) := by
    unfold Dyad.val; dsimp only [dLo]
    rw [Nat.cast_add, show (2 : ℝ) ^ (-64 : ℤ) = (unit64 : ℝ)⁻¹ by unfold unit64; norm_num,
        ← div_eq_mul_inv, add_div, div_self hu_pos.ne']
  have hdHi_val : (⟨dHi, -64⟩ : Dyad).val = 1 + (teHi : ℝ) / (unit64 : ℝ) := by
    unfold Dyad.val; dsimp only [dHi]
    rw [Nat.cast_add, show (2 : ℝ) ^ (-64 : ℤ) = (unit64 : ℝ)⁻¹ by unfold unit64; norm_num,
        ← div_eq_mul_inv, add_div, div_self hu_pos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hdiv_lo teLo dLo (by dsimp only [dLo]; unfold unit64; positivity)
    have h2 : (teLo : ℝ) / (dLo : ℝ) = ((teLo : ℝ) / (unit64 : ℝ)) / (1 + (teLo : ℝ) / (unit64 : ℝ)) := by
      dsimp only [dLo]; rw [Nat.cast_add]; field_simp [hu_pos.ne']
    exact h1.trans (h2 ▸ hmono_frac (by positivity) hteLo)
  · have h1 := hdiv_hi teHi dHi (by dsimp only [dHi]; unfold unit64; positivity)
    have h2 : (teHi : ℝ) / (dHi : ℝ) = ((teHi : ℝ) / (unit64 : ℝ)) / (1 + (teHi : ℝ) / (unit64 : ℝ)) := by
      dsimp only [dHi]; rw [Nat.cast_add]; field_simp [hu_pos.ne']
    exact (hmono_frac hx_pos.le hteHi).trans (h2 ▸ h1)
  · rw [one_sub_tiltedQ L κ T v hT]
    have h1 := hdiv_lo unit64 dHi (by dsimp only [dHi]; unfold unit64; positivity)
    have h2 : (unit64 : ℝ) / (dHi : ℝ) = 1 / (1 + (teHi : ℝ) / (unit64 : ℝ)) := by
      dsimp only [dHi]; rw [Nat.cast_add]; field_simp [hu_pos.ne']
    exact h1.trans (h2 ▸ one_div_le_one_div_of_le (by linarith) (by linarith))
  · rw [one_sub_tiltedQ L κ T v hT]
    have h1 := hdiv_hi unit64 dLo (by dsimp only [dLo]; unfold unit64; positivity)
    have h2 : (unit64 : ℝ) / (dLo : ℝ) = 1 / (1 + (teLo : ℝ) / (unit64 : ℝ)) := by
      dsimp only [dLo]; rw [Nat.cast_add]; field_simp [hu_pos.ne']
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (h2 ▸ h1)
  · rw [hdLo_val]; linarith
  · rw [hdHi_val]; linarith

lemma buildTiltTablesGo_sound {L : ℕ} (hL : 0 < L) (cnt : ℤ → ℕ)
    {κ T : ℝ} (hT : 0 < T) {tLo tHi eStepLo eStepHi : ℕ}
    (htLo : (tLo : ℝ) / (unit64 : ℝ) ≤ T) (htHi : T ≤ (tHi : ℝ) / (unit64 : ℝ))
    (heStepLo : (eStepLo : ℝ) / (unit64 : ℝ) ≤ Real.exp (κ / (L : ℝ)))
    (heStepHi : Real.exp (κ / (L : ℝ)) ≤ (eStepHi : ℝ) / (unit64 : ℝ))
    (h2048 : 2 * L + 1 ≤ 2048) :
    ∀ (rem i eLo eHi : ℕ) (zLoA zHiA : Dyad)
      (trA trOut : BinTree (Dyad × Dyad × Dyad × Dyad)) (zLoOut zHiOut : Dyad),
      i + rem ≤ 2 * L + 1 →
      BinTree.Full 11 trA →
      (eLo : ℝ) / (unit64 : ℝ) ≤ Real.exp (κ * (((i : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) →
      Real.exp (κ * (((i : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ (eHi : ℝ) / (unit64 : ℝ) →
      (∀ j < 2 ^ 11, i ≤ j → trA.get j = (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one)) →
      (∀ j < i,
        let v : ℤ := (j : ℤ) - (L : ℤ)
        let e := trA.get j
        e.1.val ≤ tiltedQ L κ T v ∧
        tiltedQ L κ T v ≤ e.2.1.val ∧
        e.2.2.1.val ≤ 1 - tiltedQ L κ T v ∧
        1 - tiltedQ L κ T v ≤ e.2.2.2.val) →
      buildTiltTablesGo L cnt tLo tHi eStepLo eStepHi rem i eLo eHi zLoA zHiA trA = some (trOut, zLoOut, zHiOut) →
      (∀ j < i + rem,
        let v : ℤ := (j : ℤ) - (L : ℤ)
        let e := trOut.get j
        e.1.val ≤ tiltedQ L κ T v ∧
        tiltedQ L κ T v ≤ e.2.1.val ∧
        e.2.2.1.val ≤ 1 - tiltedQ L κ T v ∧
        1 - tiltedQ L κ T v ≤ e.2.2.2.val) ∧
      zLoOut.val ≤ zLoA.val * (∏ j ∈ Finset.range rem,
        (1 + T * Real.exp (κ * ((((i + j : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + j : ℕ) - (L : ℤ)))) ∧
      zHiA.val * (∏ j ∈ Finset.range rem,
        (1 + T * Real.exp (κ * ((((i + j : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + j : ℕ) - (L : ℤ)))) ≤ zHiOut.val
  | 0, i, _, _, zLoA, zHiA, trA, trOut, zLoOut, zHiOut, _, _, _, _, _, hprev, hres => by
    simp only [buildTiltTablesGo, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact ⟨hprev, by simp, by simp⟩
  | rem + 1, i, eLo, eHi, zLoA, zHiA, trA, trOut, zLoOut, zHiOut, hbound, hfull, heL, heH, hdef, hprev, hres => by
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hu_pos : (0 : ℝ) < (unit64 : ℝ) := by unfold unit64; positivity
    have hu_eq : (unit64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) := by unfold unit64; norm_num
    have hstep_exp : Real.exp (κ * ((((i + 1 : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) =
        Real.exp (κ * (((i : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) * Real.exp (κ / (L : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; field_simp [hLR.ne']; ring
    set eLoNext := (eLo * eStepLo) >>> 64
    set eHiNext := (eHi * eStepHi + unit64 - 1) >>> 64
    have heL' : (eLoNext : ℝ) / (unit64 : ℝ) ≤ Real.exp (κ * ((((i + 1 : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
      rw [hstep_exp]
      have h1 : ((eLo * eStepLo / 2 ^ 64 : ℕ) : ℝ) * (unit64 : ℝ) ≤ (eLo : ℝ) * (eStepLo : ℝ) := by
        rw [hu_eq]; exact_mod_cast Nat.div_mul_le_self (eLo * eStepLo) (2 ^ 64)
      have h2 : (eLoNext : ℝ) / (unit64 : ℝ) ≤ ((eLo : ℝ) / (unit64 : ℝ)) * ((eStepLo : ℝ) / (unit64 : ℝ)) := by
        dsimp only [eLoNext]; rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm, div_le_div_iff₀ hu_pos (by positivity)]
        nlinarith
      exact h2.trans (mul_le_mul heL heStepLo (by positivity) (Real.exp_pos _).le)
    have heH' : Real.exp (κ * ((((i + 1 : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ (eHiNext : ℝ) / (unit64 : ℝ) := by
      rw [hstep_exp]
      have hceil : eHi * eStepHi ≤ (eHi * eStepHi + unit64 - 1) / 2 ^ 64 * 2 ^ 64 := by
        have hpos : 0 < 2 ^ 64 := by positivity
        have h1 := Nat.div_add_mod (eHi * eStepHi + unit64 - 1) (2 ^ 64)
        have h2 := Nat.mod_lt (eHi * eStepHi + unit64 - 1) hpos
        have huN : unit64 = 2 ^ 64 := rfl
        rw [mul_comm] at h1; omega
      have h1 : (eHi : ℝ) * (eStepHi : ℝ) ≤ (eHiNext : ℝ) * (unit64 : ℝ) := by
        dsimp only [eHiNext]; rw [Nat.shiftRight_eq_div_pow, hu_eq]; exact_mod_cast hceil
      have h2 : ((eHi : ℝ) / (unit64 : ℝ)) * ((eStepHi : ℝ) / (unit64 : ℝ)) ≤ (eHiNext : ℝ) / (unit64 : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hu_pos]; nlinarith
      exact (mul_le_mul heH heStepHi (Real.exp_pos _).le (by positivity)).trans h2
    have hi2048 : i < 2 ^ 11 := by omega
    unfold buildTiltTablesGo at hres
    dsimp only at hres
    by_cases hc0 : cnt ((i : ℤ) - (L : ℤ)) = 0
    · simp only [beq_iff_eq, hc0, ↓reduceIte] at hres
      have hprev' : ∀ j < i + 1,
          let v : ℤ := (j : ℤ) - (L : ℤ)
          let e := trA.get j
          e.1.val ≤ tiltedQ L κ T v ∧
          tiltedQ L κ T v ≤ e.2.1.val ∧
          e.2.2.1.val ≤ 1 - tiltedQ L κ T v ∧
          1 - tiltedQ L κ T v ≤ e.2.2.2.val := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          dsimp only
          rw [hdef j hi2048 le_rfl]
          have hq0 : 0 ≤ tiltedQ L κ T ((j : ℤ) - (L : ℤ)) := by unfold tiltedQ; positivity
          have hq1 : tiltedQ L κ T ((j : ℤ) - (L : ℤ)) ≤ 1 := by
            unfold tiltedQ; rw [div_le_one (by positivity)]; linarith
          simp only [Dyad.val_zero, Dyad.val_one]
          exact ⟨hq0, hq1, by linarith, by linarith⟩
        · exact hprev j (by omega)
      obtain ⟨hout1, hout2, hout3⟩ := buildTiltTablesGo_sound hL cnt hT htLo htHi heStepLo heStepHi h2048
        rem (i + 1) eLoNext eHiNext zLoA zHiA trA trOut zLoOut zHiOut
        (by omega) hfull heL' heH' (fun j hj1 hj2 => hdef j hj1 (by omega)) hprev' hres
      refine ⟨by simpa [show i + 1 + rem = i + (rem + 1) by omega] using hout1, ?_, ?_⟩
      · rw [Finset.prod_range_succ', Nat.add_zero, hc0, pow_zero, mul_one]
        have hshift : (∏ x ∈ Finset.range rem,
            (1 + T * Real.exp (κ * ((((i + (x + 1) : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + (x + 1) : ℕ) - (L : ℤ)))) =
            ∏ x ∈ Finset.range rem,
              (1 + T * Real.exp (κ * ((((i + 1 + x : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + 1 + x : ℕ) - (L : ℤ))) :=
          Finset.prod_congr rfl fun x _ => by rw [show i + (x + 1) = i + 1 + x by omega]
        rwa [hshift]
      · rw [Finset.prod_range_succ', Nat.add_zero, hc0, pow_zero, mul_one]
        have hshift : (∏ x ∈ Finset.range rem,
            (1 + T * Real.exp (κ * ((((i + (x + 1) : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + (x + 1) : ℕ) - (L : ℤ)))) =
            ∏ x ∈ Finset.range rem,
              (1 + T * Real.exp (κ * ((((i + 1 + x : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + 1 + x : ℕ) - (L : ℤ))) :=
          Finset.prod_congr rfl fun x _ => by rw [show i + (x + 1) = i + 1 + x by omega]
        rwa [hshift]
    · simp only [beq_iff_eq, hc0, ↓reduceIte] at hres
      split_ifs at hres with hc16
      have hent := tilt_entry_u64_bounds (L := L) hT ((i : ℤ) - (L : ℤ)) htLo htHi heL heH
      dsimp only at hent
      set teLo := (tLo * eLo) >>> 64
      set teHi := (tHi * eHi + unit64 - 1) >>> 64
      set dLo := unit64 + teLo
      set dHi := unit64 + teHi
      set entry : Dyad × Dyad × Dyad × Dyad :=
        (⟨(teLo <<< 56) / dLo, -56⟩, ⟨((teHi <<< 56) + dHi - 1) / dHi, -56⟩,
         ⟨(unit64 <<< 56) / dHi, -56⟩, ⟨((unit64 <<< 56) + dLo - 1) / dLo, -56⟩)
      have hprev' : ∀ j < i + 1,
          let v : ℤ := (j : ℤ) - (L : ℤ)
          let e := (trA.update (fun _ => entry) i).get j
          e.1.val ≤ tiltedQ L κ T v ∧
          tiltedQ L κ T v ≤ e.2.1.val ∧
          e.2.2.1.val ≤ 1 - tiltedQ L κ T v ∧
          1 - tiltedQ L κ T v ≤ e.2.2.2.val := by
        intro j hj
        have hj2048 : j < 2 ^ 11 := by omega
        dsimp only
        rw [BinTree.get_update _ hfull hi2048 hj2048]
        split_ifs with hji
        · subst hji; exact ⟨hent.1, hent.2.1, hent.2.2.1, hent.2.2.2.1⟩
        · exact hprev j (by omega)
      have hdef' : ∀ j < 2 ^ 11, i + 1 ≤ j →
          (trA.update (fun _ => entry) i).get j = (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one) := by
        intro j hj1 hj2
        rw [BinTree.get_update _ hfull hi2048 hj1, ite_eq_right_iff.mpr (fun h => by omega)]
        exact hdef j hj1 (by omega)
      set baseLo : Dyad := ⟨dLo, -64⟩
      set baseHi : Dyad := ⟨dHi, -64⟩
      set powLo := Dyad.powLoAux 64 16 baseLo (cnt ((i : ℤ) - (L : ℤ)))
      set powHi := Dyad.powHiAux 64 16 baseHi (cnt ((i : ℤ) - (L : ℤ)))
      set zLoNext := zLoA.mulLo 64 powLo
      set zHiNext := zHiA.mulHi 64 powHi
      obtain ⟨hout1, hout2, hout3⟩ := buildTiltTablesGo_sound hL cnt hT htLo htHi heStepLo heStepHi h2048
        rem (i + 1) eLoNext eHiNext zLoNext zHiNext (trA.update (fun _ => entry) i)
        trOut zLoOut zHiOut (by omega) (BinTree.full_update _ i hfull) heL' heH' hdef' hprev' hres
      refine ⟨by simpa [show i + 1 + rem = i + (rem + 1) by omega] using hout1, ?_, ?_⟩
      · set P : ℝ := ∏ x ∈ Finset.range rem,
          (1 + T * Real.exp (κ * ((((i + 1 + x : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + 1 + x : ℕ) - (L : ℤ)))
        set fac : ℝ := (1 + T * Real.exp (κ * (((i : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i : ℤ) - (L : ℤ)))
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
        have hpowL : powLo.val ≤ fac :=
          (Dyad.val_powLoAux_le 64 16 baseLo (cnt ((i : ℤ) - (L : ℤ))) hc16).trans
            (pow_le_pow_left₀ baseLo.val_nonneg hent.2.2.2.2.1 _)
        have hzL : zLoNext.val ≤ zLoA.val * fac :=
          (Dyad.val_mulLo_le 64 zLoA powLo).trans (mul_le_mul_of_nonneg_left hpowL zLoA.val_nonneg)
        rw [Finset.prod_range_succ']
        have hshift : (∏ x ∈ Finset.range rem,
            (1 + T * Real.exp (κ * ((((i + (x + 1) : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + (x + 1) : ℕ) - (L : ℤ)))) = P :=
          Finset.prod_congr rfl fun x _ => by rw [show i + (x + 1) = i + 1 + x by omega]
        rw [hshift, Nat.add_zero]
        exact hout2.trans ((mul_le_mul_of_nonneg_right hzL hP_nn).trans_eq (by ring))
      · set P : ℝ := ∏ x ∈ Finset.range rem,
          (1 + T * Real.exp (κ * ((((i + 1 + x : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + 1 + x : ℕ) - (L : ℤ)))
        set fac : ℝ := (1 + T * Real.exp (κ * (((i : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i : ℤ) - (L : ℤ)))
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
        have hpowH : fac ≤ powHi.val :=
          (pow_le_pow_left₀ (by positivity) hent.2.2.2.2.2 _).trans
            (Dyad.val_le_powHiAux 64 16 baseHi (cnt ((i : ℤ) - (L : ℤ))) hc16)
        have hzH : zHiA.val * fac ≤ zHiNext.val :=
          (mul_le_mul_of_nonneg_left hpowH zHiA.val_nonneg).trans (Dyad.val_le_mulHi 64 zHiA powHi)
        rw [Finset.prod_range_succ']
        have hshift : (∏ x ∈ Finset.range rem,
            (1 + T * Real.exp (κ * ((((i + (x + 1) : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((i + (x + 1) : ℕ) - (L : ℤ)))) = P :=
          Finset.prod_congr rfl fun x _ => by rw [show i + (x + 1) = i + 1 + x by omega]
        rw [hshift, Nat.add_zero]
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hzH hP_nn).trans hout3)

lemma buildTiltTables_sound {n L : ℕ} [NeZero n] {m : ZMod n → ℤ} {cnt : ℤ → ℕ}
    (hcnt : ∀ v, binCount n m v = cnt v) (hL : 0 < L)
    {κ T : ℚ} (hT : 0 < T)
    (hexpOk : expHiQOk (-κ) = true ∧ expHiQOk (κ / (L : ℚ)) = true)
    {tree : BinTree (Dyad × Dyad × Dyad × Dyad)} {zLo zHi : Dyad}
    (hb : buildTiltTables L cnt κ T = some (tree, zLo, zHi)) :
    (∀ v : ℤ, -(L : ℤ) ≤ v → v ≤ (L : ℤ) →
      let e := tree.get (v + (L : ℤ)).toNat
      e.1.val ≤ tiltedQ L (κ : ℝ) (T : ℝ) v ∧
      tiltedQ L (κ : ℝ) (T : ℝ) v ≤ e.2.1.val ∧
      e.2.2.1.val ≤ 1 - tiltedQ L (κ : ℝ) (T : ℝ) v ∧
      1 - tiltedQ L (κ : ℝ) (T : ℝ) v ≤ e.2.2.2.val) ∧
    zLo.val ≤ (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) ∧
    (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) ≤ zHi.val := by
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold buildTiltTables at hb
  dsimp only at hb
  split_ifs at hb with h2048
  have htLo : (dyadToU64Lo (ratToDyadLo T) : ℝ) / (unit64 : ℝ) ≤ (T : ℝ) :=
    (dyadToU64Lo_le _).trans (by have := ratToDyadLo_le T; rwa [max_eq_right hTR.le] at this)
  have htHi : (T : ℝ) ≤ (dyadToU64Hi (ratToDyadHi T) : ℝ) / (unit64 : ℝ) :=
    (le_ratToDyadHi T hT.le).trans (le_dyadToU64Hi _)
  have heStepLo : (dyadToU64Lo (expLoQ (κ / (L : ℚ))) : ℝ) / (unit64 : ℝ) ≤ Real.exp ((κ : ℝ) / (L : ℝ)) :=
    (dyadToU64Lo_le _).trans (by simpa using expLoQ_le (κ / (L : ℚ)))
  have heStepHi : Real.exp ((κ : ℝ) / (L : ℝ)) ≤ (dyadToU64Hi (expHiQ (κ / (L : ℚ))) : ℝ) / (unit64 : ℝ) :=
    (by simpa using expHiQ_sound hexpOk.2 : Real.exp ((κ : ℝ) / (L : ℝ)) ≤ _).trans (le_dyadToU64Hi _)
  have h0_exp : (κ : ℝ) * (((0 : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ) = -(κ : ℝ) := by
    push_cast; field_simp [hLR.ne']; ring
  have he0L : (dyadToU64Lo (expLoQ (-κ)) : ℝ) / (unit64 : ℝ) ≤ Real.exp ((κ : ℝ) * (((0 : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) :=
    (dyadToU64Lo_le _).trans (by rw [h0_exp]; simpa using expLoQ_le (-κ))
  have he0H : Real.exp ((κ : ℝ) * (((0 : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ (dyadToU64Hi (expHiQ (-κ)) : ℝ) / (unit64 : ℝ) :=
    (by rw [h0_exp]; simpa using expHiQ_sound hexpOk.1 : Real.exp _ ≤ _).trans (le_dyadToU64Hi _)
  have hdef0 : ∀ j < 2 ^ 11, 0 ≤ j →
      (BinTree.ofFn (fun _ => (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one)) 11 0 1).get j =
        (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one) := fun j _ _ => by
    rw [BinTree.get_ofFn]
  obtain ⟨h1, h2, h3⟩ := buildTiltTablesGo_sound hL cnt hTR htLo htHi heStepLo heStepHi h2048
    (2 * L + 1) 0 (dyadToU64Lo (expLoQ (-κ))) (dyadToU64Hi (expHiQ (-κ))) Dyad.one Dyad.one _ tree zLo zHi
    (by omega) (BinTree.full_ofFn _ 11 0 1) he0L he0H hdef0 (fun _ hj => by omega) hb
  have hprod_eq : (∏ j ∈ Finset.range (2 * L + 1),
      (1 + (T : ℝ) * Real.exp ((κ : ℝ) * ((((0 + j : ℕ) : ℤ) - (L : ℤ) : ℤ) : ℝ) / (L : ℝ))) ^ (cnt ((0 + j : ℕ) - (L : ℤ)))) =
      ∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v) := by
    refine Finset.prod_nbij (fun j : ℕ => (j : ℤ) - (L : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_Icc] at hv
      exact ⟨(v + (L : ℤ)).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro j _; simp only [Nat.zero_add, hcnt]
  have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
  rw [hprod_eq, hone, one_mul] at h2 h3
  refine ⟨fun v hv1 hv2 => ?_, h2, h3⟩
  have hj := h1 (v + (L : ℤ)).toNat (by omega)
  have hveq : (((v + (L : ℤ)).toNat : ℤ) - (L : ℤ)) = v := by omega
  simpa only [hveq] using hj

/-- Decompose `expectSingle n w (fun S => g (quantSum m S))` by integer values `k ∈ [-wL, wL]`. -/
lemma expectSingle_quantSum_eq {n w L : ℕ} [NeZero n] {m : ZMod n → ℤ}
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) (g : ℤ → ℝ) :
    expectSingle n w (fun S => g (quantSum m S)) =
      ∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
        probSingle n w (fun S => quantSum m S = k) * g k := by
  have hmaps : ∀ S ∈ R_w n w, quantSum m S ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) := by
    intro S hS
    simp only [R_w, Finset.mem_powersetCard] at hS
    simp only [Finset.mem_Icc, quantSum]
    have hlo : ∑ _j ∈ S, (-(L : ℤ)) ≤ ∑ j ∈ S, m j :=
      Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hm j)).1
    have hhi : ∑ j ∈ S, m j ≤ ∑ _j ∈ S, (L : ℤ) :=
      Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hm j)).2
    simp only [Finset.sum_const, nsmul_eq_mul, hS.2] at hlo hhi
    have hmul : ((w * L : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) := Nat.cast_mul w L
    rw [hmul]
    exact ⟨by linarith, by linarith⟩
  unfold probSingle expectSingle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∑ S ∈ (R_w n w).filter (fun S => quantSum m S = k), g (quantSum m S) =
      (∑ S ∈ R_w n w, if quantSum m S = k then (1 : ℝ) else 0) * g k := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs with h <;> simp [h]
  rw [h1, mul_div_right_comm]

/-- A single slice `[s0, s0 + len)` for a lower Abel expectation query. -/
structure AbelSliceLo where
  s0 : ℕ
  len : ℕ
  θ1LoA : ℚ
  θ2HiA : ℚ
  valLoA : Dyad
  θ1LoB : ℚ
  θ2HiB : ℚ
  valLoB : Dyad
  deriving Repr

/-- Lower survival query at radius `r`, smoothing width `δ`, certifying `targetFL ≤ Pr[|û(f)| ≥ r]`. -/
structure AbelQueryLo where
  r : ℚ
  δ : ℚ
  maxArcHi : ℚ       -- witness `Real.arccos (r / (r + δ)) ≤ maxArcHi`
  targetFL : Dyad
  slices : List AbelSliceLo
  deriving Repr

/-- Lower-bound slice accumulator (checks disjoint ordered slices inside `[0, kLen)`). -/
def checkAbelSlicesLoGo (rowLo : ℕ) (k0Base : ℤ) (kLen w L : ℕ) (κ r δ δc : ℚ) :
    List AbelSliceLo → ℕ → Dyad → Option Dyad
  | [], _, acc => some acc
  | sl :: rest, prevEnd, acc =>
    if prevEnd ≤ sl.s0 ∧ 0 < sl.len ∧ sl.s0 + sl.len ≤ kLen then
      let kLo : ℤ := k0Base + (sl.s0 : ℤ)
      let kHi : ℤ := k0Base + ((sl.s0 + sl.len - 1 : ℕ) : ℤ)
      let yA : ℚ := (kLo : ℚ) / (L : ℚ)
      let yB : ℚ := (kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc
      let okA := checkAbelPtLo (r + δ) δ yA sl.θ1LoA sl.θ2HiA sl.valLoA
      let okB := checkAbelPtLo (r + δ) δ yB sl.θ1LoB sl.θ2HiB sl.valLoB
      if okA && okB then
        let envLo := if sl.valLoA.le sl.valLoB then sl.valLoA else sl.valLoB
        let expLo := expLoQ (-κ * (kHi : ℚ) / (L : ℚ))
        let wtLo := envLo.mulLo 64 expLo
        let sSum := sliceSum86 rowLo sl.s0 sl.len
        let term := wtLo.mulLo 64 (Dyad.ofNat sSum)
        checkAbelSlicesLoGo rowLo k0Base kLen w L κ r δ δc rest (sl.s0 + sl.len) (acc.addLo 64 term)
      else none
    else none

/-- Check one lower Abel query against extracted `rowLo` and prefactor `cLo`. -/
def checkAbelQueryLo (n w L : ℕ) (δc κ : ℚ) (rowLo : ℕ) (k0Base : ℤ) (kLen : ℕ) (cLo : Dyad)
    (q : AbelQueryLo) : Bool :=
  if decide (0 < q.r) && decide (0 < q.δ) && checkArccosHi (q.r / (q.r + q.δ)) q.maxArcHi then
    let abelMaxHi := ratToDyadHi (2 * (q.r + q.δ) / q.δ * q.maxArcHi)
    let denHi := Dyad.one.addHi 64 ((Dyad.ofNat 2).mulHi 64 abelMaxHi |>.divHi 64 (Dyad.ofNat n))
    match checkAbelSlicesLoGo rowLo k0Base kLen w L κ q.r q.δ δc q.slices 0 Dyad.zero with
    | none => false
    | some sumLo =>
      let numLo := (cLo.mulLo 64 sumLo).divLo 64 (Dyad.ofNat unit40)
      q.targetFL.le (numLo.divLo 64 denHi)
  else false

/-- Per-tilt lower certificate: runs `plan.evalLo` ONCE and checks all assigned `queries`. -/
structure TiltLoCert where
  cosCert : CosBinCert
  w : ℕ
  κ : ℚ
  T : ℚ
  slope : ℤ
  plan : MergePlan
  queries : List AbelQueryLo
  deriving Repr

def verifyTiltLo (cert : TiltLoCert) : Bool :=
  let n := cert.cosCert.n; let L := cert.cosCert.L; let w := cert.w
  if decide (0 < n) && decide (0 < L) && decide (w ≤ n) && decide (w < 2 ^ 16) &&
     decide (0 ≤ cert.κ) && decide (0 < cert.T) &&
     expHiQOk (-cert.κ) && expHiQOk (cert.κ / (L : ℚ)) &&
     decide (2 * L + 1 ≤ 2048) && (cert.plan.slope == cert.slope) then
    let cntFn := cert.cosCert.toCountFn cert.cosCert.toCountTree
    if MergePlan.checkBins L cntFn cert.plan.bins then
      match buildTiltTables L cntFn cert.κ cert.T with
      | none => false
      | some (qTree, zLo, _) =>
        let qFn : ℤ → Dyad × Dyad × Dyad × Dyad := fun v => qTree.get (v + (L : ℤ)).toNat
        match cert.plan.evalLo qFn with
        | none => false
        | some wLo =>
          let rowLo := extractRow2D wLo w
          let k0Base : ℤ := wLo.k0 + (w : ℤ) * cert.slope
          let tInvLo := Dyad.divLo 64 Dyad.one (ratToDyadHi cert.T)
          let cLo := ((Dyad.powLoAux 64 16 tInvLo w).mulLo 64 zLo).divLo 64 (Dyad.ofNat (combIter n w))
          cert.queries.all (checkAbelQueryLo n w L cert.cosCert.δc cert.κ rowLo k0Base wLo.kLen cLo)
    else false
  else false

/-- A single contiguous slice `[s0, s0 + len)` for an upper Abel expectation query. -/
structure AbelSliceHi where
  s0 : ℕ
  len : ℕ
  isPeak : Bool
  θ1Hi : ℚ
  θ2Lo : ℚ
  valHi : Dyad
  deriving Repr

/-- Upper survival query at radius `r`, smoothing width `δ`, certifying `Pr[|û(f)| ≥ r] ≤ targetFH`. -/
structure AbelQueryHi where
  r : ℚ
  δ : ℚ
  maxArcHi : ℚ       -- witness `Real.arccos ((r - δ) / r) ≤ maxArcHi`
  targetFH : Dyad
  dkMin : ℕ
  slices : List AbelSliceHi
  deriving Repr

/-- Upper-bound contiguous slice accumulator covering `[dkMin, kLen)`. -/
def checkAbelSlicesHiGo (rowHi : ℕ) (k0Base : ℤ) (kLen w L : ℕ) (κ r δ δc : ℚ) (abelMaxHi : Dyad) :
    List AbelSliceHi → ℕ → Dyad → Option Dyad
  | [], cur, acc => if cur == kLen then some acc else none
  | sl :: rest, cur, acc =>
    if sl.s0 == cur && decide (0 < sl.len) && decide (sl.s0 + sl.len ≤ kLen) then
      let kLo : ℤ := k0Base + (sl.s0 : ℤ)
      let kHi : ℤ := k0Base + ((sl.s0 + sl.len - 1 : ℕ) : ℤ)
      let yA : ℚ := (kLo : ℚ) / (L : ℚ)
      let yB : ℚ := (kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc
      let envOk : Bool :=
        if sl.isPeak then abelMaxHi.le sl.valHi
        else if yB ≤ r then checkAbelPtHi r δ yB sl.θ1Hi sl.θ2Lo sl.valHi
        else decide (r ≤ yA) && checkAbelPtHi r δ yA sl.θ1Hi sl.θ2Lo sl.valHi
      let expArg : ℚ := -κ * (kLo : ℚ) / (L : ℚ)
      if envOk && expHiQOk expArg then
        let wtHi := sl.valHi.mulHi 64 (expHiQ expArg)
        let sSum := sliceSum86 rowHi sl.s0 sl.len
        let term := wtHi.mulHi 64 (Dyad.ofNat sSum)
        checkAbelSlicesHiGo rowHi k0Base kLen w L κ r δ δc abelMaxHi rest (sl.s0 + sl.len) (acc.addHi 64 term)
      else none
    else none

/-- Check one upper Abel query against extracted `rowHi`, `edrop`, and prefactor `cHi`. -/
def checkAbelQueryHi (n w L : ℕ) (δc κ : ℚ) (rowHi edrop : ℕ) (k0Base : ℤ) (kLen : ℕ) (cHi : Dyad)
    (q : AbelQueryHi) : Bool :=
  if decide (0 < q.δ) && decide (q.δ < q.r) && decide (q.dkMin ≤ kLen) &&
     checkArccosHi ((q.r - q.δ) / q.r) q.maxArcHi then
    let dkMinOk : Bool :=
      q.dkMin == 0 ||
      decide (((k0Base + (q.dkMin : ℤ) - 1 : ℤ) : ℚ) / (L : ℚ) + (w : ℚ) * δc ≤ q.r - q.δ)
    let abelMaxHi := ratToDyadHi (2 * q.r / q.δ * q.maxArcHi)
    let dropArg : ℚ := -κ * (q.r - q.δ - (w : ℚ) * δc)
    let denSub := ((Dyad.ofNat 2).mulHi 64 abelMaxHi).divHi 64 (Dyad.ofNat n)
    let denLo := Dyad.one.subLo denSub
    if dkMinOk && expHiQOk dropArg && decide (0 < denLo.m) then
      match checkAbelSlicesHiGo rowHi k0Base kLen w L κ q.r q.δ δc abelMaxHi q.slices q.dkMin Dyad.zero with
      | none => false
      | some sumHi =>
        let dropTerm := (abelMaxHi.mulHi 64 (expHiQ dropArg)).mulHi 64 (Dyad.ofNat edrop)
        let totalNum := (cHi.mulHi 64 (sumHi.addHi 64 dropTerm)).divHi 64 (Dyad.ofNat unit40)
        (totalNum.divHi 64 denLo).le q.targetFH
    else false
  else false

/-- Per-tilt upper certificate: runs `plan.evalHi` ONCE and checks all assigned `queries`. -/
structure TiltHiCert where
  cosCert : CosBinCert
  w : ℕ
  κ : ℚ
  T : ℚ
  slope : ℤ
  plan : MergePlan
  queries : List AbelQueryHi
  deriving Repr

def verifyTiltHi (cert : TiltHiCert) : Bool :=
  let n := cert.cosCert.n; let L := cert.cosCert.L; let w := cert.w
  if decide (0 < n) && decide (0 < L) && decide (w ≤ n) && decide (w < 2 ^ 16) &&
     decide (0 ≤ cert.κ) && decide (0 < cert.T) && decide (0 < (ratToDyadLo cert.T).m) &&
     expHiQOk (-cert.κ) && expHiQOk (cert.κ / (L : ℚ)) &&
     decide (2 * L + 1 ≤ 2048) && (cert.plan.slope == cert.slope) then
    let cntFn := cert.cosCert.toCountFn cert.cosCert.toCountTree
    if MergePlan.checkBins L cntFn cert.plan.bins then
      match buildTiltTables L cntFn cert.κ cert.T with
      | none => false
      | some (qTree, _, zHi) =>
        let qFn : ℤ → Dyad × Dyad × Dyad × Dyad := fun v => qTree.get (v + (L : ℤ)).toNat
        match cert.plan.evalHi qFn with
        | none => false
        | some uHi =>
          let rowHi := extractRow2D uHi.w w
          let k0Base : ℤ := uHi.w.k0 + (w : ℤ) * cert.slope
          let tInvHi := Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)
          let cHi := ((Dyad.powHiAux 64 16 tInvHi w).mulHi 64 zHi).divHi 64 (Dyad.ofNat (combIter n w))
          cert.queries.all (checkAbelQueryHi n w L cert.cosCert.δc cert.κ rowHi uHi.edrop k0Base uHi.w.kLen cHi)
    else false
  else false

/-! ### Soundness of `verifyTiltLo` and `verifyTiltHi` -/

lemma unimodalEnvLo_interval_ge {Φ : ℝ → ℝ} {r ε a b y : ℝ}
    (hinc : ∀ x₁ x₂, x₁ ≤ x₂ → x₂ ≤ r → Φ x₁ ≤ Φ x₂)
    (hdec : ∀ x₁ x₂, r ≤ x₁ → x₁ ≤ x₂ → Φ x₂ ≤ Φ x₁)
    (hε : 0 ≤ ε) (hy1 : a ≤ y) (hy2 : y ≤ b) :
    min (Φ a) (Φ (b + ε)) ≤ unimodalEnvLo Φ ε y := by
  unfold unimodalEnvLo
  have hpt : ∀ x, a ≤ x → x ≤ b + ε → min (Φ a) (Φ (b + ε)) ≤ Φ x := fun x hx1 hx2 => by
    rcases le_or_gt x r with hxr | hrx
    · exact (min_le_left _ _).trans (hinc a x hx1 hxr)
    · exact (min_le_right _ _).trans (hdec x (b + ε) hrx.le hx2)
  exact le_min (hpt y hy1 (by linarith)) (hpt (y + ε) (by linarith) (by linarith))

lemma unimodalEnvHi_interval_le {Φ : ℝ → ℝ} {r M ε a b y : ℝ}
    (hinc : ∀ x₁ x₂, x₁ ≤ x₂ → x₂ ≤ r → Φ x₁ ≤ Φ x₂)
    (hdec : ∀ x₁ x₂, r ≤ x₁ → x₁ ≤ x₂ → Φ x₂ ≤ Φ x₁)
    (hmax : ∀ z, Φ z ≤ M) (hM_eq : Φ r = M) (hε : 0 ≤ ε) (hy1 : a ≤ y) (hy2 : y ≤ b) :
    unimodalEnvHi Φ r M ε y ≤ M ∧
    (b + ε ≤ r → unimodalEnvHi Φ r M ε y ≤ Φ (b + ε)) ∧
    (r ≤ a → unimodalEnvHi Φ r M ε y ≤ Φ a) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold unimodalEnvHi; split_ifs; exact le_rfl; exact max_le (hmax _) (hmax _)
  · intro hbr
    unfold unimodalEnvHi; split_ifs with hpeak
    · have hbe : b + ε = r := le_antisymm hbr (by linarith [hpeak.2])
      rw [hbe, hM_eq]
    · exact max_le (hinc y (b + ε) (by linarith) hbr) (hinc (y + ε) (b + ε) (by linarith) hbr)
  · intro hra
    unfold unimodalEnvHi; split_ifs with hpeak
    · have har : a = r := le_antisymm (by linarith [hpeak.1]) hra
      rw [har, hM_eq]
    · exact max_le (hdec a y hra hy1) (hdec a (y + ε) hra (by linarith))

/-- Helper: `sliceSum86 (extractRow2D w targetA) s0 len` equals the sum of `cell2D w targetA` over
`dk ∈ [s0, s0 + len)` whenever `sumDigits2D w < base86 - 1` and `s0 + len ≤ w.kLen`. -/
lemma sliceSum86_extractRow2D {w : Win2D} (hw : Valid2D w) (hsum_lt : sumDigits2D w < base86 - 1)
    {targetA s0 len : ℕ} (hfit : s0 + len ≤ w.kLen) :
    sliceSum86 (extractRow2D w targetA) s0 len =
      ∑ i ∈ Finset.range len, cell2D w targetA (w.k0 + ((s0 + i : ℕ) : ℤ)) := by
  have hdig : ∀ i ∈ Finset.range len,
      digit base86 (extractRow2D w targetA) (s0 + i) = cell2D w targetA (w.k0 + ((s0 + i : ℕ) : ℤ)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [extractRow2D_digit hw]
    simp only [show s0 + i < w.kLen by omega, ↓reduceIte]
  have hlt : ∑ i ∈ Finset.range len, digit base86 (extractRow2D w targetA) (s0 + i) < base86 - 1 := by
    rw [Finset.sum_congr rfl hdig]
    by_cases ha : w.a0 ≤ targetA ∧ targetA < w.a0 + w.aLen
    · have hle : (∑ i ∈ Finset.range len, cell2D w targetA (w.k0 + ((s0 + i : ℕ) : ℤ))) ≤ sumDigits2D w := by
        rw [sumDigits2D_eq_box w hw]
        have hrow_le : ∑ dk ∈ Finset.range w.kLen, digit base86 w.val ((targetA - w.a0) * w.stride + dk) ≤
            ∑ da ∈ Finset.range w.aLen, ∑ dk ∈ Finset.range w.kLen, digit base86 w.val (da * w.stride + dk) :=
          Finset.single_le_sum (f := fun da => ∑ dk ∈ Finset.range w.kLen, digit base86 w.val (da * w.stride + dk))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by have := ha.1; have := ha.2; omega))
        refine le_trans ?_ hrow_le
        let g : ℕ → ℕ := fun i => s0 + i
        have hsub : (Finset.range len).image g ⊆ Finset.range w.kLen := by
          intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          simp only [Finset.mem_range] at hi ⊢; dsimp [g]; omega
        have heq : (∑ i ∈ Finset.range len, cell2D w targetA (w.k0 + ((s0 + i : ℕ) : ℤ))) =
            ∑ dk ∈ (Finset.range len).image g, digit base86 w.val ((targetA - w.a0) * w.stride + dk) := by
          rw [Finset.sum_image (fun x _ y _ h => by dsimp [g] at h; omega)]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          unfold cell2D
          have hc : w.a0 ≤ targetA ∧ targetA < w.a0 + w.aLen ∧
              w.k0 ≤ w.k0 + ((s0 + i : ℕ) : ℤ) ∧ w.k0 + ((s0 + i : ℕ) : ℤ) < w.k0 + (w.kLen : ℤ) := by
            have := ha.1; have := ha.2; omega
          simp only [hc, and_self, add_sub_cancel_left, Int.toNat_natCast, ↓reduceIte, g]
        rw [heq]
        exact Finset.sum_le_sum_of_subset hsub
      exact lt_of_le_of_lt hle hsum_lt
    · have h0 : ∑ i ∈ Finset.range len, cell2D w targetA (w.k0 + ((s0 + i : ℕ) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        unfold cell2D; split_ifs with hc
        · exact absurd ⟨hc.1, hc.2.1⟩ ha
        · rfl
      rw [h0]; decide
  rw [sliceSum86_eq hlt, Finset.sum_congr rfl hdig]

lemma Dyad.val_le_of_le_false {a b : Dyad} (h : a.le b = false) : b.val ≤ a.val := by
  unfold Dyad.le at h
  by_cases ha : a.m = 0
  · simp [ha] at h
  · simp only [beq_iff_eq, ha, ↓reduceIte] at h
    by_cases hb : b.m = 0
    · simp [Dyad.val, hb]; exact a.val_nonneg
    · simp only [hb, ↓reduceIte] at h
      split_ifs at h with he
      · simp only [decide_eq_false_iff_not, not_le, Nat.shiftLeft_eq] at h
        have hR : (b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat ≤ (a.m : ℝ) := by exact_mod_cast h.le
        have hexp : (2 : ℝ) ^ (b.e - a.e).toNat * (2 : ℝ) ^ a.e = (2 : ℝ) ^ b.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold Dyad.val
        calc (b.m : ℝ) * (2 : ℝ) ^ b.e
            = ((b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat) * (2 : ℝ) ^ a.e := by rw [mul_assoc, hexp]
          _ ≤ (a.m : ℝ) * (2 : ℝ) ^ a.e := mul_le_mul_of_nonneg_right hR (zpow_nonneg (by norm_num) _)
      · push Not at he
        simp only [decide_eq_false_iff_not, not_le, Nat.shiftLeft_eq] at h
        have hR : (b.m : ℝ) ≤ (a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat := by exact_mod_cast h.le
        have hexp : (2 : ℝ) ^ (a.e - b.e).toNat * (2 : ℝ) ^ b.e = (2 : ℝ) ^ a.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he.le), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold Dyad.val
        calc (b.m : ℝ) * (2 : ℝ) ^ b.e
            ≤ ((a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat) * (2 : ℝ) ^ b.e :=
              mul_le_mul_of_nonneg_right hR (zpow_nonneg (by norm_num) _)
          _ = (a.m : ℝ) * (2 : ℝ) ^ a.e := by rw [mul_assoc, hexp]

lemma checkAbelSliceLo_bound {wLo : Win2D} (hwLo : Valid2D wLo)
    (hsum_lt : sumDigits2D wLo < base86 - 1) {w L : ℕ} (hL : 0 < L)
    {slope : ℤ} {κ r δ δc : ℚ} (hκ : 0 ≤ κ) (hr : 0 < r) (hδ : 0 < δ) (hδc : 0 ≤ δc)
    {s0 len : ℕ} (_hlen : 0 < len) (hfit : s0 + len ≤ wLo.kLen)
    {envLo expLo : Dyad}
    (henv_le : envLo.val ≤ min
      (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ) (((wLo.k0 + (w : ℤ) * slope + (s0 : ℤ) : ℤ) : ℝ) / (L : ℝ)))
      (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ) (((wLo.k0 + (w : ℤ) * slope + ((s0 + len - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ))))
    (hexp_le : expLo.val ≤ Real.exp (-(κ : ℝ) * ((wLo.k0 + (w : ℤ) * slope + ((s0 + len - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ))) :
    ((envLo.mulLo 64 expLo).mulLo 64 (Dyad.ofNat (sliceSum86 (extractRow2D wLo w) s0 len))).val ≤
      ∑ dk ∈ Finset.Ico s0 (s0 + len),
        unimodalEnvLo (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
          (((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
        Real.exp (-(κ : ℝ) * ((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
        (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ) := by
  set k0Base : ℤ := wLo.k0 + (w : ℤ) * slope
  set kLo : ℤ := k0Base + (s0 : ℤ)
  set kHi : ℤ := k0Base + ((s0 + len - 1 : ℕ) : ℤ)
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hδrR : (δ : ℝ) < (r : ℝ) + (δ : ℝ) := by linarith
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hκR : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hεR : (0 : ℝ) ≤ (w : ℝ) * (δc : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hδc)
  have hsum_eq : (sliceSum86 (extractRow2D wLo w) s0 len : ℝ) =
      ∑ dk ∈ Finset.Ico s0 (s0 + len), (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ) := by
    rw [sliceSum86_extractRow2D hwLo hsum_lt hfit, Nat.cast_sum]
    refine Finset.sum_nbij (fun i => s0 + i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; dsimp only at h; omega
    · intro dk hdk; simp only [Finset.mem_coe, Finset.mem_Ico] at hdk
      exact ⟨dk - s0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro i _; rfl
  have hof : (Dyad.ofNat (sliceSum86 (extractRow2D wLo w) s0 len)).val =
      (sliceSum86 (extractRow2D wLo w) s0 len : ℝ) := by simp [Dyad.ofNat, Dyad.val]
  have ht1 : ((envLo.mulLo 64 expLo).mulLo 64 (Dyad.ofNat (sliceSum86 (extractRow2D wLo w) s0 len))).val ≤
      (envLo.mulLo 64 expLo).val * (sliceSum86 (extractRow2D wLo w) s0 len : ℝ) := by
    rw [← hof]; exact Dyad.val_mulLo_le 64 (envLo.mulLo 64 expLo) (Dyad.ofNat (sliceSum86 (extractRow2D wLo w) s0 len))
  rw [hsum_eq, Finset.mul_sum] at ht1
  refine ht1.trans (Finset.sum_le_sum fun dk hdk => ?_)
  simp only [Finset.mem_Ico] at hdk
  have hk1 : (kLo : ℝ) / (L : ℝ) ≤ ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
    gcongr; exact_mod_cast (show kLo ≤ k0Base + (dk : ℤ) by dsimp [kLo]; omega)
  have hk2 : ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) ≤ (kHi : ℝ) / (L : ℝ) := by
    gcongr; exact_mod_cast (show k0Base + (dk : ℤ) ≤ kHi by dsimp [kHi]; omega)
  have hwt_le : (envLo.mulLo 64 expLo).val ≤
      unimodalEnvLo (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
        (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
      Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
    have h1 := Dyad.val_mulLo_le 64 envLo expLo
    have h2 := unimodalEnvLo_interval_ge
      (fun a b hab hbr => abelKernel_mono_left hδR hδrR hab hbr)
      (fun a b hra hab => abelKernel_anti_right hδR hδrR hra hab) hεR hk1 hk2
    have h3 : Real.exp (-(κ : ℝ) * (kHi : ℝ) / (L : ℝ)) ≤
        Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk_le : ((k0Base + (dk : ℤ) : ℤ) : ℝ) ≤ (kHi : ℝ) := by
        exact_mod_cast (show k0Base + (dk : ℤ) ≤ kHi by dsimp [kHi]; omega)
      have hmul : (κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) ≤ (κ : ℝ) * (kHi : ℝ) / (L : ℝ) := by gcongr
      rw [neg_mul, neg_div, neg_mul, neg_div]; exact neg_le_neg hmul
    exact h1.trans (mul_le_mul (henv_le.trans h2) (hexp_le.trans h3) expLo.val_nonneg
      ((le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)).trans h2))
  exact mul_le_mul_of_nonneg_right hwt_le (Nat.cast_nonneg _)

lemma checkAbelSlicesLoGo_sound {wLo : Win2D} (hwLo : Valid2D wLo)
    (hsum_lt : sumDigits2D wLo < base86 - 1) {w L : ℕ} (hL : 0 < L)
    {slope : ℤ} {κ r δ δc : ℚ} (hκ : 0 ≤ κ) (hr : 0 < r) (hδ : 0 < δ) (hδc : 0 ≤ δc) :
    ∀ (slices : List AbelSliceLo) (prevEnd : ℕ) (acc sumLo : Dyad),
      checkAbelSlicesLoGo (extractRow2D wLo w) (wLo.k0 + (w : ℤ) * slope) wLo.kLen w L κ r δ δc slices prevEnd acc = some sumLo →
      sumLo.val ≤ acc.val +
        ∑ dk ∈ Finset.Ico prevEnd wLo.kLen,
          let k : ℤ := wLo.k0 + (w : ℤ) * slope + (dk : ℤ)
          unimodalEnvLo (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) *
          Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ)
  | [], prevEnd, acc, sumLo, hc => by
    simp only [checkAbelSlicesLoGo, Option.some.injEq] at hc; subst hc
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun dk _ => mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (Nat.cast_nonneg _))
    have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hδrR : (δ : ℝ) < (r : ℝ) + (δ : ℝ) := by linarith
    exact le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)
  | sl :: rest, prevEnd, acc, sumLo, hc => by
    unfold checkAbelSlicesLoGo at hc
    set k0Base : ℤ := wLo.k0 + (w : ℤ) * slope
    set kLo : ℤ := k0Base + (sl.s0 : ℤ)
    set kHi : ℤ := k0Base + ((sl.s0 + sl.len - 1 : ℕ) : ℤ)
    set yA : ℚ := (kLo : ℚ) / (L : ℚ)
    set yB : ℚ := (kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc
    set okA := checkAbelPtLo (r + δ) δ yA sl.θ1LoA sl.θ2HiA sl.valLoA
    set okB := checkAbelPtLo (r + δ) δ yB sl.θ1LoB sl.θ2HiB sl.valLoB
    set envLo := if sl.valLoA.le sl.valLoB then sl.valLoA else sl.valLoB
    set expLo := expLoQ (-κ * (kHi : ℚ) / (L : ℚ))
    set wtLo := envLo.mulLo 64 expLo
    set term := wtLo.mulLo 64 (Dyad.ofNat (sliceSum86 (extractRow2D wLo w) sl.s0 sl.len))
    have hc' : (if prevEnd ≤ sl.s0 ∧ 0 < sl.len ∧ sl.s0 + sl.len ≤ wLo.kLen then
      if okA && okB then
        checkAbelSlicesLoGo (extractRow2D wLo w) k0Base wLo.kLen w L κ r δ δc rest (sl.s0 + sl.len) (acc.addLo 64 term)
      else none else none) = some sumLo := hc
    split_ifs at hc' with hrange hpts
    obtain ⟨hprev, hlen, hfit⟩ := hrange
    simp only [Bool.and_eq_true] at hpts
    have hih := checkAbelSlicesLoGo_sound hwLo hsum_lt hL hκ hr hδ hδc rest (sl.s0 + sl.len) (acc.addLo 64 term) sumLo hc'
    have hδr : δ < r + δ := by linarith
    have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hδrR : (δ : ℝ) < (r : ℝ) + (δ : ℝ) := by exact_mod_cast hδr
    have hA := checkAbelPtLo_sound hδ hδr hpts.1
    have hB := checkAbelPtLo_sound hδ hδr hpts.2
    have henv_le : envLo.val ≤ min (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ) ((kLo : ℝ) / (L : ℝ)))
        (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ) ((kHi : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ))) := by
      have hmin : envLo.val ≤ min sl.valLoA.val sl.valLoB.val := by
        dsimp only [envLo]; split_ifs with hle
        · exact le_min le_rfl (Dyad.val_le_of_le hle)
        · exact le_min (Dyad.val_le_of_le_false (Bool.eq_false_iff.mpr hle)) le_rfl
      have hcA : (((kLo : ℚ) / (L : ℚ) : ℚ) : ℝ) = (kLo : ℝ) / (L : ℝ) := by push_cast; rfl
      have hcB : (((kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc : ℚ) : ℝ) = (kHi : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) := by
        push_cast; rfl
      have hrc : ((r + δ : ℚ) : ℝ) = (r : ℝ) + (δ : ℝ) := by push_cast; rfl
      rw [hrc, hcA] at hA; rw [hrc, hcB] at hB
      exact hmin.trans (min_le_min hA hB)
    have hexp_le : expLo.val ≤ Real.exp (-(κ : ℝ) * (kHi : ℝ) / (L : ℝ)) := by
      have h1 := expLoQ_le (-κ * (kHi : ℚ) / (L : ℚ))
      have hc1 : (((-κ * (kHi : ℚ) / (L : ℚ) : ℚ) : ℝ)) = -(κ : ℝ) * (kHi : ℝ) / (L : ℝ) := by push_cast; rfl
      rw [hc1] at h1; exact h1
    have hslice_le := checkAbelSliceLo_bound hwLo hsum_lt hL hκ hr hδ hδc hlen hfit henv_le hexp_le
    let F : ℕ → ℝ := fun dk =>
      unimodalEnvLo (abelKernel ((r : ℝ) + (δ : ℝ)) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
        (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
      Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
      (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ)
    have hsub_sum : (∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len), F dk) +
        (∑ dk ∈ Finset.Ico (sl.s0 + sl.len) wLo.kLen, F dk) ≤ ∑ dk ∈ Finset.Ico prevEnd wLo.kLen, F dk := by
      rw [Finset.sum_Ico_consecutive (f := F) (by omega) hfit]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hprev le_rfl) fun dk _ _ => ?_
      exact mul_nonneg (mul_nonneg (le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)) (Real.exp_pos _).le) (Nat.cast_nonneg _)
    have hacc := Dyad.val_addLo_le 64 acc term
    set S1 : ℝ := ∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len), F dk
    set S2 : ℝ := ∑ dk ∈ Finset.Ico (sl.s0 + sl.len) wLo.kLen, F dk
    have hstep1 : (acc.addLo 64 term).val + S2 ≤ (acc.val + term.val) + S2 := add_le_add hacc (le_refl S2)
    have hstep2 : (acc.val + term.val) + S2 = acc.val + (term.val + S2) := add_assoc acc.val term.val S2
    have hstep3 : acc.val + (term.val + S2) ≤ acc.val + (S1 + S2) :=
      add_le_add (le_refl acc.val) (add_le_add hslice_le (le_refl S2))
    have hstep4 : acc.val + (S1 + S2) ≤ acc.val + ∑ dk ∈ Finset.Ico prevEnd wLo.kLen, F dk :=
      add_le_add (le_refl acc.val) hsub_sum
    exact hih.trans (hstep1.trans ((le_of_eq hstep2).trans (hstep3.trans hstep4)))

lemma checkAbelQueryLo_sound {n w L : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {m : ZMod n → ℤ} {δc κ T : ℚ} (hL : 0 < L) (hδc : 0 ≤ δc) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hq : CosQuant n f L m (δc : ℝ))
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ))
    {slope : ℤ} {wLo : Win2D}
    (hwLo : Lower2D (fun a k => tiltedProb n L m (κ : ℝ) (T : ℝ) a (k + (a : ℤ) * slope)) wLo)
    (hsum_lt : sumDigits2D wLo < base86 - 1)
    {cLo : Dyad}
    (hcLo : cLo.val ≤ (T : ℝ)⁻¹ ^ w *
      (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) /
      (n.choose w : ℝ))
    {q : AbelQueryLo}
    (hcheck : checkAbelQueryLo n w L δc κ (extractRow2D wLo w) (wLo.k0 + (w : ℤ) * slope) wLo.kLen cLo q = true) :
    q.targetFL.val ≤ probSingle n w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff n f S‖) := by
  unfold checkAbelQueryLo at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hbasic
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbasic
  obtain ⟨⟨hr, hδ⟩, harc⟩ := hbasic
  cases hs : checkAbelSlicesLoGo (extractRow2D wLo w) (wLo.k0 + (w : ℤ) * slope) wLo.kLen w L κ q.r q.δ δc q.slices 0 Dyad.zero with
  | none => simp [hs] at hcheck
  | some sumLo =>
    simp only [hs] at hcheck
    have hrR : (0 : ℝ) < (q.r : ℝ) := by exact_mod_cast hr
    have hδR : (0 : ℝ) < (q.δ : ℝ) := by exact_mod_cast hδ
    have hδrR : (q.δ : ℝ) < (q.r : ℝ) + (q.δ : ℝ) := by linarith
    have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
    have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    set C : ℝ := (T : ℝ)⁻¹ ^ w *
      (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) /
      (n.choose w : ℝ)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    -- 1. Bound `abelMax (r+δ) δ ≤ abelMaxHi.val` and `1 + 2 abelMax / n ≤ denHi.val`
    set abelMaxHi := ratToDyadHi (2 * (q.r + q.δ) / q.δ * q.maxArcHi)
    set denHi := Dyad.one.addHi 64 ((Dyad.ofNat 2).mulHi 64 abelMaxHi |>.divHi 64 (Dyad.ofNat n))
    have hmax_le : abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) ≤ abelMaxHi.val := by
      unfold abelMax
      have h1 := checkArccosHi_sound harc
      have hcast : ((q.r / (q.r + q.δ) : ℚ) : ℝ) = ((q.r : ℝ) + (q.δ : ℝ) - (q.δ : ℝ)) / ((q.r : ℝ) + (q.δ : ℝ)) := by
        push_cast; ring
      rw [hcast] at h1
      have hθ0 : 0 ≤ q.maxArcHi := by
        unfold checkArccosHi at harc; simp only [Bool.and_eq_true, decide_eq_true_eq] at harc
        exact Rat.num_nonneg.mp harc.1.1
      have h2 := le_ratToDyadHi (2 * (q.r + q.δ) / q.δ * q.maxArcHi) (by positivity)
      push_cast at h2
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have hden_le : 1 + 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ) ≤ denHi.val := by
      have h1 : 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) ≤ ((Dyad.ofNat 2).mulHi 64 abelMaxHi).val := by
        have h2 : (Dyad.ofNat 2).val = 2 := by simp [Dyad.ofNat, Dyad.val]
        exact (mul_le_mul_of_nonneg_left hmax_le (by norm_num)).trans (by rw [← h2]; exact Dyad.val_le_mulHi 64 _ _)
      have h2 : 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ) ≤
          (((Dyad.ofNat 2).mulHi 64 abelMaxHi).divHi 64 (Dyad.ofNat n)).val := by
        have hn_ne : (Dyad.ofNat n).m ≠ 0 := by simp [Dyad.ofNat, hn_pos.ne']
        have hn_val : (Dyad.ofNat n).val = (n : ℝ) := by simp [Dyad.ofNat, Dyad.val]
        exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)).trans
          (by rw [← hn_val]; exact Dyad.val_le_divHi 64 _ _ hn_ne)
      have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
      exact (by linarith : 1 + 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ) ≤
        Dyad.one.val + (((Dyad.ofNat 2).mulHi 64 abelMaxHi).divHi 64 (Dyad.ofNat n)).val).trans
        (Dyad.val_le_addHi 64 _ _)
    have hden_ne : denHi.m ≠ 0 := by
      intro h0
      have hpos : 0 < 1 + 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ) := by
        have := abelMax_pos hδR hδrR; positivity
      simp [Dyad.val, h0] at hden_le; linarith
    -- 2. Bound `numLo ≤ expectSingle ...`
    have hslice := checkAbelSlicesLoGo_sound hwLo.1 hsum_lt hL hκ hr hδ hδc q.slices 0 Dyad.zero sumLo hs
    have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
    rw [hzero, zero_add] at hslice
    have hexp_ge : C * sumLo.val / (unit40 : ℝ) ≤
        expectSingle n w (fun S =>
          unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((quantSum m S : ℝ) / (L : ℝ))) := by
      rw [expectSingle_quantSum_eq hm (fun k =>
        unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)))]
      have h1 : C * sumLo.val / (unit40 : ℝ) ≤
          ∑ dk ∈ Finset.Ico 0 wLo.kLen,
            let k : ℤ := wLo.k0 + (w : ℤ) * slope + (dk : ℤ)
            (C * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * ((cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ) / (unit40 : ℝ))) *
            unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) := by
        have hu : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
        calc C * sumLo.val / (unit40 : ℝ)
            ≤ C * (∑ dk ∈ Finset.Ico 0 wLo.kLen,
                unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ))
                  (((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
                Real.exp (-(κ : ℝ) * ((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
                (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ)) / (unit40 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hslice hC_nn) hu.le
          _ = _ := by
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun dk _ => by ring
      refine h1.trans ?_
      -- Every `dk` with `cell2D > 0` has `tiltedProb > 0` hence `k ∈ [-wL, wL]`
      have hterm_le : ∀ dk ∈ Finset.Ico 0 wLo.kLen,
          let k : ℤ := wLo.k0 + (w : ℤ) * slope + (dk : ℤ)
          (C * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * ((cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ) / (unit40 : ℝ))) *
            unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) ≤
          probSingle n w (fun S => quantSum m S = k) *
            unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) := by
        intro dk _
        dsimp only
        have hpmf := tilted_pmf_identity (w := w) hm (κ : ℝ) hTR (wLo.k0 + (w : ℤ) * slope + (dk : ℤ))
        have hcell := hwLo.2 w (wLo.k0 + (dk : ℤ))
        dsimp only at hcell
        have hkeq : wLo.k0 + (dk : ℤ) + (w : ℤ) * slope = wLo.k0 + (w : ℤ) * slope + (dk : ℤ) := by ring
        rw [hkeq] at hcell
        have hu : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
        have hdiv_cell : (cell2D wLo w (wLo.k0 + (dk : ℤ)) : ℝ) / (unit40 : ℝ) ≤
            tiltedProb n L m (κ : ℝ) (T : ℝ) w (wLo.k0 + (w : ℤ) * slope + (dk : ℤ)) :=
          (div_le_iff₀ hu).mpr (by linarith)
        have hprob_eq : probSingle n w (fun S => quantSum m S = wLo.k0 + (w : ℤ) * slope + (dk : ℤ)) =
            C * Real.exp (-(κ : ℝ) * ((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
            tiltedProb n L m (κ : ℝ) (T : ℝ) w (wLo.k0 + (w : ℤ) * slope + (dk : ℤ)) := by
          rw [hpmf]; dsimp only [C]; ring
        rw [hprob_eq]
        have henv_nn : 0 ≤ unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ))
            (((wLo.k0 + (w : ℤ) * slope + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
          unfold unimodalEnvLo; exact le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv_cell (mul_nonneg hC_nn (Real.exp_pos _).le)) henv_nn
      refine (Finset.sum_le_sum hterm_le).trans ?_
      let g : ℕ → ℤ := fun dk => wLo.k0 + (w : ℤ) * slope + (dk : ℤ)
      have hg_inj : Function.Injective g := fun x y h => by dsimp [g] at h; omega
      rw [← Finset.sum_image (f := fun k : ℤ => probSingle n w (fun S => quantSum m S = k) *
        unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)))
        (fun x _ y _ h => hg_inj h)]
      have hsub : ((Finset.Ico 0 wLo.kLen).image g) ∩ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) ⊆
          Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) := Finset.inter_subset_right
      have hzero_out : ∀ k, k ∉ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) →
          probSingle n w (fun S => quantSum m S = k) = 0 := by
        intro k hnot
        unfold probSingle expectSingle
        rw [Finset.sum_eq_zero, zero_div]
        intro S hS
        simp only [R_w, Finset.mem_powersetCard] at hS
        have hin : quantSum m S ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) := by
          simp only [Finset.mem_Icc, quantSum]
          have hlo : ∑ _j ∈ S, (-(L : ℤ)) ≤ ∑ j ∈ S, m j :=
            Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hm j)).1
          have hhi : ∑ j ∈ S, m j ≤ ∑ _j ∈ S, (L : ℤ) :=
            Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (hm j)).2
          simp only [Finset.sum_const, nsmul_eq_mul, hS.2] at hlo hhi
          have hmul : ((w * L : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) := Nat.cast_mul w L
          rw [hmul]; exact ⟨by linarith, by linarith⟩
        have hne : quantSum m S ≠ k := fun heq => hnot (heq ▸ hin)
        simp [hne]
      calc ∑ k ∈ (Finset.Ico 0 wLo.kLen).image g,
            probSingle n w (fun S => quantSum m S = k) *
            unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ))
          = ∑ k ∈ ((Finset.Ico 0 wLo.kLen).image g) ∩ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
              probSingle n w (fun S => quantSum m S = k) *
              unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_
            have hnotI : k ∉ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) :=
              fun hI => hnot (Finset.mem_inter.mpr ⟨hk, hI⟩)
            rw [hzero_out k hnotI, zero_mul]
        _ ≤ ∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
              probSingle n w (fun S => quantSum m S = k) *
              unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg ?_ ?_
            · exact expectSingle_nonneg fun _ _ => by split_ifs <;> norm_num
            · unfold unimodalEnvLo; exact le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)
    -- 3. Combine with `abel_quantized_bounds`
    have hu_ne : (Dyad.ofNat unit40).m ≠ 0 := by unfold Dyad.ofNat unit40; decide
    have hu_val : (Dyad.ofNat unit40).val = (unit40 : ℝ) := by simp [Dyad.ofNat, Dyad.val]
    have hnum_le : ((cLo.mulLo 64 sumLo).divLo 64 (Dyad.ofNat unit40)).val ≤ C * sumLo.val / (unit40 : ℝ) := by
      have h1 := Dyad.val_divLo_le 64 (cLo.mulLo 64 sumLo) (Dyad.ofNat unit40) hu_ne
      rw [hu_val] at h1
      have h2 := (Dyad.val_mulLo_le 64 cLo sumLo).trans (mul_le_mul_of_nonneg_right hcLo sumLo.val_nonneg)
      exact h1.trans (div_le_div_of_nonneg_right h2 (by unfold unit40; positivity))
    have h1add_pos : 0 < 1 + 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ) := by
      have := abelMax_pos hδR hδrR; positivity
    have hfrac : (((cLo.mulLo 64 sumLo).divLo 64 (Dyad.ofNat unit40)).divLo 64 denHi).val ≤
        expectSingle n w (fun S =>
          unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((quantSum m S : ℝ) / (L : ℝ))) /
        (1 + 2 * abelMax ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ) / (n : ℝ)) := by
      have h1 := Dyad.val_divLo_le 64 ((cLo.mulLo 64 sumLo).divLo 64 (Dyad.ofNat unit40)) denHi hden_ne
      have hexp_nn : 0 ≤ expectSingle n w (fun S =>
          unimodalEnvLo (abelKernel ((q.r : ℝ) + (q.δ : ℝ)) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((quantSum m S : ℝ) / (L : ℝ))) :=
        expectSingle_nonneg fun _ _ => le_min (abelKernel_nonneg hδR hδrR _) (abelKernel_nonneg hδR hδrR _)
      exact h1.trans (div_le_div₀ hexp_nn (hnum_le.trans hexp_ge) h1add_pos hden_le)
    exact (Dyad.val_le_of_le hcheck).trans (hfrac.trans (abel_quantized_bounds (w := w) hf hq hrR hδR).1)

/-- Master soundness theorem for `verifyTiltLo`. -/
theorem verifyTiltLo_sound (cert : TiltLoCert) [Fact (Nat.Prime cert.cosCert.n)]
    {f : ZMod cert.cosCert.n} (hf : f ≠ 0)
    (hcos : verifyCosineBins cert.cosCert = true)
    (htilt : verifyTiltLo cert = true) :
    ∀ q ∈ cert.queries,
      q.targetFL.val ≤ probSingle cert.cosCert.n cert.w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff cert.cosCert.n f S‖) := by
  obtain ⟨m, hq, hm, hcnt⟩ := verifyCosineBins_sound cert.cosCert f hf hcos
  have hδc : 0 ≤ cert.cosCert.δc := by
    unfold verifyCosineBins at hcos; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcos; exact hcos.1.1.1.1.2
  have hsize : cert.cosCert.bounds.size = 2 * cert.cosCert.L + 2 := by
    unfold verifyCosineBins at hcos; simp only [Bool.and_eq_true, beq_iff_eq] at hcos; exact hcos.1.1.1.2
  unfold verifyTiltLo at htilt
  dsimp only at htilt
  split_ifs at htilt with hpre hbins
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hL_pos⟩, hw_le⟩, hw16⟩, hκ⟩, hT⟩, hexp1⟩, hexp2⟩, hL2048⟩, hslope_eq⟩ := hpre
  have hcntFn_eq : cert.cosCert.toCountFn cert.cosCert.toCountTree = cert.cosCert.countOf :=
    funext (cert.cosCert.toCountFn_eq_countOf hsize hL2048)
  rw [hcntFn_eq] at hbins htilt
  cases htab : buildTiltTables cert.cosCert.L cert.cosCert.countOf cert.κ cert.T with
  | none => simp [htab] at htilt
  | some ptab =>
    rcases ptab with ⟨qTree, zLo, zHi⟩
    simp only [htab] at htilt
    obtain ⟨hqTree, hzLo, _⟩ := buildTiltTables_sound hcnt hL_pos hT ⟨hexp1, hexp2⟩ htab
    cases hev : cert.plan.evalLo (fun v => qTree.get (v + (cert.cosCert.L : ℤ)).toNat) with
    | none => simp [hev] at htilt
    | some wLo =>
      simp only [hev, List.all_eq_true] at htilt
      have hTR : (0 : ℝ) < (cert.T : ℝ) := by exact_mod_cast hT
      have hq0 : ∀ v, 0 ≤ tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ) v := fun v => by
        unfold tiltedQ; positivity
      have hq1 : ∀ v, tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ) v ≤ 1 := fun v => by
        unfold tiltedQ; rw [div_le_one (by positivity)]; linarith
      have hlow_dist : Lower2D (cert.plan.dist (tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ)) cert.slope) wLo := by
        let qTab' : ℤ → Dyad × Dyad × Dyad × Dyad := fun v =>
          if -(cert.cosCert.L : ℤ) ≤ v ∧ v ≤ (cert.cosCert.L : ℤ) then
            qTree.get (v + (cert.cosCert.L : ℤ)).toNat
          else (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one)
        have heq_plan : ∀ p : MergePlan,
            (∀ vc ∈ p.bins, -(cert.cosCert.L : ℤ) ≤ vc.1 ∧ vc.1 ≤ (cert.cosCert.L : ℤ)) →
            p.evalLo qTab' = p.evalLo (fun v => qTree.get (v + (cert.cosCert.L : ℤ)).toNat) := by
          intro p
          induction p with
          | bin v c wMax =>
            intro hp; have hv := hp (v, c) (by simp [MergePlan.bins])
            simp [MergePlan.evalLo, qTab', hv]
          | repack p' ns ih =>
            intro hp; unfold MergePlan.evalLo; rw [ih hp]
          | shear p' ds ns ih =>
            intro hp; unfold MergePlan.evalLo; rw [ih hp]
          | mul a b aO aL kO kL iha ihb =>
            intro hp
            have ha := iha (fun vc hvc => hp vc (by simp [MergePlan.bins, hvc]))
            have hb := ihb (fun vc hvc => hp vc (by simp [MergePlan.bins, hvc]))
            unfold MergePlan.evalLo; rw [ha, hb]
        have hrange_bins : ∀ vc ∈ cert.plan.bins, -(cert.cosCert.L : ℤ) ≤ vc.1 ∧ vc.1 ≤ (cert.cosCert.L : ℤ) := by
          unfold MergePlan.checkBins at hbins
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbins
          intro vc hvc; exact (hbins.1.2 vc hvc).1
        rw [← heq_plan cert.plan hrange_bins] at hev
        rw [← hslope_eq]
        refine MergePlan.evalLo_sound hq0 hq1 (qTab := qTab') (fun v => ?_) cert.plan hev
        dsimp only [qTab']
        split_ifs with hv
        · exact ⟨(hqTree v hv.1 hv.2).1, (hqTree v hv.1 hv.2).2.2.1⟩
        · exact ⟨by simp [Dyad.zero, Dyad.val]; exact hq0 v,
                 by simp [Dyad.zero, Dyad.val]; linarith [hq1 v]⟩
      have hbins_m : MergePlan.checkBins cert.cosCert.L (binCount cert.cosCert.n m) cert.plan.bins = true := by
        have hcongr : (binCount cert.cosCert.n m) = cert.cosCert.countOf := funext hcnt
        rwa [hcongr]
      have hlow_tilted : Lower2D (fun a k => tiltedProb cert.cosCert.n cert.cosCert.L m (cert.κ : ℝ) (cert.T : ℝ) a (k + (a : ℤ) * cert.slope)) wLo := by
        refine ⟨hlow_dist.1, fun a k => ?_⟩
        have h1 := hlow_dist.2 a k
        have h2 := MergePlan.dist_eq_tiltedProb hm (cert.κ : ℝ) (cert.T : ℝ) cert.slope cert.plan hbins_m a (k + (a : ℤ) * cert.slope)
        simp only [add_sub_cancel_right] at h2
        rwa [h2] at h1
      have hsum_lt : sumDigits2D wLo < base86 - 1 :=
        lt_of_le_of_lt (hlow_dist.sumDigits_le (cert.plan.dist_isDist hq0 hq1 cert.slope)) (by decide)
      have hcLo : (((Dyad.powLoAux 64 16 (Dyad.divLo 64 Dyad.one (ratToDyadHi cert.T)) cert.w).mulLo 64 zLo).divLo 64
          (Dyad.ofNat (combIter cert.cosCert.n cert.w))).val ≤
          (cert.T : ℝ)⁻¹ ^ cert.w *
            (∏ v ∈ Finset.Icc (-(cert.cosCert.L : ℤ)) (cert.cosCert.L : ℤ),
              (1 + (cert.T : ℝ) * Real.exp ((cert.κ : ℝ) * (v : ℝ) / (cert.cosCert.L : ℝ))) ^ (binCount cert.cosCert.n m v)) /
            (cert.cosCert.n.choose cert.w : ℝ) := by
        have hden_ne : (Dyad.ofNat (combIter cert.cosCert.n cert.w)).m ≠ 0 := by
          simp only [Dyad.ofNat, combIter_eq_choose]; exact (Nat.choose_pos hw_le).ne'
        have hden_val : (Dyad.ofNat (combIter cert.cosCert.n cert.w)).val = (cert.cosCert.n.choose cert.w : ℝ) := by
          simp [Dyad.ofNat, Dyad.val, combIter_eq_choose]
        have htHi_ne : (ratToDyadHi cert.T).m ≠ 0 := by
          intro h0; have := le_ratToDyadHi cert.T hT.le; simp [Dyad.val, h0] at this; linarith
        have htInv : (Dyad.divLo 64 Dyad.one (ratToDyadHi cert.T)).val ≤ (cert.T : ℝ)⁻¹ := by
          have h1 := Dyad.val_divLo_le 64 Dyad.one (ratToDyadHi cert.T) htHi_ne
          have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
          rw [hone] at h1; rw [← one_div]
          exact h1.trans (one_div_le_one_div_of_le hTR (le_ratToDyadHi cert.T hT.le))
        have hpow : (Dyad.powLoAux 64 16 (Dyad.divLo 64 Dyad.one (ratToDyadHi cert.T)) cert.w).val ≤ (cert.T : ℝ)⁻¹ ^ cert.w :=
          (Dyad.val_powLoAux_le 64 16 _ _ hw16).trans (pow_le_pow_left₀ (Dyad.val_nonneg _) htInv _)
        have hmul := (Dyad.val_mulLo_le 64 _ zLo).trans
          (mul_le_mul hpow hzLo zLo.val_nonneg (by positivity))
        exact (Dyad.val_divLo_le 64 _ _ hden_ne).trans
          (by rw [hden_val]; exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _))
      intro q hq_mem
      exact checkAbelQueryLo_sound hf hL_pos hδc hκ hT hq hm hlow_tilted hsum_lt hcLo (htilt q hq_mem)

lemma checkAbelSlicesHiGo_sound {wHi : Win2D} (hwHi : Valid2D wHi)
    (hsum_lt : sumDigits2D wHi < base86 - 1) {w L : ℕ} (hL : 0 < L)
    {slope : ℤ} {κ r δ δc : ℚ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδr : δ < r) (hδc : 0 ≤ δc)
    {abelMaxHi : Dyad} (hmax_le : abelMax (r : ℝ) (δ : ℝ) ≤ abelMaxHi.val) :
    ∀ (slices : List AbelSliceHi) (cur : ℕ) (acc sumHi : Dyad),
      checkAbelSlicesHiGo (extractRow2D wHi w) (wHi.k0 + (w : ℤ) * slope) wHi.kLen w L κ r δ δc abelMaxHi slices cur acc = some sumHi →
      acc.val +
        (∑ dk ∈ Finset.Ico cur wHi.kLen,
          let k : ℤ := wHi.k0 + (w : ℤ) * slope + (dk : ℤ)
          unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ)) *
          Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ)) ≤
        sumHi.val
  | [], cur, acc, sumHi, hc => by
    unfold checkAbelSlicesHiGo at hc
    split_ifs at hc with heq
    simp only [beq_iff_eq] at heq; subst heq
    simp only [Option.some.injEq] at hc; subst hc
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, le_rfl]
  | sl :: rest, cur, acc, sumHi, hc => by
    unfold checkAbelSlicesHiGo at hc
    set k0Base : ℤ := wHi.k0 + (w : ℤ) * slope
    set kLo : ℤ := k0Base + (sl.s0 : ℤ)
    set kHi : ℤ := k0Base + ((sl.s0 + sl.len - 1 : ℕ) : ℤ)
    set yA : ℚ := (kLo : ℚ) / (L : ℚ)
    set yB : ℚ := (kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc
    set envOkB : Bool :=
      if sl.isPeak then abelMaxHi.le sl.valHi
      else if yB ≤ r then checkAbelPtHi r δ yB sl.θ1Hi sl.θ2Lo sl.valHi
      else decide (r ≤ yA) && checkAbelPtHi r δ yA sl.θ1Hi sl.θ2Lo sl.valHi
    set expArg : ℚ := -κ * (kLo : ℚ) / (L : ℚ)
    set wtHi := sl.valHi.mulHi 64 (expHiQ expArg)
    set term := wtHi.mulHi 64 (Dyad.ofNat (sliceSum86 (extractRow2D wHi w) sl.s0 sl.len))
    have hc' : (if sl.s0 == cur && decide (0 < sl.len) && decide (sl.s0 + sl.len ≤ wHi.kLen) then
      if envOkB && expHiQOk expArg then
        checkAbelSlicesHiGo (extractRow2D wHi w) k0Base wHi.kLen w L κ r δ δc abelMaxHi rest (sl.s0 + sl.len) (acc.addHi 64 term)
      else none else none) = some sumHi := hc
    split_ifs at hc' with hrange hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrange hchk
    obtain ⟨⟨hs0, hlen⟩, hfit⟩ := hrange
    obtain ⟨henvOk, hexpOk⟩ := hchk
    rw [← hs0]
    have hih := checkAbelSlicesHiGo_sound hwHi hsum_lt hL hκ hδ hδr hδc hmax_le rest (sl.s0 + sl.len) (acc.addHi 64 term) sumHi hc'
    have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hδrR : (δ : ℝ) < (r : ℝ) := by exact_mod_cast hδr
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hκR : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hεR : (0 : ℝ) ≤ (w : ℝ) * (δc : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hδc)
    have hslice_le :
        ∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len),
          unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
            (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
          Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
          (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ) ≤ term.val := by
      have hsum_eq : (sliceSum86 (extractRow2D wHi w) sl.s0 sl.len : ℝ) =
          ∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len), (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ) := by
        rw [sliceSum86_extractRow2D hwHi hsum_lt hfit, Nat.cast_sum]
        refine Finset.sum_nbij (fun i => sl.s0 + i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; dsimp only at h; omega
        · intro dk hdk; simp only [Finset.mem_coe, Finset.mem_Ico] at hdk
          exact ⟨dk - sl.s0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro i _; rfl
      have hterm_le : ∀ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len),
          unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
            (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
          Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ wtHi.val := by
        intro dk hdk
        simp only [Finset.mem_Ico] at hdk
        have hk1 : (kLo : ℝ) / (L : ℝ) ≤ ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) := by
          gcongr; exact_mod_cast (show kLo ≤ k0Base + (dk : ℤ) by dsimp [kLo]; omega)
        have hk2 : ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) ≤ (kHi : ℝ) / (L : ℝ) := by
          gcongr; exact_mod_cast (show k0Base + (dk : ℤ) ≤ kHi by dsimp [kHi]; omega)
        have huni := unimodalEnvHi_interval_le
          (fun a b hab hbr => abelKernel_mono_left hδR hδrR hab hbr)
          (fun a b hra hab => abelKernel_anti_right hδR hδrR hra hab)
          (fun z => abelKernel_le_abelMax hδR hδrR z) (abelKernel_at_r hδR hδrR) hεR hk1 hk2
        have henv_le : unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ))
            ((w : ℝ) * (δc : ℝ)) (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ sl.valHi.val := by
          dsimp only [envOkB, yA, yB] at henvOk
          split_ifs at henvOk with hpk hyB
          · exact huni.1.trans (hmax_le.trans (Dyad.val_le_of_le henvOk))
          · have h1 := checkAbelPtHi_sound hδ hδr henvOk
            have hcast : (((kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc : ℚ) : ℝ) = (kHi : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) := by
              push_cast; rfl
            rw [hcast] at h1
            have hyBR : (kHi : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) ≤ (r : ℝ) := by
              have : (((kHi : ℚ) / (L : ℚ) + (w : ℚ) * δc : ℚ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hyB
              rwa [hcast] at this
            exact (huni.2.1 hyBR).trans h1
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at henvOk
            have h1 := checkAbelPtHi_sound hδ hδr henvOk.2
            have hcast : (((kLo : ℚ) / (L : ℚ) : ℚ) : ℝ) = (kLo : ℝ) / (L : ℝ) := by push_cast; rfl
            rw [hcast] at h1
            have hyAR : (r : ℝ) ≤ (kLo : ℝ) / (L : ℝ) := by
              have : (r : ℝ) ≤ (((kLo : ℚ) / (L : ℚ) : ℚ) : ℝ) := by exact_mod_cast henvOk.1
              rwa [hcast] at this
            exact (huni.2.2 hyAR).trans h1
        have hexp_le : Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤ (expHiQ expArg).val := by
          have h1 : Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) ≤
              Real.exp (-(κ : ℝ) * (kLo : ℝ) / (L : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hk_ge : (kLo : ℝ) ≤ ((k0Base + (dk : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (show kLo ≤ k0Base + (dk : ℤ) by dsimp [kLo]; omega)
            have hmul : (κ : ℝ) * (kLo : ℝ) / (L : ℝ) ≤ (κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ) := by gcongr
            rw [neg_mul, neg_div, neg_mul, neg_div]; exact neg_le_neg hmul
          have h2 := expHiQ_sound hexpOk
          have hcast : (expArg : ℝ) = -(κ : ℝ) * (kLo : ℝ) / (L : ℝ) := by dsimp [expArg]; push_cast; rfl
          rw [hcast] at h2; exact h1.trans h2
        exact (mul_le_mul henv_le hexp_le (Real.exp_pos _).le sl.valHi.val_nonneg).trans (Dyad.val_le_mulHi 64 _ _)
      calc ∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len),
            unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
              (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
            Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
            (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ)
          ≤ ∑ dk ∈ Finset.Ico sl.s0 (sl.s0 + sl.len), wtHi.val * (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ) :=
            Finset.sum_le_sum fun dk hdk => mul_le_mul_of_nonneg_right (hterm_le dk hdk) (Nat.cast_nonneg _)
        _ = wtHi.val * (sliceSum86 (extractRow2D wHi w) sl.s0 sl.len : ℝ) := by rw [← Finset.mul_sum, hsum_eq]
        _ ≤ term.val := by
            have hof : (Dyad.ofNat (sliceSum86 (extractRow2D wHi w) sl.s0 sl.len)).val =
                (sliceSum86 (extractRow2D wHi w) sl.s0 sl.len : ℝ) := by simp [Dyad.ofNat, Dyad.val]
            rw [← hof]; exact Dyad.val_le_mulHi 64 wtHi _
    have hsplit := (Finset.sum_Ico_consecutive (f := fun dk =>
      unimodalEnvHi (abelKernel (r : ℝ) (δ : ℝ)) (r : ℝ) (abelMax (r : ℝ) (δ : ℝ)) ((w : ℝ) * (δc : ℝ))
        (((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
      Real.exp (-(κ : ℝ) * ((k0Base + (dk : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
      (cell2D wHi w (wHi.k0 + (dk : ℤ)) : ℝ)) (by omega : sl.s0 ≤ sl.s0 + sl.len) hfit).symm
    have hacc := Dyad.val_le_addHi 64 acc term
    linarith

lemma checkAbelQueryHi_sound {n w L : ℕ} [Fact (Nat.Prime n)] {f : ZMod n} (hf : f ≠ 0)
    {m : ZMod n → ℤ} {δc κ T : ℚ} (hL : 0 < L) (hδc : 0 ≤ δc) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hq : CosQuant n f L m (δc : ℝ))
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ))
    {slope : ℤ} {A K : ℕ} {uHi : Win2DU}
    (hdist : Dist2D (fun a k => tiltedProb n L m (κ : ℝ) (T : ℝ) a (k + (a : ℤ) * slope)) A K)
    (huHi : Upper2D (fun a k => tiltedProb n L m (κ : ℝ) (T : ℝ) a (k + (a : ℤ) * slope)) A K uHi)
    {cHi : Dyad}
    (hcHi : (T : ℝ)⁻¹ ^ w *
      (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) /
      (n.choose w : ℝ) ≤ cHi.val)
    {q : AbelQueryHi}
    (hcheck : checkAbelQueryHi n w L δc κ (extractRow2D uHi.w w) uHi.edrop (uHi.w.k0 + (w : ℤ) * slope) uHi.w.kLen cHi q = true) :
    probSingle n w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ q.targetFH.val := by
  unfold checkAbelQueryHi at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hbasic hmid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbasic hmid
  obtain ⟨⟨⟨hδ, hδr⟩, hdkMin⟩, harc⟩ := hbasic
  obtain ⟨⟨hdkMinOk, hdropExpOk⟩, hdenLoPos⟩ := hmid
  set abelMaxHi := ratToDyadHi (2 * q.r / q.δ * q.maxArcHi)
  set dropArg : ℚ := -κ * (q.r - q.δ - (w : ℚ) * δc)
  set denSub := ((Dyad.ofNat 2).mulHi 64 abelMaxHi).divHi 64 (Dyad.ofNat n)
  set denLo := Dyad.one.subLo denSub
  cases hs : checkAbelSlicesHiGo (extractRow2D uHi.w w) (uHi.w.k0 + (w : ℤ) * slope) uHi.w.kLen w L κ q.r q.δ δc abelMaxHi q.slices q.dkMin Dyad.zero with
  | none => simp [hs] at hcheck
  | some sumHi =>
    simp only [hs] at hcheck
    have hδR : (0 : ℝ) < (q.δ : ℝ) := by exact_mod_cast hδ
    have hδrR : (q.δ : ℝ) < (q.r : ℝ) := by exact_mod_cast hδr
    have hrR : (0 : ℝ) < (q.r : ℝ) := by linarith
    have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hκR : (0 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    have hεR : (0 : ℝ) ≤ (w : ℝ) * (δc : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hδc)
    set C : ℝ := (T : ℝ)⁻¹ ^ w *
      (∏ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + (T : ℝ) * Real.exp ((κ : ℝ) * (v : ℝ) / (L : ℝ))) ^ (binCount n m v)) /
      (n.choose w : ℝ)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    -- 1. `abelMax r δ ≤ abelMaxHi.val` and `0 < denLo.val ≤ 1 - 2 * abelMax / n`
    have hmax_le : abelMax (q.r : ℝ) (q.δ : ℝ) ≤ abelMaxHi.val := by
      unfold abelMax
      have h1 := checkArccosHi_sound harc
      have hcast : (((q.r - q.δ) / q.r : ℚ) : ℝ) = ((q.r : ℝ) - (q.δ : ℝ)) / (q.r : ℝ) := by push_cast; rfl
      rw [hcast] at h1
      have hθ0 : 0 ≤ q.maxArcHi := by
        unfold checkArccosHi at harc; simp only [Bool.and_eq_true, decide_eq_true_eq] at harc
        exact Rat.num_nonneg.mp harc.1.1
      have hrQ : 0 < q.r := lt_trans hδ hδr
      have h2 := le_ratToDyadHi (2 * q.r / q.δ * q.maxArcHi) (by positivity)
      push_cast at h2
      calc 2 * (q.r : ℝ) / (q.δ : ℝ) * Real.arccos (((q.r : ℝ) - (q.δ : ℝ)) / (q.r : ℝ))
          ≤ 2 * (q.r : ℝ) / (q.δ : ℝ) * (q.maxArcHi : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ abelMaxHi.val := h2
    have hdenSub_ge : 2 * abelMax (q.r : ℝ) (q.δ : ℝ) / (n : ℝ) ≤ denSub.val := by
      have h1 : 2 * abelMax (q.r : ℝ) (q.δ : ℝ) ≤ ((Dyad.ofNat 2).mulHi 64 abelMaxHi).val := by
        have h2 : (Dyad.ofNat 2).val = 2 := by simp [Dyad.ofNat, Dyad.val]
        exact (mul_le_mul_of_nonneg_left hmax_le (by norm_num)).trans (by rw [← h2]; exact Dyad.val_le_mulHi 64 _ _)
      have hn_ne : (Dyad.ofNat n).m ≠ 0 := by simp [Dyad.ofNat, hn_pos.ne']
      have hn_val : (Dyad.ofNat n).val = (n : ℝ) := by simp [Dyad.ofNat, Dyad.val]
      exact (div_le_div_of_nonneg_right h1 hnR.le).trans (by rw [← hn_val]; exact Dyad.val_le_divHi 64 _ _ hn_ne)
    have hdenLo_pos : 0 < denLo.val := by
      unfold Dyad.val; exact mul_pos (Nat.cast_pos.mpr hdenLoPos) (by positivity)
    have hdenLo_le : denLo.val ≤ 1 - 2 * abelMax (q.r : ℝ) (q.δ : ℝ) / (n : ℝ) := by
      have h1 := Dyad.val_subLo_le Dyad.one denSub
      have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
      rw [hone] at h1
      have hge0 : 0 < 1 - denSub.val := by
        by_contra hle; push Not at hle
        have : max 0 (1 - denSub.val) = 0 := max_eq_left hle
        rw [this] at h1; linarith
      rw [max_eq_right hge0.le] at h1; linarith
    have h2max_lt : 2 * abelMax (q.r : ℝ) (q.δ : ℝ) < (n : ℝ) := by
      have h1 : 2 * abelMax (q.r : ℝ) (q.δ : ℝ) / (n : ℝ) < 1 := by linarith
      exact (div_lt_one hnR).mp h1
    -- 2. Upper bound `expectSingle ≤ totalNum`
    have hsum_lt : sumDigits2D uHi.w < base86 - 1 := lt_of_le_of_lt huHi.2.1 (by decide)
    have hslice := checkAbelSlicesHiGo_sound huHi.1 hsum_lt hL hκ hδ hδr hδc hmax_le q.slices q.dkMin Dyad.zero sumHi hs
    have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
    rw [hzero, zero_add] at hslice
    set env : ℤ → ℝ := fun k =>
      unimodalEnvHi (abelKernel (q.r : ℝ) (q.δ : ℝ)) (q.r : ℝ) (abelMax (q.r : ℝ) (q.δ : ℝ)) ((w : ℝ) * (δc : ℝ)) ((k : ℝ) / (L : ℝ))
    have henv_zero : ∀ k : ℤ, (k : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) ≤ (q.r : ℝ) - (q.δ : ℝ) → env k = 0 := fun k hk => by
      unfold env unimodalEnvHi
      have hnp : ¬((k : ℝ) / (L : ℝ) ≤ (q.r : ℝ) ∧ (q.r : ℝ) ≤ (k : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ)) := by
        rintro ⟨_, h2⟩; linarith
      simp only [hnp, ↓reduceIte]
      rw [abelKernel_of_le (by linarith), abelKernel_of_le hk, max_self]
    have henv_nn : ∀ k : ℤ, 0 ≤ env k := fun k => by
      unfold env unimodalEnvHi
      split_ifs
      · exact (abelMax_pos hδR hδrR).le
      · exact le_trans (abelKernel_nonneg hδR hδrR _) (le_max_left _ _)
    have henv_le_max : ∀ k : ℤ, env k ≤ abelMax (q.r : ℝ) (q.δ : ℝ) := fun k => by
      unfold env unimodalEnvHi
      split_ifs
      · exact le_rfl
      · exact max_le (abelKernel_le_abelMax hδR hδrR _) (abelKernel_le_abelMax hδR hδrR _)
    set P : ℕ → ℤ → ℝ := fun a k' => tiltedProb n L m (κ : ℝ) (T : ℝ) a (k' + (a : ℤ) * slope)
    have hexp_le : expectSingle n w (fun S => env (quantSum m S)) ≤
        C * (sumHi.val + (abelMaxHi.val * (expHiQ dropArg).val) * (uHi.edrop : ℝ)) / (unit40 : ℝ) := by
      rw [expectSingle_quantSum_eq hm]
      have hsplit_k : ∀ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
          probSingle n w (fun S => quantSum m S = k) * env k ≤
            C * (env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
              ((cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ))) +
            C * (abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp ((dropArg : ℝ)) *
              max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) := by
        intro k _
        have hpmf := tilted_pmf_identity (w := w) hm (κ : ℝ) hTR k
        have hP_eq : P w (k - (w : ℤ) * slope) = tiltedProb n L m (κ : ℝ) (T : ℝ) w k := by
          dsimp [P]; rw [sub_add_cancel]
        have hprob_eq : probSingle n w (fun S => quantSum m S = k) =
            C * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * P w (k - (w : ℤ) * slope) := by
          rw [hpmf, hP_eq]; dsimp only [C]; ring
        rw [hprob_eq]
        by_cases hle0 : (k : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) ≤ (q.r : ℝ) - (q.δ : ℝ)
        · rw [henv_zero k hle0, mul_zero, zero_mul, zero_mul, mul_zero, zero_add]
          exact mul_nonneg hC_nn (mul_nonneg (mul_nonneg (abelMax_pos hδR hδrR).le (Real.exp_pos _).le) (le_max_right _ _))
        · push Not at hle0
          have hP_le : P w (k - (w : ℤ) * slope) ≤ (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ) +
              max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0 := by
            linarith [le_max_left (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0]
          have hexp_drop : Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) ≤ Real.exp (dropArg : ℝ) := by
            apply Real.exp_le_exp.mpr
            have hcast : (dropArg : ℝ) = -(κ : ℝ) * ((q.r : ℝ) - (q.δ : ℝ) - (w : ℝ) * (δc : ℝ)) := by
              dsimp [dropArg]; push_cast; rfl
            rw [hcast]
            have hmul : (κ : ℝ) * ((q.r : ℝ) - (q.δ : ℝ) - (w : ℝ) * (δc : ℝ)) ≤ (κ : ℝ) * ((k : ℝ) / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hκR
            have hdiv : -(κ : ℝ) * (k : ℝ) / (L : ℝ) = -((κ : ℝ) * ((k : ℝ) / (L : ℝ))) := by ring
            linarith
          have hterm2 : env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) ≤
              abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp (dropArg : ℝ) :=
            mul_le_mul (henv_le_max k) hexp_drop (Real.exp_pos _).le (abelMax_pos hδR hδrR).le
          have h1 : C * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * P w (k - (w : ℤ) * slope) * env k ≤
              C * (env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
                ((cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ))) +
              C * (env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
                max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) := by
            have := mul_le_mul_of_nonneg_left hP_le
              (mul_nonneg (mul_nonneg hC_nn (Real.exp_pos (-(κ : ℝ) * (k : ℝ) / (L : ℝ))).le) (henv_nn k))
            linarith
          have h2 : C * (env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
              max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) ≤
              C * (abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp (dropArg : ℝ) *
              max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm2 (le_max_right _ _)) hC_nn
          linarith
      refine (Finset.sum_le_sum hsplit_k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      -- Bound part 1 (`cell2D` sum) by `sumHi.val / unit40`
      have hpart1 : (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
          env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
            ((cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ))) ≤ sumHi.val / (unit40 : ℝ) := by
        have hrew : (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
            env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
              ((cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ))) =
            (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
              env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) *
                (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ)) / (unit40 : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (by unfold unit40; positivity)
        let g : ℕ → ℤ := fun dk => uHi.w.k0 + (w : ℤ) * slope + (dk : ℤ)
        have hg_inj : Function.Injective g := fun x y h => by dsimp [g] at h; omega
        have hzero_out : ∀ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
            k ∉ (Finset.Ico q.dkMin uHi.w.kLen).image g →
            env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) = 0 := by
          intro k _ hnot
          by_cases hbox : uHi.w.k0 ≤ k - (w : ℤ) * slope ∧ k - (w : ℤ) * slope < uHi.w.k0 + (uHi.w.kLen : ℤ)
          · set dk := (k - (w : ℤ) * slope - uHi.w.k0).toNat
            have hgk : g dk = k := by dsimp [g, dk]; omega
            have hdk_lt : dk < q.dkMin := by
              by_contra hge; push Not at hge
              exact hnot (Finset.mem_image.mpr ⟨dk, Finset.mem_Ico.mpr ⟨hge, by dsimp [dk]; omega⟩, hgk⟩)
            have hdkMin_pos : q.dkMin ≠ 0 := by omega
            simp only [Bool.or_eq_true, beq_iff_eq, hdkMin_pos, false_or, decide_eq_true_eq] at hdkMinOk
            have hle_k : k ≤ uHi.w.k0 + (w : ℤ) * slope + (q.dkMin : ℤ) - 1 := by omega
            have hle_R : (k : ℝ) / (L : ℝ) + (w : ℝ) * (δc : ℝ) ≤ (q.r : ℝ) - (q.δ : ℝ) := by
              have h1 : (((uHi.w.k0 + (w : ℤ) * slope + (q.dkMin : ℤ) - 1 : ℤ) : ℚ) / (L : ℚ) + (w : ℚ) * δc : ℝ) ≤
                  ((q.r - q.δ : ℚ) : ℝ) := by exact_mod_cast hdkMinOk
              push_cast at h1
              have h2 : (k : ℝ) / (L : ℝ) ≤ ((uHi.w.k0 + (w : ℤ) * slope + (q.dkMin : ℤ) - 1 : ℤ) : ℝ) / (L : ℝ) := by
                gcongr
              push_cast at h2
              linarith
            rw [henv_zero k hle_R, zero_mul, zero_mul]
          · have hcell0 : cell2D uHi.w w (k - (w : ℤ) * slope) = 0 := by unfold cell2D; simp [hbox]
            rw [hcell0, Nat.cast_zero, mul_zero]
        have hsub_le : (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
            env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ)) ≤
            ∑ k ∈ (Finset.Ico q.dkMin uHi.w.kLen).image g,
              env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) := by
          calc _ = ∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ) ∩ (Finset.Ico q.dkMin uHi.w.kLen).image g,
                env k * Real.exp (-(κ : ℝ) * (k : ℝ) / (L : ℝ)) * (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) := by
                symm
                refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_
                exact hzero_out k hk (fun hmem => hnot (Finset.mem_inter.mpr ⟨hk, hmem⟩))
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ =>
                mul_nonneg (mul_nonneg (henv_nn k) (Real.exp_pos _).le) (Nat.cast_nonneg _)
        refine hsub_le.trans ?_
        rw [Finset.sum_image (fun x _ y _ h => hg_inj h)]
        have hcongr : ∑ dk ∈ Finset.Ico q.dkMin uHi.w.kLen,
            env (g dk) * Real.exp (-(κ : ℝ) * (g dk : ℝ) / (L : ℝ)) * (cell2D uHi.w w (g dk - (w : ℤ) * slope) : ℝ) =
            ∑ dk ∈ Finset.Ico q.dkMin uHi.w.kLen,
              env (g dk) * Real.exp (-(κ : ℝ) * (g dk : ℝ) / (L : ℝ)) * (cell2D uHi.w w (uHi.w.k0 + (dk : ℤ)) : ℝ) :=
          Finset.sum_congr rfl fun dk _ => by
            rw [show g dk - (w : ℤ) * slope = uHi.w.k0 + (dk : ℤ) by dsimp [g]; ring]
        rw [hcongr]; exact hslice
      -- Bound part 2 (dropped mass) by `abelMaxHi * expHiQ dropArg * edrop / unit40`
      have hpart2 : (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
          abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp (dropArg : ℝ) *
            max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) ≤
          (abelMaxHi.val * (expHiQ dropArg).val) * (uHi.edrop : ℝ) / (unit40 : ℝ) := by
        rw [← Finset.mul_sum]
        have hsum_drop : (∑ k ∈ Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ),
            max (P w (k - (w : ℤ) * slope) - (cell2D uHi.w w (k - (w : ℤ) * slope) : ℝ) / (unit40 : ℝ)) 0) ≤
            (uHi.edrop : ℝ) / (unit40 : ℝ) := by
          let hmap : ℤ → ℕ × ℤ := fun k => (w, k - (w : ℤ) * slope)
          have hinj : Function.Injective hmap := fun x y h => by
            have := congrArg Prod.snd h; dsimp [hmap] at this; omega
          rw [← Finset.sum_image (f := fun p : ℕ × ℤ => max (P p.1 p.2 - (cell2D uHi.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0)
            (fun x _ y _ h => hinj h)]
          have hsub_box : (∑ p ∈ (Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ)).image hmap,
              max (P p.1 p.2 - (cell2D uHi.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0) ≤
              ∑ p ∈ box2D A K, max (P p.1 p.2 - (cell2D uHi.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 := by
            calc _ = ∑ p ∈ ((Finset.Icc (-((w * L : ℕ) : ℤ)) ((w * L : ℕ) : ℤ)).image hmap) ∩ box2D A K,
                  max (P p.1 p.2 - (cell2D uHi.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
                  have hnotB : p ∉ box2D A K := fun hB => hnot (Finset.mem_inter.mpr ⟨hp, hB⟩)
                  rw [hdist.supp p.1 p.2 hnotB, zero_sub]
                  exact max_eq_right (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (by unfold unit40; positivity)))
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => le_max_right _ _
          exact hsub_box.trans huHi.2.2
        have hcoef : abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp (dropArg : ℝ) ≤ abelMaxHi.val * (expHiQ dropArg).val :=
          mul_le_mul hmax_le (expHiQ_sound hdropExpOk) (Real.exp_pos _).le abelMaxHi.val_nonneg
        calc abelMax (q.r : ℝ) (q.δ : ℝ) * Real.exp (dropArg : ℝ) * _
            ≤ (abelMaxHi.val * (expHiQ dropArg).val) * ((uHi.edrop : ℝ) / (unit40 : ℝ)) :=
              mul_le_mul hcoef hsum_drop (Finset.sum_nonneg fun _ _ => le_max_right _ _)
                (mul_nonneg abelMaxHi.val_nonneg (expHiQ dropArg).val_nonneg)
          _ = _ := by ring
      have hcomb : C * (sumHi.val / (unit40 : ℝ)) + C * ((abelMaxHi.val * (expHiQ dropArg).val) * (uHi.edrop : ℝ) / (unit40 : ℝ)) =
          C * (sumHi.val + (abelMaxHi.val * (expHiQ dropArg).val) * (uHi.edrop : ℝ)) / (unit40 : ℝ) := by ring
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hpart1 hC_nn) (mul_le_mul_of_nonneg_left hpart2 hC_nn)
      linarith
    -- 3. Dyadic rounding of numerator and division by `denLo`
    set expDrop := expHiQ dropArg
    set prodDrop := abelMaxHi.mulHi 64 expDrop
    set edropD := Dyad.ofNat uHi.edrop
    set dropTerm := prodDrop.mulHi 64 edropD
    set sumPlusDrop := sumHi.addHi 64 dropTerm
    set cTimesSum := cHi.mulHi 64 sumPlusDrop
    set totalNum := cTimesSum.divHi 64 (Dyad.ofNat unit40)
    have hdrop_le : (abelMaxHi.val * expDrop.val) * (uHi.edrop : ℝ) ≤ dropTerm.val := by
      have hof : edropD.val = (uHi.edrop : ℝ) := by simp [edropD, Dyad.ofNat, Dyad.val]
      rw [← hof]
      exact (mul_le_mul_of_nonneg_right (Dyad.val_le_mulHi 64 abelMaxHi expDrop) edropD.val_nonneg).trans
        (Dyad.val_le_mulHi 64 prodDrop edropD)
    have hnum_le : C * (sumHi.val + (abelMaxHi.val * expDrop.val) * (uHi.edrop : ℝ)) / (unit40 : ℝ) ≤
        totalNum.val := by
      have h1 : sumHi.val + (abelMaxHi.val * expDrop.val) * (uHi.edrop : ℝ) ≤ sumPlusDrop.val :=
        (add_le_add (le_refl sumHi.val) hdrop_le).trans (Dyad.val_le_addHi 64 sumHi dropTerm)
      have h2 : C * (sumHi.val + (abelMaxHi.val * expDrop.val) * (uHi.edrop : ℝ)) ≤ cTimesSum.val :=
        (mul_le_mul hcHi h1 (add_nonneg sumHi.val_nonneg (mul_nonneg (mul_nonneg abelMaxHi.val_nonneg expDrop.val_nonneg) (Nat.cast_nonneg _))) cHi.val_nonneg).trans
          (Dyad.val_le_mulHi 64 cHi sumPlusDrop)
      have hu_ne : (Dyad.ofNat unit40).m ≠ 0 := by unfold Dyad.ofNat unit40; decide
      have hu_val : (Dyad.ofNat unit40).val = (unit40 : ℝ) := by simp [Dyad.ofNat, Dyad.val]
      exact (div_le_div_of_nonneg_right h2 (by unfold unit40; positivity)).trans
        (by rw [← hu_val]; exact Dyad.val_le_divHi 64 cTimesSum (Dyad.ofNat unit40) hu_ne)
    have habel := (abel_quantized_bounds (w := w) hf hq hrR hδR).2 hδrR h2max_lt
    have hfrac : expectSingle n w (fun S => env (quantSum m S)) / (1 - 2 * abelMax (q.r : ℝ) (q.δ : ℝ) / (n : ℝ)) ≤
        (totalNum.divHi 64 denLo).val := by
      have h1 : expectSingle n w (fun S => env (quantSum m S)) / (1 - 2 * abelMax (q.r : ℝ) (q.δ : ℝ) / (n : ℝ)) ≤
          totalNum.val / denLo.val :=
        div_le_div₀ totalNum.val_nonneg (hexp_le.trans hnum_le) hdenLo_pos hdenLo_le
      exact h1.trans (Dyad.val_le_divHi 64 totalNum denLo hdenLoPos.ne')
    exact habel.trans (hfrac.trans (Dyad.val_le_of_le hcheck))

/-- Master soundness theorem for `verifyTiltHi`. -/
theorem verifyTiltHi_sound (cert : TiltHiCert) [Fact (Nat.Prime cert.cosCert.n)]
    {f : ZMod cert.cosCert.n} (hf : f ≠ 0)
    (hcos : verifyCosineBins cert.cosCert = true)
    (htilt : verifyTiltHi cert = true) :
    ∀ q ∈ cert.queries,
      probSingle cert.cosCert.n cert.w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff cert.cosCert.n f S‖) ≤ q.targetFH.val := by
  obtain ⟨m, hq, hm, hcnt⟩ := verifyCosineBins_sound cert.cosCert f hf hcos
  have hδc : 0 ≤ cert.cosCert.δc := by
    unfold verifyCosineBins at hcos; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcos; exact hcos.1.1.1.1.2
  have hsize : cert.cosCert.bounds.size = 2 * cert.cosCert.L + 2 := by
    unfold verifyCosineBins at hcos; simp only [Bool.and_eq_true, beq_iff_eq] at hcos; exact hcos.1.1.1.2
  unfold verifyTiltHi at htilt
  dsimp only at htilt
  split_ifs at htilt with hpre hbins
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hL_pos⟩, hw_le⟩, hw16⟩, hκ⟩, hT⟩, hTM⟩, hexp1⟩, hexp2⟩, hL2048⟩, hslope_eq⟩ := hpre
  have hcntFn_eq : cert.cosCert.toCountFn cert.cosCert.toCountTree = cert.cosCert.countOf :=
    funext (cert.cosCert.toCountFn_eq_countOf hsize hL2048)
  rw [hcntFn_eq] at hbins htilt
  cases htab : buildTiltTables cert.cosCert.L cert.cosCert.countOf cert.κ cert.T with
  | none => simp [htab] at htilt
  | some ptab =>
    rcases ptab with ⟨qTree, zLo, zHi⟩
    simp only [htab] at htilt
    obtain ⟨hqTree, _, hzHi⟩ := buildTiltTables_sound hcnt hL_pos hT ⟨hexp1, hexp2⟩ htab
    cases hev : cert.plan.evalHi (fun v => qTree.get (v + (cert.cosCert.L : ℤ)).toNat) with
    | none => simp [hev] at htilt
    | some uHi =>
      simp only [hev, List.all_eq_true] at htilt
      have hTR : (0 : ℝ) < (cert.T : ℝ) := by exact_mod_cast hT
      have hq0 : ∀ v, 0 ≤ tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ) v := fun v => by
        unfold tiltedQ; positivity
      have hq1 : ∀ v, tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ) v ≤ 1 := fun v => by
        unfold tiltedQ; rw [div_le_one (by positivity)]; linarith
      have hhi_dist : Upper2D (cert.plan.dist (tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ)) cert.slope)
          cert.plan.maxA (cert.plan.maxK cert.slope) uHi := by
        let qTab' : ℤ → Dyad × Dyad × Dyad × Dyad := fun v =>
          if -(cert.cosCert.L : ℤ) ≤ v ∧ v ≤ (cert.cosCert.L : ℤ) then
            qTree.get (v + (cert.cosCert.L : ℤ)).toNat
          else (Dyad.zero, Dyad.one, Dyad.zero, Dyad.one)
        have heq_plan : ∀ p : MergePlan,
            (∀ vc ∈ p.bins, -(cert.cosCert.L : ℤ) ≤ vc.1 ∧ vc.1 ≤ (cert.cosCert.L : ℤ)) →
            p.evalHi qTab' = p.evalHi (fun v => qTree.get (v + (cert.cosCert.L : ℤ)).toNat) := by
          intro p
          induction p with
          | bin v c wMax =>
            intro hp; have hv := hp (v, c) (by simp [MergePlan.bins])
            simp [MergePlan.evalHi, qTab', hv]
          | repack p' ns ih => intro hp; unfold MergePlan.evalHi; rw [ih hp]
          | shear p' ds ns ih => intro hp; unfold MergePlan.evalHi; rw [ih hp]
          | mul a b aO aL kO kL iha ihb =>
            intro hp
            have ha := iha (fun vc hvc => hp vc (by simp [MergePlan.bins, hvc]))
            have hb := ihb (fun vc hvc => hp vc (by simp [MergePlan.bins, hvc]))
            unfold MergePlan.evalHi; rw [ha, hb]
        have hrange_bins : ∀ vc ∈ cert.plan.bins, -(cert.cosCert.L : ℤ) ≤ vc.1 ∧ vc.1 ≤ (cert.cosCert.L : ℤ) := by
          unfold MergePlan.checkBins at hbins
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbins
          intro vc hvc; exact (hbins.1.2 vc hvc).1
        rw [← heq_plan cert.plan hrange_bins] at hev
        rw [← hslope_eq]
        refine MergePlan.evalHi_sound hq0 hq1 (qTab := qTab') (fun v => ?_) cert.plan hev
        dsimp only [qTab']
        split_ifs with hv
        · exact hqTree v hv.1 hv.2
        · refine ⟨by simp [Dyad.zero, Dyad.val]; exact hq0 v,
                  by simp [Dyad.one, Dyad.val]; exact hq1 v,
                  by simp [Dyad.zero, Dyad.val]; linarith [hq1 v],
                  by simp [Dyad.one, Dyad.val]; linarith [hq0 v]⟩
      have hbins_m : MergePlan.checkBins cert.cosCert.L (binCount cert.cosCert.n m) cert.plan.bins = true := by
        have hcongr : (binCount cert.cosCert.n m) = cert.cosCert.countOf := funext hcnt
        rwa [hcongr]
      have hdist_eq : cert.plan.dist (tiltedQ cert.cosCert.L (cert.κ : ℝ) (cert.T : ℝ)) cert.slope =
          fun a k => tiltedProb cert.cosCert.n cert.cosCert.L m (cert.κ : ℝ) (cert.T : ℝ) a (k + (a : ℤ) * cert.slope) := by
        funext a k
        have h2 := MergePlan.dist_eq_tiltedProb hm (cert.κ : ℝ) (cert.T : ℝ) cert.slope cert.plan hbins_m a (k + (a : ℤ) * cert.slope)
        simp only [add_sub_cancel_right] at h2
        exact h2
      have hdist_tilted := hdist_eq ▸ cert.plan.dist_isDist hq0 hq1 cert.slope
      have hhi_tilted := hdist_eq ▸ hhi_dist
      have hcHi : (cert.T : ℝ)⁻¹ ^ cert.w *
          (∏ v ∈ Finset.Icc (-(cert.cosCert.L : ℤ)) (cert.cosCert.L : ℤ),
            (1 + (cert.T : ℝ) * Real.exp ((cert.κ : ℝ) * (v : ℝ) / (cert.cosCert.L : ℝ))) ^ (binCount cert.cosCert.n m v)) /
          (cert.cosCert.n.choose cert.w : ℝ) ≤
          (((Dyad.powHiAux 64 16 (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)) cert.w).mulHi 64 zHi).divHi 64
            (Dyad.ofNat (combIter cert.cosCert.n cert.w))).val := by
        have hden_ne : (Dyad.ofNat (combIter cert.cosCert.n cert.w)).m ≠ 0 := by
          simp only [Dyad.ofNat, combIter_eq_choose]; exact (Nat.choose_pos hw_le).ne'
        have hden_val : (Dyad.ofNat (combIter cert.cosCert.n cert.w)).val = (cert.cosCert.n.choose cert.w : ℝ) := by
          simp [Dyad.ofNat, Dyad.val, combIter_eq_choose]
        have htLo_pos : 0 < (ratToDyadLo cert.T).val := by
          unfold Dyad.val; exact mul_pos (Nat.cast_pos.mpr hTM) (by positivity)
        have htLo_le : (ratToDyadLo cert.T).val ≤ (cert.T : ℝ) := by
          have := ratToDyadLo_le cert.T; rwa [max_eq_right hTR.le] at this
        have htInv : (cert.T : ℝ)⁻¹ ≤ (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)).val := by
          have h1 := Dyad.val_le_divHi 64 Dyad.one (ratToDyadLo cert.T) hTM.ne'
          have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
          rw [hone] at h1; rw [← one_div]
          exact (one_div_le_one_div_of_le htLo_pos htLo_le).trans h1
        have hpow : (cert.T : ℝ)⁻¹ ^ cert.w ≤
            (Dyad.powHiAux 64 16 (Dyad.divHi 64 Dyad.one (ratToDyadLo cert.T)) cert.w).val :=
          (pow_le_pow_left₀ (by positivity) htInv _).trans (Dyad.val_le_powHiAux 64 16 _ _ hw16)
        have hmul := (mul_le_mul hpow hzHi (Finset.prod_nonneg fun _ _ => by positivity) (Dyad.val_nonneg _)).trans
          (Dyad.val_le_mulHi 64 _ zHi)
        exact (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)).trans
          (by rw [← hden_val]; exact Dyad.val_le_divHi 64 _ _ hden_ne)
      intro q hq_mem
      exact checkAbelQueryHi_sound hf hL_pos hδc hκ hT hq hm hdist_tilted hhi_tilted hcHi (htilt q hq_mem)

/-! ### Section 3: `AcosTableCert` (`BinTree` of depth 10) & `Cyclic2DCert` -/

/-- Certified 1024-interval lookup table for `arccos(u) / π` on `[-1, 1]`. -/
structure AcosTableCert where
  loVals : Array ℚ   -- length 1025: `loVals[k] ≤ arccos(-1 + 2k/1024)`
  hiVals : Array ℚ   -- length 1025: `arccos(-1 + 2k/1024) ≤ hiVals[k]`
  deriving Repr

/-- Linear `O(1025)` list walker for `AcosTableCert` (zero `Array.getD`). -/
def verifyAcosTableList : ℕ → List ℚ → List ℚ → Bool
  | _, [], [] => true
  | k, lo :: loRest, hi :: hiRest =>
    let u : ℚ := -1 + (2 * k : ℚ) / 1024
    let hiOk : Bool := if k == 0 then decide (piHiQ ≤ hi) else checkArccosHi u hi
    if checkArccosLo u lo && hiOk then
      verifyAcosTableList (k + 1) loRest hiRest
    else false
  | _, _, _ => false

def verifyAcosTable (cert : AcosTableCert) : Bool :=
  (cert.loVals.size == 1025) && (cert.hiVals.size == 1025) &&
  verifyAcosTableList 0 cert.loVals.toList cert.hiVals.toList

/-- Single-pass `O(1024)` zip of `loVals.tail` and `hiVals` into `(lo/piHi, hi/piLo)` pairs. -/
def zipAcosPairs : List ℚ → List ℚ → List (Dyad × Dyad)
  | lo :: loRest, hi :: hiRest =>
    ((ratToDyadLo lo).divLo 64 piHi, (ratToDyadHi hi).divHi 64 piLo) :: zipAcosPairs loRest hiRest
  | _, _ => []

/-- Build depth-10 `BinTree` in one `O(N log N)` pass (zero `Array.getD`). -/
def buildAcosTree (cert : AcosTableCert) : BinTree (Dyad × Dyad) :=
  BinTree.ofList (Dyad.zero, Dyad.zero) 10 (zipAcosPairs cert.loVals.toList.tail cert.hiVals.toList)

lemma zipAcosPairs_spec :
    ∀ (los his : List ℚ),
      (zipAcosPairs los his).length = min los.length his.length ∧
      ∀ k < min los.length his.length,
        (zipAcosPairs los his).getD k (Dyad.zero, Dyad.zero) =
          ((ratToDyadLo (los.getD k 0)).divLo 64 piHi, (ratToDyadHi (his.getD k 0)).divHi 64 piLo)
  | [], _ => ⟨by simp [zipAcosPairs], fun _ hk => by simp at hk⟩
  | _ :: _, [] => ⟨by simp [zipAcosPairs], fun _ hk => by simp at hk⟩
  | lo :: loRest, hi :: hiRest => by
    obtain ⟨hl, hg⟩ := zipAcosPairs_spec loRest hiRest
    refine ⟨by simp only [zipAcosPairs, List.length_cons, hl]; omega, fun k hk => ?_⟩
    cases k with
    | zero => simp [zipAcosPairs]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < min loRest.length hiRest.length := by omega
      simpa [zipAcosPairs] using hg k' hk'

lemma verifyAcosTableList_spec :
    ∀ (los his : List ℚ) (k : ℕ),
      verifyAcosTableList k los his = true →
      los.length = his.length ∧
      ∀ j < los.length,
        (los.getD j 0 : ℝ) ≤ Real.arccos ((-1 + (2 * (k + j : ℕ) : ℚ) / 1024 : ℚ) : ℝ) ∧
        Real.arccos ((-1 + (2 * (k + j : ℕ) : ℚ) / 1024 : ℚ) : ℝ) ≤ (his.getD j 0 : ℝ)
  | [], [], _, _ => ⟨rfl, fun _ hj => by simp at hj⟩
  | [], _ :: _, _, h => by simp [verifyAcosTableList] at h
  | _ :: _, [], _, h => by simp [verifyAcosTableList] at h
  | lo :: loRest, hi :: hiRest, k, hgo => by
    unfold verifyAcosTableList at hgo
    set u : ℚ := -1 + (2 * k : ℚ) / 1024
    set hiOk : Bool := if k == 0 then decide (piHiQ ≤ hi) else checkArccosHi u hi
    have hgo' : (if checkArccosLo u lo && hiOk then
      verifyAcosTableList (k + 1) loRest hiRest else false) = true := hgo
    split_ifs at hgo' with hok
    obtain ⟨hlen, hsub⟩ := verifyAcosTableList_spec loRest hiRest (k + 1) hgo'
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      simp only [Bool.and_eq_true] at hok
      refine ⟨checkArccosLo_sound hok.1, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hhi : piHiQ ≤ hi := by simpa [hiOk] using hok.2
        have harg : ((-1 + (2 * (0 : ℕ) : ℚ) / 1024 : ℚ) : ℝ) = -1 := by norm_num
        rw [harg, Real.arccos_neg_one]
        exact pi_le_piHiQ.trans (by exact_mod_cast hhi)
      · have hhi : checkArccosHi u hi = true := by
          have hb : (k == 0) = false := beq_false_of_ne hk0
          simpa [hiOk, hb] using hok.2
        exact checkArccosHi_sound hhi
    | succ j' =>
      simp only [List.length_cons] at hj
      have hj' : j' < loRest.length := by omega
      simpa only [show k + (j' + 1) = k + 1 + j' by omega, List.getD_cons_succ] using hsub j' hj'

lemma buildAcosTree_sound {cert : AcosTableCert} (hc : verifyAcosTable cert = true)
    {u : ℚ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    let idx := min 1023 (⌊(u + 1) * 512⌋).toNat
    let e := (buildAcosTree cert).get idx
    e.1.val ≤ Real.arccos (u : ℝ) / Real.pi ∧ Real.arccos (u : ℝ) / Real.pi ≤ e.2.val := by
  unfold verifyAcosTable at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hszLo, hszHi⟩, hgo⟩ := hc
  have hspecL := (verifyAcosTableList_spec cert.loVals.toList cert.hiVals.toList 0 hgo).2
  have hloLen : cert.loVals.toList.length = 1025 := by simpa [Array.length_toList] using hszLo
  have hhiLen : cert.hiVals.toList.length = 1025 := by simpa [Array.length_toList] using hszHi
  have hspec : ∀ j < 1025,
      (cert.loVals.getD j 0 : ℝ) ≤ Real.arccos ((-1 + (2 * j : ℚ) / 1024 : ℚ) : ℝ) ∧
      Real.arccos ((-1 + (2 * j : ℚ) / 1024 : ℚ) : ℝ) ≤ (cert.hiVals.getD j 0 : ℝ) := fun j hj => by
    simpa only [Nat.zero_add, array_getD_eq_toList_getD] using hspecL j (by rw [hloLen]; exact hj)
  set idx := min 1023 (⌊(u + 1) * 512⌋).toNat
  have hidx_lt : idx < 1024 := by dsimp [idx]; omega
  have hu_ge : ((-1 + (2 * idx : ℚ) / 1024 : ℚ) : ℝ) ≤ (u : ℝ) := by
    have hfl_nn : (0 : ℤ) ≤ ⌊(u + 1) * 512⌋ := Int.floor_nonneg.mpr (by linarith)
    have hidx_le : (idx : ℚ) ≤ (u + 1) * 512 := by
      have h1 : (idx : ℤ) ≤ ⌊(u + 1) * 512⌋ := by dsimp [idx]; omega
      have h2 : ((idx : ℤ) : ℚ) ≤ (u + 1) * 512 := (Int.cast_le.mpr h1).trans (Int.floor_le _)
      simpa using h2
    have hq : -1 + (2 * (idx : ℚ)) / 1024 ≤ u := by linarith
    exact_mod_cast hq
  have hu_le : (u : ℝ) ≤ ((-1 + (2 * (idx + 1 : ℕ) : ℚ) / 1024 : ℚ) : ℝ) := by
    have hq : u ≤ -1 + (2 * ((idx + 1 : ℕ) : ℚ)) / 1024 := by
      by_cases h1023 : (⌊(u + 1) * 512⌋).toNat < 1023
      · have heq : idx = (⌊(u + 1) * 512⌋).toNat := Nat.min_eq_right h1023.le
        have hfl_nn : (0 : ℤ) ≤ ⌊(u + 1) * 512⌋ := Int.floor_nonneg.mpr (by linarith)
        have hlt := Int.lt_floor_add_one ((u + 1) * 512)
        have hidx_eq : (idx : ℚ) = (⌊(u + 1) * 512⌋ : ℚ) := by
          rw [heq]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
        push_cast; linarith
      · push Not at h1023
        have heq : idx = 1023 := Nat.min_eq_left h1023
        rw [heq]; norm_num; exact hu2
    exact_mod_cast hq
  have hget : (buildAcosTree cert).get idx =
      ((ratToDyadLo (cert.loVals.getD (idx + 1) 0)).divLo 64 piHi,
       (ratToDyadHi (cert.hiVals.getD idx 0)).divHi 64 piLo) := by
    unfold buildAcosTree
    obtain ⟨hplen, hpget⟩ := zipAcosPairs_spec cert.loVals.toList.tail cert.hiVals.toList
    have htlen : cert.loVals.toList.tail.length = 1024 := by rw [List.length_tail, hloLen]
    have hmin : min cert.loVals.toList.tail.length cert.hiVals.toList.length = 1024 := by rw [htlen, hhiLen]; decide
    rw [BinTree.ofList_get _ 10 _ (by rw [hplen, hmin]; decide) (by omega : idx < 2 ^ 10),
      hpget idx (by rw [hmin]; exact hidx_lt)]
    have htail_get : cert.loVals.toList.tail.getD idx 0 = cert.loVals.getD (idx + 1) 0 := by
      rw [array_getD_eq_toList_getD]
      cases h : cert.loVals.toList with
      | nil => simp [h] at hloLen
      | cons hd tl => simp
    rw [htail_get, ← array_getD_eq_toList_getD]
  dsimp only
  rw [hget]
  have hpiHi_ne : piHi.m ≠ 0 := by decide
  have hpiLo_ne : piLo.m ≠ 0 := by decide
  have hpiLo_pos : 0 < piLo.val := by unfold piLo Dyad.val; positivity
  constructor
  · have hlo1 := (hspec (idx + 1) (by omega)).1
    have h1 := Dyad.val_divLo_le 64 (ratToDyadLo (cert.loVals.getD (idx + 1) 0)) piHi hpiHi_ne
    have h2 : (ratToDyadLo (cert.loVals.getD (idx + 1) 0)).val ≤ Real.arccos (u : ℝ) :=
      (ratToDyadLo_le _).trans (max_le (Real.arccos_nonneg _) (hlo1.trans (Real.arccos_le_arccos hu_le)))
    exact h1.trans (div_le_div₀ (Real.arccos_nonneg _) h2 Real.pi_pos pi_le_piHi)
  · have hhi1 := (hspec idx (by omega)).2
    have hhi_nn : 0 ≤ cert.hiVals.getD idx 0 := by
      have : (0 : ℝ) ≤ (cert.hiVals.getD idx 0 : ℝ) := (Real.arccos_nonneg _).trans hhi1
      exact_mod_cast this
    have h1 : Real.arccos (u : ℝ) ≤ (ratToDyadHi (cert.hiVals.getD idx 0)).val :=
      (Real.arccos_le_arccos hu_ge).trans (hhi1.trans (le_ratToDyadHi _ hhi_nn))
    have h2 : Real.arccos (u : ℝ) / Real.pi ≤ (ratToDyadHi (cert.hiVals.getD idx 0)).val / piLo.val :=
      div_le_div₀ (Dyad.val_nonneg _) h1 hpiLo_pos piLo_le_pi
    exact h2.trans (Dyad.val_le_divHi 64 _ piLo hpiLo_ne)

/-- Linear `O(M)` lockstep check that `r` is strictly increasing and `FL` is nonincreasing. -/
def checkRadialStepList : List ℚ → List Dyad → Bool
  | r0 :: r1 :: rRest, f0 :: f1 :: fRest =>
    if decide (r0 < r1) && f1.le f0 then
      checkRadialStepList (r1 :: rRest) (f1 :: fRest)
    else false
  | [_], [_] => true
  | [], [] => true
  | _, _ => false

lemma checkRadialStepList_spec :
    ∀ (rs : List ℚ) (fs : List Dyad),
      checkRadialStepList rs fs = true →
      ∀ i < rs.length - 1,
        rs.getD i 0 < rs.getD (i + 1) 0 ∧ (fs.getD (i + 1) Dyad.zero).le (fs.getD i Dyad.zero) = true
  | [], [], _, _, hi => by simp at hi
  | [_], [_], _, _, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [checkRadialStepList] at h
  | _ :: _, [], h, _, _ => by simp [checkRadialStepList] at h
  | [_], _ :: _ :: _, h, _, _ => by simp [checkRadialStepList] at h
  | _ :: _ :: _, [_], h, _, _ => by simp [checkRadialStepList] at h
  | r0 :: r1 :: rRest, f0 :: f1 :: fRest, h, i, hi => by
    unfold checkRadialStepList at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    cases i with
    | zero => simpa using hok
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa using checkRadialStepList_spec (r1 :: rRest) (f1 :: fRest) h i' (by simp; omega)

/-- Check `r` is strictly increasing starting at `0` with `r[M] ≤ w`, and `FL` is nonincreasing. -/
def checkRadialArrays (w : ℕ) (r : Array ℚ) (FL FH : Array Dyad) : Bool :=
  let sz := r.size
  decide (1 ≤ sz) && (FL.size == sz) && (FH.size == sz) &&
  (r.getD 0 1 == 0) &&
  decide (r.getD (sz - 1) ((w : ℚ) + 1) ≤ (w : ℚ)) &&
  (FL.getD 0 Dyad.zero == Dyad.one) && (FH.getD 0 Dyad.zero == Dyad.one) &&
  checkRadialStepList r.toList FL.toList

/-- Lower/upper radial grid masses `mLo[i] = FL[i] - FL[i+1]`, `mHi[i] = FH[i] - FH[i+1]`. -/
def gridMassLo (FL : Array Dyad) (M i : ℕ) : Dyad :=
  if i < M then (FL.getD i Dyad.zero).subLo (FL.getD (i + 1) Dyad.zero)
  else FL.getD M Dyad.zero

def gridMassHi (FH : Array Dyad) (M i : ℕ) : Dyad :=
  if i < M then (FH.getD i Dyad.zero).subHi 64 (FH.getD (i + 1) Dyad.zero)
  else FH.getD M Dyad.zero

/-- Pure-`ℕ` binning index for `gLo`: equals `min B_lo ⌊(x * y) / ΔP⌋.toNat` for `x, y ≥ 0, ΔP > 0`. -/
def binIdxLo (B_lo : ℕ) (ΔP x y : ℚ) : ℕ :=
  let num := x.num.toNat * y.num.toNat * ΔP.den
  let den := x.den * y.den * ΔP.num.toNat
  min B_lo (num / den)

/-- Pure-`ℕ` binning index for `gHi`: equals `if x * y ≤ B_hi * ΔP then min B_hi ⌈(x * y) / ΔP⌉.toNat else B_hi + 1`. -/
def binIdxHi (B_hi : ℕ) (ΔP x y : ℚ) : ℕ :=
  let num := x.num.toNat * y.num.toNat * ΔP.den
  let den := x.den * y.den * ΔP.num.toNat
  if num ≤ B_hi * den then min B_hi ((num + den - 1) / den) else B_hi + 1

/-- Inner loop binning `(i, j)` into `BinTree Dyad` for `νLo`. -/
def binProdLoInner (B_lo : ℕ) (ΔP x : ℚ) (mW : Dyad) (rWr : Array ℚ) (FLWr : Array Dyad) (Mwr : ℕ) :
    ℕ → ℕ → BinTree Dyad → BinTree Dyad
  | 0, _, t => t
  | rem + 1, j, t =>
    let mWr := gridMassLo FLWr Mwr j
    let t' := if mWr.m == 0 then t
      else
        let b := binIdxLo B_lo ΔP x (rWr.getD j 0)
        t.update (fun old => old.addLo 64 (mW.mulLo 64 mWr)) b
    binProdLoInner B_lo ΔP x mW rWr FLWr Mwr rem (j + 1) t'

/-- Outer loop binning `μw_lo × μwr_lo` into depth-10 `BinTree Dyad`. -/
def binProdLoOuter (B_lo : ℕ) (ΔP : ℚ) (rW : Array ℚ) (FLW : Array Dyad) (Mw : ℕ)
    (rWr : Array ℚ) (FLWr : Array Dyad) (Mwr : ℕ) : ℕ → ℕ → BinTree Dyad → BinTree Dyad
  | 0, _, t => t
  | rem + 1, i, t =>
    let mW := gridMassLo FLW Mw i
    let t' := if mW.m == 0 then t
      else binProdLoInner B_lo ΔP (rW.getD i 0) mW rWr FLWr Mwr (Mwr + 1) 0 t
    binProdLoOuter B_lo ΔP rW FLW Mw rWr FLWr Mwr rem (i + 1) t'

/-- Upper-measure grid point `ptHi i = if i < M then r[i+1] else w`. -/
def gridPtHiQ (w : ℕ) (r : Array ℚ) (M i : ℕ) : ℚ :=
  if i < M then r.getD (i + 1) 0 else (w : ℚ)

/-- Inner loop binning `(i, j)` into `BinTree Dyad` for `νHi`. -/
def binProdHiInner (B_hi wr : ℕ) (ΔP x : ℚ) (mW : Dyad) (rWr : Array ℚ) (FHWr : Array Dyad) (Mwr : ℕ) :
    ℕ → ℕ → BinTree Dyad → BinTree Dyad
  | 0, _, t => t
  | rem + 1, j, t =>
    let mWr := gridMassHi FHWr Mwr j
    let t' := if mWr.m == 0 then t
      else
        let b := binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j)
        t.update (fun old => old.addHi 64 (mW.mulHi 64 mWr)) b
    binProdHiInner B_hi wr ΔP x mW rWr FHWr Mwr rem (j + 1) t'

/-- Outer loop binning `μw_hi × μwr_hi` into depth-10 `BinTree Dyad`. -/
def binProdHiOuter (B_hi w wr : ℕ) (ΔP : ℚ) (rW : Array ℚ) (FHW : Array Dyad) (Mw : ℕ)
    (rWr : Array ℚ) (FHWr : Array Dyad) (Mwr : ℕ) : ℕ → ℕ → BinTree Dyad → BinTree Dyad
  | 0, _, t => t
  | rem + 1, i, t =>
    let mW := gridMassHi FHW Mw i
    let t' := if mW.m == 0 then t
      else binProdHiInner B_hi wr ΔP (gridPtHiQ w rW Mw i) mW rWr FHWr Mwr (Mwr + 1) 0 t
    binProdHiOuter B_hi w wr ΔP rW FHW Mw rWr FHWr Mwr rem (i + 1) t'

/-- Single-pass `O(M)` zip of `(r[i], gridMassLo FL M i)` for `i = 0..M`. -/
def zipGridLo : List ℚ → List Dyad → List (ℚ × Dyad)
  | [r0], [f0] => [(r0, f0)]
  | r0 :: rRest, f0 :: f1 :: fRest => (r0, f0.subLo f1) :: zipGridLo rRest (f1 :: fRest)
  | _, _ => []

/-- Single-pass `O(M)` zip of `(gridPtHiQ w r M i, gridMassHi FH M i)` for `i = 0..M`. -/
def zipGridHi (w : ℕ) : List ℚ → List Dyad → List (ℚ × Dyad)
  | [_], [f0] => [((w : ℚ), f0)]
  | _ :: r1 :: rRest, f0 :: f1 :: fRest => (r1, f0.subHi 64 f1) :: zipGridHi w (r1 :: rRest) (f1 :: fRest)
  | _, _ => []

/-- List-based inner/outer binning loops (zero `Array.getD` calls across all `M_w × M_wr` pairs). -/
def binProdLoListInner (B_lo : ℕ) (ΔP x : ℚ) (mW : Dyad) : List (ℚ × Dyad) → BinTree Dyad → BinTree Dyad
  | [], t => t
  | (y, mWr) :: rest, t =>
    let t' := if mWr.m == 0 then t
      else
        let b := binIdxLo B_lo ΔP x y
        t.update (fun old => old.addLo 64 (mW.mulLo 64 mWr)) b
    binProdLoListInner B_lo ΔP x mW rest t'

def binProdLoListOuter (B_lo : ℕ) (ΔP : ℚ) (ys : List (ℚ × Dyad)) : List (ℚ × Dyad) → BinTree Dyad → BinTree Dyad
  | [], t => t
  | (x, mW) :: rest, t =>
    let t' := if mW.m == 0 then t else binProdLoListInner B_lo ΔP x mW ys t
    binProdLoListOuter B_lo ΔP ys rest t'

def binProdHiListInner (B_hi : ℕ) (ΔP x : ℚ) (mW : Dyad) : List (ℚ × Dyad) → BinTree Dyad → BinTree Dyad
  | [], t => t
  | (y, mWr) :: rest, t =>
    let t' := if mWr.m == 0 then t
      else
        let b := binIdxHi B_hi ΔP x y
        t.update (fun old => old.addHi 64 (mW.mulHi 64 mWr)) b
    binProdHiListInner B_hi ΔP x mW rest t'

def binProdHiListOuter (B_hi : ℕ) (ΔP : ℚ) (ys : List (ℚ × Dyad)) : List (ℚ × Dyad) → BinTree Dyad → BinTree Dyad
  | [], t => t
  | (x, mW) :: rest, t =>
    let t' := if mW.m == 0 then t else binProdHiListInner B_hi ΔP x mW ys t
    binProdHiListOuter B_hi ΔP ys rest t'

/-- Build suffix-sum `BinTree` (`suf.get b = ∑_{j=b}^{B} q.get j`, rounded down for Lo / up for Hi). -/
def buildSufLoGo (qTree : BinTree Dyad) : ℕ → Dyad → BinTree Dyad → BinTree Dyad
  | 0, _, suf => suf
  | rem + 1, acc, suf =>
    let acc' := acc.addLo 64 (qTree.get rem)
    buildSufLoGo qTree rem acc' (suf.update (fun _ => acc') rem)

def buildSufHiGo (qTree : BinTree Dyad) : ℕ → Dyad → BinTree Dyad → BinTree Dyad
  | 0, _, suf => suf
  | rem + 1, acc, suf =>
    let acc' := acc.addHi 64 (qTree.get rem)
    buildSufHiGo qTree rem acc' (suf.update (fun _ => acc') rem)

/-- Pure-`ℕ` certified lower bound on `psiNMinus n aHi (b₁ * ΔP) (b₂ * ΔP)` using `acosTree`,
where `A = aHi.num.toNat * ΔP.den` and `D = ΔP.num.toNat * aHi.den`. -/
def psiNMinusLoDyad (nInvHi halfMinusNLo : Dyad) (acosTree : BinTree (Dyad × Dyad)) (A D : ℕ)
    (b₁ b₂ : ℕ) : Dyad :=
  if (b₁ + b₂) * D < A then Dyad.zero
  else if A * A ≤ (b₁ * b₁ + b₂ * b₂) * D * D then halfMinusNLo
  else
    let diff := (b₁ - b₂) + (b₂ - b₁)
    let idx := min 1023 (((A * A - diff * diff * D * D) * 512) / (2 * b₁ * b₂ * D * D))
    ((acosTree.get idx).1).subLo nInvHi

/-- Pure-`ℕ` certified upper bound on `psiNPlus n aLo (b₁ * ΔP) (b₂ * ΔP)` using `acosTree`,
where `A = aLo.num.toNat * ΔP.den` and `D = ΔP.num.toNat * aLo.den`. -/
def psiNPlusHiDyad (nInvHi : Dyad) (acosTree : BinTree (Dyad × Dyad)) (A D : ℕ)
    (b₁ b₂ : ℕ) : Dyad :=
  if (b₁ + b₂) * D < A then Dyad.zero
  else
    let diff := (b₁ - b₂) + (b₂ - b₁)
    if A ≤ b₁ * D || A ≤ b₂ * D || A ≤ diff * D then Dyad.one
    else
      let idx := min 1023 (((A * A - diff * diff * D * D) * 512) / (2 * b₁ * b₂ * D * D))
      let s := ((acosTree.get idx).2).addHi 64 nInvHi
      if s.le Dyad.one then s else Dyad.one

/-- Pure-`ℕ` 2D lower sum `∑_{b₁=0}^{B_lo} q[b₁] * ∑_{b₂=0}^{B_lo} q[b₂] * psiNMinusLo(b₁, b₂)`
with `O(1)` suffix-sum collapse once `(b₁² + b₂²) D² ≥ A²`. -/
def sum2DLoInner (nInvHi halfMinusNLo : Dyad) (acosTree : BinTree (Dyad × Dyad))
    (qTree sufTree : BinTree Dyad) (A D B_lo b₁ : ℕ) : ℕ → ℕ → Dyad → Dyad
  | 0, _, acc => acc
  | rem + 1, b₂, acc =>
    if A * A ≤ (b₁ * b₁ + b₂ * b₂) * D * D then
      acc.addLo 64 ((sufTree.get b₂).mulLo 64 halfMinusNLo)
    else
      let q₂ := qTree.get b₂
      let acc' :=
        if q₂.m == 0 || (b₁ + b₂) * D < A then acc
        else acc.addLo 64 (q₂.mulLo 64 (psiNMinusLoDyad nInvHi halfMinusNLo acosTree A D b₁ b₂))
      sum2DLoInner nInvHi halfMinusNLo acosTree qTree sufTree A D B_lo b₁ rem (b₂ + 1) acc'

def sum2DLoOuter (nInvHi halfMinusNLo : Dyad) (acosTree : BinTree (Dyad × Dyad))
    (qTree sufTree : BinTree Dyad) (A D B_lo : ℕ) : ℕ → ℕ → Dyad → Dyad
  | 0, _, acc => acc
  | rem + 1, b₁, acc =>
    let q₁ := qTree.get b₁
    let acc' :=
      if q₁.m == 0 then acc
      else
        let inner := sum2DLoInner nInvHi halfMinusNLo acosTree qTree sufTree A D B_lo b₁ (B_lo + 1) 0 Dyad.zero
        acc.addLo 64 (q₁.mulLo 64 inner)
    sum2DLoOuter nInvHi halfMinusNLo acosTree qTree sufTree A D B_lo rem (b₁ + 1) acc'

/-- Pure-`ℕ` 2D upper sum `∑_{b₁=0}^{B_hi+1} q[b₁] * ∑_{b₂=0}^{B_hi+1} q[b₂] * psiNPlusHi(b₁, b₂)`
with `O(1)` suffix-sum collapse once `b₁ * D ≥ A` or `b₂ * D ≥ A`. -/
def sum2DHiInner (nInvHi : Dyad) (acosTree : BinTree (Dyad × Dyad))
    (qTree sufTree : BinTree Dyad) (A D B_hi b₁ : ℕ) : ℕ → ℕ → Dyad → Dyad
  | 0, _, acc => acc
  | rem + 1, b₂, acc =>
    if b₂ > B_hi || A ≤ b₂ * D then
      acc.addHi 64 (sufTree.get b₂)
    else
      let q₂ := qTree.get b₂
      let acc' :=
        if q₂.m == 0 || (b₁ + b₂) * D < A then acc
        else acc.addHi 64 (q₂.mulHi 64 (psiNPlusHiDyad nInvHi acosTree A D b₁ b₂))
      sum2DHiInner nInvHi acosTree qTree sufTree A D B_hi b₁ rem (b₂ + 1) acc'

def sum2DHiOuter (nInvHi : Dyad) (acosTree : BinTree (Dyad × Dyad))
    (qTree sufTree : BinTree Dyad) (A D B_hi : ℕ) : ℕ → ℕ → Dyad → Dyad
  | 0, _, acc => acc
  | rem + 1, b₁, acc =>
    let q₁ := qTree.get b₁
    let acc' :=
      if q₁.m == 0 then acc
      else if b₁ > B_hi || A ≤ b₁ * D then
        acc.addHi 64 (q₁.mulHi 64 (sufTree.get 0))
      else
        let inner := sum2DHiInner nInvHi acosTree qTree sufTree A D B_hi b₁ (B_hi + 2) 0 Dyad.zero
        acc.addHi 64 (q₁.mulHi 64 inner)
    sum2DHiOuter nInvHi acosTree qTree sufTree A D B_hi rem (b₁ + 1) acc'

/-- Complete 2D cyclic two-sided certificate. -/
structure Cyclic2DCert where
  n : ℕ
  w : ℕ
  wr : ℕ
  η : ℚ
  aLo : ℚ           -- `aLo ≤ threshA n w wr η`
  aHi : ℚ           -- `threshA n w wr η ≤ aHi`
  ΔP : ℚ
  B_lo : ℕ          -- `< 1024`
  B_hi : ℕ          -- `B_hi + 1 < 1024`
  rW : Array ℚ
  FLW : Array Dyad
  FHW : Array Dyad
  rWr : Array ℚ
  FLWr : Array Dyad
  FHWr : Array Dyad
  lCycLo : Dyad
  uCycHi : Dyad
  deriving Repr

/-- Computable verifier for `Cyclic2DCert` (reusing a separately verified `AcosTableCert`). -/
def verifyCyclic2D (acosCert : AcosTableCert) (cert : Cyclic2DCert) : Bool :=
  let n := cert.n; let w := cert.w; let wr := cert.wr
  let basicOk := decide (2 ≤ n) && decide (w ≤ n) && decide (wr ≤ n) &&
    decide (0 ≤ cert.η) && decide (0 < cert.aLo) && decide (cert.aLo ≤ cert.aHi) &&
    decide (0 < cert.ΔP) && decide (cert.B_lo < 1024) && decide (cert.B_hi + 1 < 1024) &&
    decide (cert.aLo ≤ ((w * wr : ℕ) : ℚ))
  let varW : ℚ := (w : ℚ) * ((n - w : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ)
  let varWr : ℚ := (wr : ℚ) * ((n - wr : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ)
  let a2 := 2 * varW * varWr * cert.η
  let aOk := decide (cert.aLo * cert.aLo ≤ a2) && decide (a2 ≤ cert.aHi * cert.aHi)
  let gridOk := checkRadialArrays w cert.rW cert.FLW cert.FHW &&
    checkRadialArrays wr cert.rWr cert.FLWr cert.FHWr
  if basicOk && aOk && gridOk then
    let acosTree := buildAcosTree acosCert
    let zeroTree := BinTree.ofFn (fun _ => Dyad.zero) 10 0 1
    let loW := zipGridLo cert.rW.toList cert.FLW.toList
    let loWr := zipGridLo cert.rWr.toList cert.FLWr.toList
    let hiW := zipGridHi w cert.rW.toList cert.FHW.toList
    let hiWr := zipGridHi wr cert.rWr.toList cert.FHWr.toList
    let qLoTree := binProdLoListOuter cert.B_lo cert.ΔP loWr loW zeroTree
    let qHiTree := binProdHiListOuter cert.B_hi cert.ΔP hiWr hiW zeroTree
    let sufLo := buildSufLoGo qLoTree (cert.B_lo + 1) Dyad.zero zeroTree
    let sufHi := buildSufHiGo qHiTree (cert.B_hi + 2) Dyad.zero zeroTree
    let nInvHi := Dyad.divHi 64 Dyad.one (Dyad.ofNat n)
    let halfMinusNLo := (Dyad.mk 1 (-1)).subLo nInvHi
    let AHi := cert.aHi.num.toNat * cert.ΔP.den
    let DHi := cert.ΔP.num.toNat * cert.aHi.den
    let ALo := cert.aLo.num.toNat * cert.ΔP.den
    let DLo := cert.ΔP.num.toNat * cert.aLo.den
    let loSum := sum2DLoOuter nInvHi halfMinusNLo acosTree qLoTree sufLo AHi DHi cert.B_lo (cert.B_lo + 1) 0 Dyad.zero
    let hiSum := sum2DHiOuter nInvHi acosTree qHiTree sufHi ALo DLo cert.B_hi (cert.B_hi + 2) 0 Dyad.zero
    cert.lCycLo.le loSum && hiSum.le cert.uCycHi
  else false

/-! ### Soundness of `verifyCyclic2D` -/

lemma probCyclic_anti {n w wr : ℕ} [NeZero n] (f : ZMod n) {A₁ A₂ : ℝ} (h12 : A₁ ≤ A₂) :
    probCyclic n w wr f A₂ ≤ probCyclic n w wr f A₁ := by
  unfold probCyclic
  refine expectSingle_mono fun _ _ => expectSingle_mono fun _ _ =>
    expectSingle_mono fun _ _ => expectSingle_mono fun _ _ => ?_
  dsimp only
  split_ifs with h2 h1
  · exact le_rfl
  · exfalso; exact h1 (h12.trans h2)
  · norm_num
  · exact le_rfl

lemma checkRadialArrays_spec {w : ℕ} {r : Array ℚ} {FL FH : Array Dyad}
    (hc : checkRadialArrays w r FL FH = true) :
    1 ≤ r.size ∧ FL.size = r.size ∧ FH.size = r.size ∧
    r.getD 0 0 = 0 ∧ r.getD (r.size - 1) 0 ≤ (w : ℚ) ∧
    FL.getD 0 Dyad.zero = Dyad.one ∧ FH.getD 0 Dyad.zero = Dyad.one ∧
    (∀ i < r.size - 1, (FL.getD (i + 1) Dyad.zero).val ≤ (FL.getD i Dyad.zero).val) ∧
    StrictMono (fun k : Fin r.size => (r.getD k.val 0 : ℝ)) := by
  unfold checkRadialArrays at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hsz, hFL⟩, hFH⟩, hr0⟩, hrEnd⟩, hFL0⟩, hFH0⟩, hstepL⟩ := hc
  have hstep : ∀ i < r.size - 1, r.getD i 0 < r.getD (i + 1) 0 ∧
      (FL.getD (i + 1) Dyad.zero).le (FL.getD i Dyad.zero) = true := fun i hi => by
    have := checkRadialStepList_spec r.toList FL.toList hstepL i (by rw [Array.length_toList]; exact hi)
    simpa only [array_getD_eq_toList_getD] using this
  have hr0' : r.getD 0 0 = 0 := by
    have hlt : 0 < r.size := by omega
    simp only [Array.getD, hlt, ↓reduceDIte] at hr0 ⊢; exact hr0
  have hrEnd' : r.getD (r.size - 1) 0 ≤ (w : ℚ) := by
    have hlt : r.size - 1 < r.size := by omega
    simp only [Array.getD, hlt, ↓reduceDIte] at hrEnd ⊢; exact hrEnd
  refine ⟨hsz, hFL, hFH, hr0', hrEnd', hFL0, hFH0, fun i hi => Dyad.val_le_of_le (hstep i hi).2, ?_⟩
  intro i j hij
  have hlt : ∀ d : ℕ, i.val + d + 1 < r.size → (r.getD i.val 0 : ℝ) < (r.getD (i.val + d + 1) 0 : ℝ) := by
    intro d
    induction d with
    | zero => intro hlt; exact_mod_cast (hstep i.val (by omega)).1
    | succ d ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 : (r.getD (i.val + d + 1) 0 : ℝ) < (r.getD (i.val + d + 2) 0 : ℝ) := by
        exact_mod_cast (hstep (i.val + d + 1) (by omega)).1
      exact lt_trans h1 h2
  have hd : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
  have := hlt (j.val - i.val - 1) (by omega)
  rwa [← hd] at this

lemma binProdLoInner_spec {B_lo : ℕ} (hB : B_lo < 1024) {ΔP x : ℚ} {mW : Dyad}
    {rWr : Array ℚ} {FLWr : Array Dyad} {Mwr : ℕ} :
    ∀ (rem j : ℕ) (t : BinTree Dyad), BinTree.Full 10 t →
      BinTree.Full 10 (binProdLoInner B_lo ΔP x mW rWr FLWr Mwr rem j t) ∧
      ∀ b ≤ B_lo,
        ((binProdLoInner B_lo ΔP x mW rWr FLWr Mwr rem j t).get b).val ≤
          (t.get b).val + ∑ j' ∈ Finset.Ico j (j + rem),
            if binIdxLo B_lo ΔP x (rWr.getD j' 0) = b then mW.val * (gridMassLo FLWr Mwr j').val else 0
  | 0, j, t, hfull => ⟨hfull, fun b _ => by simp [binProdLoInner]⟩
  | rem + 1, j, t, hfull => by
    unfold binProdLoInner
    set mWr := gridMassLo FLWr Mwr j
    set t' := if mWr.m == 0 then t else t.update (fun old => old.addLo 64 (mW.mulLo 64 mWr)) (binIdxLo B_lo ΔP x (rWr.getD j 0))
    have hfull' : BinTree.Full 10 t' := by
      dsimp only [t']; split_ifs; exact hfull; exact BinTree.full_update _ _ hfull
    obtain ⟨hfull_out, hih⟩ := binProdLoInner_spec hB rem (j + 1) t' hfull'
    refine ⟨hfull_out, fun b hb => ?_⟩
    have hstep := hih b hb
    have hico : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have ht'_le : (t'.get b).val ≤ (t.get b).val +
        (if binIdxLo B_lo ΔP x (rWr.getD j 0) = b then mW.val * mWr.val else 0) := by
      dsimp only [t']
      by_cases hm0 : mWr.m = 0
      · have hbeq : (mWr.m == 0) = true := beq_iff_eq.mpr hm0
        rw [hbeq]; simp only [↓reduceIte]
        have : mWr.val = 0 := by simp [Dyad.val, hm0]
        simp [this]
      · have hbeq : (mWr.m == 0) = false := beq_false_of_ne hm0
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb10 : b < 2 ^ 10 := by omega
        have hidx10 : binIdxLo B_lo ΔP x (rWr.getD j 0) < 2 ^ 10 := by unfold binIdxLo; dsimp only; omega
        rw [BinTree.get_update _ hfull hidx10 hb10]
        by_cases heq : b = binIdxLo B_lo ΔP x (rWr.getD j 0)
        · subst heq; simp only [↓reduceIte]
          have h1 := Dyad.val_addLo_le 64 (t.get (binIdxLo B_lo ΔP x (rWr.getD j 0))) (mW.mulLo 64 mWr)
          have h2 := Dyad.val_mulLo_le 64 mW mWr
          linarith
        · have hne : binIdxLo B_lo ΔP x (rWr.getD j 0) ≠ b := Ne.symm heq
          simp only [heq, hne, ↓reduceIte, add_zero, le_rfl]
    linarith

lemma binProdLoOuter_spec {B_lo : ℕ} (hB : B_lo < 1024) {ΔP : ℚ}
    {rW : Array ℚ} {FLW : Array Dyad} {Mw : ℕ}
    {rWr : Array ℚ} {FLWr : Array Dyad} {Mwr : ℕ} :
    ∀ (rem i : ℕ) (t : BinTree Dyad), BinTree.Full 10 t →
      BinTree.Full 10 (binProdLoOuter B_lo ΔP rW FLW Mw rWr FLWr Mwr rem i t) ∧
      ∀ b ≤ B_lo,
        ((binProdLoOuter B_lo ΔP rW FLW Mw rWr FLWr Mwr rem i t).get b).val ≤
          (t.get b).val + ∑ i' ∈ Finset.Ico i (i + rem), ∑ j' ∈ Finset.range (Mwr + 1),
            if binIdxLo B_lo ΔP (rW.getD i' 0) (rWr.getD j' 0) = b then
              (gridMassLo FLW Mw i').val * (gridMassLo FLWr Mwr j').val else 0
  | 0, i, t, hfull => ⟨hfull, fun b _ => by simp [binProdLoOuter]⟩
  | rem + 1, i, t, hfull => by
    unfold binProdLoOuter
    set mW := gridMassLo FLW Mw i
    set t' := if mW.m == 0 then t
      else binProdLoInner B_lo ΔP (rW.getD i 0) mW rWr FLWr Mwr (Mwr + 1) 0 t
    have hfull' : BinTree.Full 10 t' := by
      dsimp only [t']; split_ifs; exact hfull; exact (binProdLoInner_spec hB (Mwr + 1) 0 t hfull).1
    obtain ⟨hfull_out, hih⟩ := binProdLoOuter_spec hB rem (i + 1) t' hfull'
    refine ⟨hfull_out, fun b hb => ?_⟩
    have hstep := hih b hb
    have hico : Finset.Ico i (i + (rem + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + rem)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have ht'_le : (t'.get b).val ≤ (t.get b).val +
        ∑ j' ∈ Finset.range (Mwr + 1),
          if binIdxLo B_lo ΔP (rW.getD i 0) (rWr.getD j' 0) = b then
            mW.val * (gridMassLo FLWr Mwr j').val else 0 := by
      dsimp only [t']; split_ifs with hm0
      · simp only [beq_iff_eq] at hm0
        have : mW.val = 0 := by simp [Dyad.val, hm0]
        simp [this]
      · have h1 := (binProdLoInner_spec (ΔP := ΔP) (x := rW.getD i 0) (mW := mW) (rWr := rWr) (FLWr := FLWr) (Mwr := Mwr) hB (Mwr + 1) 0 t hfull).2 b hb
        simpa [Nat.Ico_zero_eq_range] using h1
    linarith

lemma binProdHiInner_spec {B_hi wr : ℕ} (hB : B_hi + 1 < 1024) {ΔP x : ℚ} {mW : Dyad}
    {rWr : Array ℚ} {FHWr : Array Dyad} {Mwr : ℕ} :
    ∀ (rem j : ℕ) (t : BinTree Dyad), BinTree.Full 10 t →
      BinTree.Full 10 (binProdHiInner B_hi wr ΔP x mW rWr FHWr Mwr rem j t) ∧
      ∀ b ≤ B_hi + 1,
        (t.get b).val + (∑ j' ∈ Finset.Ico j (j + rem),
          if binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j') = b then mW.val * (gridMassHi FHWr Mwr j').val else 0) ≤
          ((binProdHiInner B_hi wr ΔP x mW rWr FHWr Mwr rem j t).get b).val
  | 0, j, t, hfull => ⟨hfull, fun b _ => by simp [binProdHiInner]⟩
  | rem + 1, j, t, hfull => by
    unfold binProdHiInner
    set mWr := gridMassHi FHWr Mwr j
    set t' := if mWr.m == 0 then t
      else t.update (fun old => old.addHi 64 (mW.mulHi 64 mWr)) (binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j))
    have hfull' : BinTree.Full 10 t' := by
      dsimp only [t']; split_ifs; exact hfull; exact BinTree.full_update _ _ hfull
    obtain ⟨hfull_out, hih⟩ := binProdHiInner_spec hB rem (j + 1) t' hfull'
    refine ⟨hfull_out, fun b hb => ?_⟩
    have hstep := hih b hb
    have hico : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have ht'_ge : (t.get b).val +
        (if binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j) = b then mW.val * mWr.val else 0) ≤ (t'.get b).val := by
      dsimp only [t']
      by_cases hm0 : mWr.m = 0
      · have hbeq : (mWr.m == 0) = true := beq_iff_eq.mpr hm0
        rw [hbeq]; simp only [↓reduceIte]
        have : mWr.val = 0 := by simp [Dyad.val, hm0]
        simp [this]
      · have hbeq : (mWr.m == 0) = false := beq_false_of_ne hm0
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hb10 : b < 2 ^ 10 := by omega
        have hidx10 : binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j) < 2 ^ 10 := by
          unfold binIdxHi; dsimp only; split_ifs <;> omega
        rw [BinTree.get_update _ hfull hidx10 hb10]
        by_cases heq : b = binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j)
        · subst heq; simp only [↓reduceIte]
          have h1 := Dyad.val_le_mulHi 64 mW mWr
          have h2 := Dyad.val_le_addHi 64 (t.get (binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j))) (mW.mulHi 64 mWr)
          linarith
        · have hne : binIdxHi B_hi ΔP x (gridPtHiQ wr rWr Mwr j) ≠ b := Ne.symm heq
          simp [heq, hne]
    linarith

lemma binProdHiOuter_spec {B_hi w wr : ℕ} (hB : B_hi + 1 < 1024) {ΔP : ℚ}
    {rW : Array ℚ} {FHW : Array Dyad} {Mw : ℕ}
    {rWr : Array ℚ} {FHWr : Array Dyad} {Mwr : ℕ} :
    ∀ (rem i : ℕ) (t : BinTree Dyad), BinTree.Full 10 t →
      BinTree.Full 10 (binProdHiOuter B_hi w wr ΔP rW FHW Mw rWr FHWr Mwr rem i t) ∧
      ∀ b ≤ B_hi + 1,
        (t.get b).val + (∑ i' ∈ Finset.Ico i (i + rem), ∑ j' ∈ Finset.range (Mwr + 1),
          if binIdxHi B_hi ΔP (gridPtHiQ w rW Mw i') (gridPtHiQ wr rWr Mwr j') = b then
            (gridMassHi FHW Mw i').val * (gridMassHi FHWr Mwr j').val else 0) ≤
          ((binProdHiOuter B_hi w wr ΔP rW FHW Mw rWr FHWr Mwr rem i t).get b).val
  | 0, i, t, hfull => ⟨hfull, fun b _ => by simp [binProdHiOuter]⟩
  | rem + 1, i, t, hfull => by
    unfold binProdHiOuter
    set mW := gridMassHi FHW Mw i
    set t' := if mW.m == 0 then t
      else binProdHiInner B_hi wr ΔP (gridPtHiQ w rW Mw i) mW rWr FHWr Mwr (Mwr + 1) 0 t
    have hfull' : BinTree.Full 10 t' := by
      dsimp only [t']; split_ifs; exact hfull; exact (binProdHiInner_spec hB (Mwr + 1) 0 t hfull).1
    obtain ⟨hfull_out, hih⟩ := binProdHiOuter_spec hB rem (i + 1) t' hfull'
    refine ⟨hfull_out, fun b hb => ?_⟩
    have hstep := hih b hb
    have hico : Finset.Ico i (i + (rem + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + rem)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have ht'_ge : (t.get b).val +
        (∑ j' ∈ Finset.range (Mwr + 1),
          if binIdxHi B_hi ΔP (gridPtHiQ w rW Mw i) (gridPtHiQ wr rWr Mwr j') = b then
            mW.val * (gridMassHi FHWr Mwr j').val else 0) ≤ (t'.get b).val := by
      dsimp only [t']; split_ifs with hm0
      · simp only [beq_iff_eq] at hm0
        have : mW.val = 0 := by simp [Dyad.val, hm0]
        simp [this]
      · have h1 := (binProdHiInner_spec (wr := wr) (ΔP := ΔP) (x := gridPtHiQ w rW Mw i) (mW := mW) (rWr := rWr) (FHWr := FHWr) (Mwr := Mwr) hB (Mwr + 1) 0 t hfull).2 b hb
        simpa [Nat.Ico_zero_eq_range] using h1
    linarith

lemma buildSufLoGo_spec (qTree : BinTree Dyad) {N : ℕ} (hN : N ≤ 1024) :
    ∀ (rem : ℕ) (_hrem : rem ≤ N) (acc : Dyad) (suf : BinTree Dyad),
      BinTree.Full 10 suf →
      acc.val ≤ ∑ j ∈ Finset.Ico rem N, (qTree.get j).val →
      (∀ b, rem ≤ b → b < N → (suf.get b).val ≤ ∑ j ∈ Finset.Ico b N, (qTree.get j).val) →
      ∀ b < N, ((buildSufLoGo qTree rem acc suf).get b).val ≤ ∑ j ∈ Finset.Ico b N, (qTree.get j).val
  | 0, _, _, _, _, _, hprev, b, hb => hprev b (Nat.zero_le _) hb
  | rem + 1, hrem, acc, suf, hfull, hacc, hprev, b, hb => by
    unfold buildSufLoGo
    have hrem10 : rem < 2 ^ 10 := by omega
    have hacc' : (acc.addLo 64 (qTree.get rem)).val ≤ ∑ j ∈ Finset.Ico rem N, (qTree.get j).val := by
      have hico : Finset.Ico rem N = insert rem (Finset.Ico (rem + 1) N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have h1 := Dyad.val_addLo_le 64 acc (qTree.get rem)
      linarith
    refine buildSufLoGo_spec qTree hN rem (by omega) _ _ (BinTree.full_update _ _ hfull) hacc' (fun b' hb1 hb2 => ?_) b hb
    rw [BinTree.get_update _ hfull hrem10 (by omega : b' < 2 ^ 10)]
    split_ifs with hbr
    · subst hbr; exact hacc'
    · exact hprev b' (by omega) hb2

lemma buildSufHiGo_spec (qTree : BinTree Dyad) {N : ℕ} (hN : N ≤ 1024) :
    ∀ (rem : ℕ) (_hrem : rem ≤ N) (acc : Dyad) (suf : BinTree Dyad),
      BinTree.Full 10 suf →
      (∑ j ∈ Finset.Ico rem N, (qTree.get j).val) ≤ acc.val →
      (∀ b, rem ≤ b → b < N → (∑ j ∈ Finset.Ico b N, (qTree.get j).val) ≤ (suf.get b).val) →
      ∀ b < N, (∑ j ∈ Finset.Ico b N, (qTree.get j).val) ≤ ((buildSufHiGo qTree rem acc suf).get b).val
  | 0, _, _, _, _, _, hprev, b, hb => hprev b (Nat.zero_le _) hb
  | rem + 1, hrem, acc, suf, hfull, hacc, hprev, b, hb => by
    unfold buildSufHiGo
    have hrem10 : rem < 2 ^ 10 := by omega
    have hacc' : (∑ j ∈ Finset.Ico rem N, (qTree.get j).val) ≤ (acc.addHi 64 (qTree.get rem)).val := by
      have hico : Finset.Ico rem N = insert rem (Finset.Ico (rem + 1) N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have h1 := Dyad.val_le_addHi 64 acc (qTree.get rem)
      linarith
    refine buildSufHiGo_spec qTree hN rem (by omega) _ _ (BinTree.full_update _ _ hfull) hacc' (fun b' hb1 hb2 => ?_) b hb
    rw [BinTree.get_update _ hfull hrem10 (by omega : b' < 2 ^ 10)]
    split_ifs with hbr
    · subst hbr; exact hacc'
    · exact hprev b' (by omega) hb2

lemma nat_div_eq_rat_floor_toNat {p q : ℕ} (hq : 0 < q) :
    (⌊(p : ℚ) / (q : ℚ)⌋).toNat = p / q := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hfl : ⌊(p : ℚ) / (q : ℚ)⌋ = ((p / q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast, le_div_iff₀ hqQ]
      exact_mod_cast Nat.div_mul_le_self p q
    · rw [Int.cast_natCast, div_lt_iff₀ hqQ]
      have := Nat.lt_div_mul_add hq (a := p)
      exact_mod_cast (show p < (p / q + 1) * q by nlinarith)
  rw [hfl, Int.toNat_natCast]

lemma nat_ceil_div_eq_rat_ceil_toNat {p q : ℕ} (hq : 0 < q) :
    (⌈(p : ℚ) / (q : ℚ)⌉).toNat = (p + q - 1) / q := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hcl : ⌈(p : ℚ) / (q : ℚ)⌉ = (((p + q - 1) / q : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor
    · rw [Int.cast_natCast, lt_div_iff₀ hqQ]
      by_cases hp : p = 0
      · subst hp; have : (0 + q - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
        rw [this]; norm_num; linarith
      · have hpos : 1 ≤ (p + q - 1) / q := Nat.div_pos (by omega) hq
        have hmul : ((p + q - 1) / q - 1) * q < p := by
          have := Nat.div_mul_le_self (p + q - 1) q
          have hsub : ((p + q - 1) / q - 1) * q + q = ((p + q - 1) / q) * q := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
          omega
        have hcast : ((((p + q - 1) / q : ℕ) : ℚ) - 1) = (((p + q - 1) / q - 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [hcast]; exact_mod_cast hmul
    · rw [Int.cast_natCast, div_le_iff₀ hqQ]
      have h1 := Nat.lt_div_mul_add hq (a := p + q - 1)
      exact_mod_cast (show p ≤ ((p + q - 1) / q) * q by omega)
  rw [hcl, Int.toNat_natCast]

lemma rat_mul_div_eq_nat {ΔP x y : ℚ} (hΔ : 0 < ΔP) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y / ΔP = ((x.num.toNat * y.num.toNat * ΔP.den : ℕ) : ℚ) / ((x.den * y.den * ΔP.num.toNat : ℕ) : ℚ) := by
  have hx0 : (0 : ℤ) ≤ x.num := Rat.num_nonneg.mpr hx
  have hy0 : (0 : ℤ) ≤ y.num := Rat.num_nonneg.mpr hy
  have hΔ0 : (0 : ℤ) < ΔP.num := Rat.num_pos.mpr hΔ
  have hxn : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx0
  have hyn : ((y.num.toNat : ℕ) : ℚ) = (y.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hy0
  have hΔn : ((ΔP.num.toNat : ℕ) : ℚ) = (ΔP.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hΔ0.le
  have hxe : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hye : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hΔe : ΔP = (ΔP.num : ℚ) / (ΔP.den : ℚ) := (Rat.num_div_den ΔP).symm
  conv_lhs => rw [hxe, hye, hΔe]
  push_cast; rw [hxn, hyn, hΔn]
  have h1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have h2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_pos.ne'
  have h3 : (ΔP.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ΔP.den_pos.ne'
  have h4 : (ΔP.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ0.ne'
  field_simp [h1, h2, h3, h4]

lemma binIdxLo_eq {B_lo : ℕ} {ΔP x y : ℚ} (hΔ : 0 < ΔP) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    binIdxLo B_lo ΔP x y = min B_lo (⌊(x * y) / ΔP⌋).toNat := by
  unfold binIdxLo
  have hden : 0 < x.den * y.den * ΔP.num.toNat := by
    have hΔn : 0 < ΔP.num.toNat := by have := Rat.num_pos.mpr hΔ; omega
    exact Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) hΔn
  rw [rat_mul_div_eq_nat hΔ hx hy, nat_div_eq_rat_floor_toNat hden]

lemma binIdxHi_eq {B_hi : ℕ} {ΔP x y : ℚ} (hΔ : 0 < ΔP) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    binIdxHi B_hi ΔP x y = if x * y ≤ (B_hi : ℚ) * ΔP then min B_hi (⌈(x * y) / ΔP⌉).toNat else B_hi + 1 := by
  unfold binIdxHi; dsimp only
  have hden : 0 < x.den * y.den * ΔP.num.toNat := by
    have hΔn : 0 < ΔP.num.toNat := by have := Rat.num_pos.mpr hΔ; omega
    exact Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) hΔn
  have hle_iff : x.num.toNat * y.num.toNat * ΔP.den ≤ B_hi * (x.den * y.den * ΔP.num.toNat) ↔
      x * y ≤ (B_hi : ℚ) * ΔP := by
    rw [← div_le_iff₀ hΔ, rat_mul_div_eq_nat hΔ hx hy, div_le_iff₀ (Nat.cast_pos.mpr hden)]
    exact_mod_cast Iff.rfl
  rw [rat_mul_div_eq_nat hΔ hx hy, nat_ceil_div_eq_rat_ceil_toNat hden]
  by_cases h : x * y ≤ (B_hi : ℚ) * ΔP
  · simp [hle_iff.mpr h, h]
  · simp [mt hle_iff.mp h, h]

lemma psiNMinusLoDyad_le {n : ℕ} {nInvHi halfMinusNLo : Dyad}
    (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    (hhalf : halfMinusNLo.val ≤ max 0 (1 / 2 - 1 / (n : ℝ)))
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {aHi ΔP : ℚ} (haHi : 0 < aHi) (hΔ : 0 < ΔP) {A D : ℕ}
    (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aHi * (D : ℚ)) (b₁ b₂ : ℕ) :
    (psiNMinusLoDyad nInvHi halfMinusNLo (buildAcosTree acosCert) A D b₁ b₂).val ≤
      psiNMinus n (aHi : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((b₂ : ℚ) * ΔP : ℚ) : ℝ) := by
  set p₁ : ℚ := (b₁ : ℚ) * ΔP
  set p₂ : ℚ := (b₂ : ℚ) * ΔP
  have hDQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hΔR : (0 : ℝ) < (ΔP : ℝ) := by exact_mod_cast hΔ
  have hAD' : aHi = (A : ℚ) / (D : ℚ) * ΔP := by field_simp [hDQ.ne']; linarith
  have hsum_iff : (b₁ + b₂) * D < A ↔ p₁ + p₂ < aHi := by
    rw [hAD']; dsimp only [p₁, p₂]
    have h1 : (b₁ : ℚ) * ΔP + (b₂ : ℚ) * ΔP = ((b₁ + b₂ : ℕ) : ℚ) * ΔP := by push_cast; ring
    rw [h1, mul_lt_mul_iff_left₀ hΔ, lt_div_iff₀ hDQ]; exact_mod_cast Iff.rfl
  have hsq_iff : A * A ≤ (b₁ * b₁ + b₂ * b₂) * D * D ↔ aHi * aHi ≤ p₁ * p₁ + p₂ * p₂ := by
    rw [hAD']; dsimp only [p₁, p₂]
    have h1 : (A : ℚ) / (D : ℚ) * ΔP * ((A : ℚ) / (D : ℚ) * ΔP) = ((A * A : ℕ) : ℚ) / ((D * D : ℕ) : ℚ) * (ΔP * ΔP) := by
      push_cast; field_simp [hDQ.ne']
    have h2 : (b₁ : ℚ) * ΔP * ((b₁ : ℚ) * ΔP) + (b₂ : ℚ) * ΔP * ((b₂ : ℚ) * ΔP) =
        ((b₁ * b₁ + b₂ * b₂ : ℕ) : ℚ) * (ΔP * ΔP) := by push_cast; ring
    rw [h1, h2, mul_le_mul_iff_left₀ (mul_pos hΔ hΔ), div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hD hD))]
    have : ((b₁ * b₁ + b₂ * b₂ : ℕ) : ℚ) * ((D * D : ℕ) : ℚ) = (((b₁ * b₁ + b₂ * b₂) * D * D : ℕ) : ℚ) := by
      push_cast; ring
    rw [this]; exact_mod_cast Iff.rfl
  unfold psiNMinusLoDyad
  dsimp only
  split_ifs with h1 h2
  · simp [Dyad.zero, Dyad.val, psiNMinus_nonneg]
  · have hsumQ : ¬ p₁ + p₂ < aHi := mt hsum_iff.mpr h1
    have hsqQ : aHi * aHi ≤ p₁ * p₁ + p₂ * p₂ := hsq_iff.mp h2
    have hsumR : (aHi : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by exact_mod_cast (not_lt.mp hsumQ)
    have hsqR : ¬ (p₁ : ℝ) ^ 2 + (p₂ : ℝ) ^ 2 < (aHi : ℝ) ^ 2 := by
      have : ((aHi * aHi : ℚ) : ℝ) ≤ ((p₁ * p₁ + p₂ * p₂ : ℚ) : ℝ) := by exact_mod_cast hsqQ
      push_cast at this; nlinarith
    unfold psiNMinus psiLo
    simp only [hsumR, not_lt.mpr hsumR, hsqR, ↓reduceIte]
    exact hhalf
  · have hsumQ : ¬ p₁ + p₂ < aHi := mt hsum_iff.mpr h1
    have hsqQ : ¬ aHi * aHi ≤ p₁ * p₁ + p₂ * p₂ := mt hsq_iff.mpr h2
    push Not at hsumQ hsqQ
    have hsumR : (aHi : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by exact_mod_cast hsumQ
    have hsqR : (p₁ : ℝ) ^ 2 + (p₂ : ℝ) ^ 2 < (aHi : ℝ) ^ 2 := by
      have : ((p₁ * p₁ + p₂ * p₂ : ℚ) : ℝ) < ((aHi * aHi : ℚ) : ℝ) := by exact_mod_cast hsqQ
      push_cast at this; nlinarith
    have haHiR : (0 : ℝ) < (aHi : ℝ) := by exact_mod_cast haHi
    have hp1_nn : (0 : ℝ) ≤ (p₁ : ℝ) := by dsimp [p₁]; push_cast; exact mul_nonneg (Nat.cast_nonneg _) hΔR.le
    have hp2_nn : (0 : ℝ) ≤ (p₂ : ℝ) := by dsimp [p₂]; push_cast; exact mul_nonneg (Nat.cast_nonneg _) hΔR.le
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by nlinarith
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by nlinarith
    have habs : ¬ (aHi : ℝ) ≤ |(p₁ : ℝ) - (p₂ : ℝ)| := by
      rw [not_le, abs_lt]; constructor <;> nlinarith
    unfold psiNMinus psiLo arcKernel
    simp only [hsumR, not_lt.mpr hsumR, hsqR, habs, ↓reduceIte]
    set u : ℚ := (aHi * aHi - p₁ * p₁ - p₂ * p₂) / (2 * p₁ * p₂)
    have hdenQ : 0 < 2 * p₁ * p₂ := by
      have : (0 : ℝ) < (2 * p₁ * p₂ : ℚ) := by push_cast; positivity
      exact_mod_cast this
    have hu1 : -1 ≤ u := by rw [le_div_iff₀ hdenQ]; nlinarith
    have hu2 : u ≤ 1 := by rw [div_le_iff₀ hdenQ]; nlinarith
    have hb1_pos : 0 < b₁ := by by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp [p₁] at hp1_pos
    have hb2_pos : 0 < b₂ := by by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp [p₂] at hp2_pos
    set diff := (b₁ - b₂) + (b₂ - b₁)
    have hdiff_sq : (diff : ℚ) * (diff : ℚ) = ((b₁ : ℚ) - (b₂ : ℚ)) ^ 2 := by
      by_cases hge : b₁ ≥ b₂
      · have h0 : b₂ - b₁ = 0 := by omega
        simp only [diff, h0, Nat.add_zero, Nat.cast_sub hge]; ring
      · have h0 : b₁ - b₂ = 0 := by omega
        simp only [diff, h0, Nat.zero_add, Nat.cast_sub (by omega : b₁ ≤ b₂)]; ring
    have hdiff_le : diff * diff * D * D ≤ A * A := by
      have hlt : (b₁ * b₁ + b₂ * b₂) * D * D < A * A := by omega
      have hle1 : diff * diff ≤ b₁ * b₁ + b₂ * b₂ := by
        by_cases hge : b₁ ≥ b₂
        · have h0 : b₂ - b₁ = 0 := by omega
          simp only [diff, h0, Nat.add_zero]
          have : b₁ - b₂ ≤ b₁ := Nat.sub_le b₁ b₂
          exact (Nat.mul_le_mul this this).trans (Nat.le_add_right _ _)
        · have h0 : b₁ - b₂ = 0 := by omega
          simp only [diff, h0, Nat.zero_add]
          have : b₂ - b₁ ≤ b₂ := Nat.sub_le b₂ b₁
          exact (Nat.mul_le_mul this this).trans (Nat.le_add_left _ _)
      have hmul : diff * diff * D * D ≤ (b₁ * b₁ + b₂ * b₂) * D * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_right D hle1)
      omega
    have hu1_eq : (u + 1) * 512 =
        (((A * A - diff * diff * D * D) * 512 : ℕ) : ℚ) / ((2 * b₁ * b₂ * D * D : ℕ) : ℚ) := by
      dsimp only [u, p₁, p₂]; rw [hAD', Nat.cast_mul, Nat.cast_sub hdiff_le]
      push_cast; rw [hdiff_sq]
      have hΔne : ΔP ≠ 0 := hΔ.ne'
      have hb1ne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb1_pos.ne'
      have hb2ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb2_pos.ne'
      field_simp [hDQ.ne', hΔne, hb1ne, hb2ne]; ring
    have hidx_eq : ((A * A - diff * diff * D * D) * 512) / (2 * b₁ * b₂ * D * D) = (⌊(u + 1) * 512⌋).toNat := by
      rw [hu1_eq, nat_div_eq_rat_floor_toNat (by positivity)]
    have hacos := (buildAcosTree_sound hacos hu1 hu2).1
    have huR : (u : ℝ) = ((aHi : ℝ) ^ 2 - (p₁ : ℝ) ^ 2 - (p₂ : ℝ) ^ 2) / (2 * (p₁ : ℝ) * (p₂ : ℝ)) := by
      dsimp [u]; push_cast; ring
    rw [huR] at hacos
    rw [hidx_eq]
    exact (Dyad.val_subLo_le _ nInvHi).trans (max_le_max_left 0 (by linarith))

lemma psiNPlusHiDyad_ge {n : ℕ} {nInvHi : Dyad} (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {aLo ΔP : ℚ} (haLo : 0 < aLo) (hΔ : 0 < ΔP) {A D : ℕ}
    (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aLo * (D : ℚ)) (b₁ b₂ : ℕ) :
    psiNPlus n (aLo : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((b₂ : ℚ) * ΔP : ℚ) : ℝ) ≤
      (psiNPlusHiDyad nInvHi (buildAcosTree acosCert) A D b₁ b₂).val := by
  set p₁ : ℚ := (b₁ : ℚ) * ΔP
  set p₂ : ℚ := (b₂ : ℚ) * ΔP
  have hDQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hAD' : aLo = (A : ℚ) / (D : ℚ) * ΔP := by field_simp [hDQ.ne']; linarith
  have hsum_iff : (b₁ + b₂) * D < A ↔ p₁ + p₂ < aLo := by
    rw [hAD']; dsimp only [p₁, p₂]
    have h1 : (b₁ : ℚ) * ΔP + (b₂ : ℚ) * ΔP = ((b₁ + b₂ : ℕ) : ℚ) * ΔP := by push_cast; ring
    rw [h1, mul_lt_mul_iff_left₀ hΔ, lt_div_iff₀ hDQ]; exact_mod_cast Iff.rfl
  have hb_iff : ∀ b : ℕ, A ≤ b * D ↔ aLo ≤ (b : ℚ) * ΔP := fun b => by
    rw [hAD', mul_le_mul_iff_left₀ hΔ, div_le_iff₀ hDQ]; exact_mod_cast Iff.rfl
  unfold psiNPlusHiDyad
  dsimp only
  by_cases h1 : (b₁ + b₂) * D < A
  · simp only [h1, ↓reduceIte]
    have hlt : (p₁ : ℝ) + (p₂ : ℝ) < (aLo : ℝ) := by exact_mod_cast (hsum_iff.mp h1)
    simp [psiNPlus, not_le.mpr hlt, Dyad.zero, Dyad.val]
  · simp only [h1, ↓reduceIte]
    set diff := (b₁ - b₂) + (b₂ - b₁)
    by_cases h2 : (A ≤ b₁ * D || A ≤ b₂ * D || A ≤ diff * D) = true
    · simp only [h2, ↓reduceIte]
      have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
      rw [hone]; unfold psiNPlus; split_ifs; exact min_le_left _ _; norm_num
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hsumQ : aLo ≤ p₁ + p₂ := not_lt.mp (mt hsum_iff.mpr h1)
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h2
      obtain ⟨⟨hb1A, hb2A⟩, hdiffA⟩ := h2
      have hp1A : p₁ < aLo := not_le.mp (mt (hb_iff b₁).mpr (not_le.mpr hb1A))
      have hp2A : p₂ < aLo := not_le.mp (mt (hb_iff b₂).mpr (not_le.mpr hb2A))
      have hdiff_eq : (diff : ℚ) * ΔP = |p₁ - p₂| := by
        by_cases hge : b₁ ≥ b₂
        · have h0 : b₂ - b₁ = 0 := by omega
          have hgeQ : (b₂ : ℚ) ≤ (b₁ : ℚ) := Nat.cast_le.mpr hge
          have hsub_nn : 0 ≤ (b₁ : ℚ) * ΔP - (b₂ : ℚ) * ΔP := sub_nonneg.mpr (mul_le_mul_of_nonneg_right hgeQ hΔ.le)
          simp only [diff, h0, Nat.add_zero, p₁, p₂, Nat.cast_sub hge, sub_mul, abs_of_nonneg hsub_nn]
        · have h0 : b₁ - b₂ = 0 := by omega
          have hltQ : (b₁ : ℚ) < (b₂ : ℚ) := Nat.cast_lt.mpr (by omega)
          have hsub_neg : (b₁ : ℚ) * ΔP - (b₂ : ℚ) * ΔP < 0 := sub_neg.mpr (mul_lt_mul_of_pos_right hltQ hΔ)
          simp only [diff, h0, Nat.zero_add, p₁, p₂, Nat.cast_sub (by omega : b₁ ≤ b₂), sub_mul, abs_of_neg hsub_neg, neg_sub]
      have habs : |p₁ - p₂| < aLo := by
        rw [← hdiff_eq]; exact not_le.mp (mt (hb_iff diff).mpr (not_le.mpr hdiffA))
      have hsumR : (aLo : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by exact_mod_cast hsumQ
      have hp1AR : (p₁ : ℝ) < (aLo : ℝ) := by exact_mod_cast hp1A
      have hp2AR : (p₂ : ℝ) < (aLo : ℝ) := by exact_mod_cast hp2A
      have habsR : |(p₁ : ℝ) - (p₂ : ℝ)| < (aLo : ℝ) := by exact_mod_cast habs
      unfold psiNPlus psiUp arcKernel
      simp only [hsumR, hp1AR, hp2AR, and_self, not_lt.mpr hsumR, not_le.mpr habsR, ↓reduceIte]
      set u : ℚ := (aLo * aLo - p₁ * p₁ - p₂ * p₂) / (2 * p₁ * p₂)
      have hp1_pos : 0 < p₁ := by linarith
      have hp2_pos : 0 < p₂ := by linarith
      have hb1_pos : 0 < b₁ := by by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp [p₁] at hp1_pos
      have hb2_pos : 0 < b₂ := by by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp [p₂] at hp2_pos
      have hu1 : -1 ≤ u := by
        have hden : 0 < 2 * p₁ * p₂ := by positivity
        rw [le_div_iff₀ hden]; have := abs_lt.mp habs; nlinarith
      have hu2 : u ≤ 1 := by
        have hden : 0 < 2 * p₁ * p₂ := by positivity
        rw [div_le_iff₀ hden]; nlinarith
      have hdiff_sq : (diff : ℚ) * (diff : ℚ) = ((b₁ : ℚ) - (b₂ : ℚ)) ^ 2 := by
        by_cases hge : b₁ ≥ b₂
        · have h0 : b₂ - b₁ = 0 := by omega
          simp only [diff, h0, Nat.add_zero, Nat.cast_sub hge]; ring
        · have h0 : b₁ - b₂ = 0 := by omega
          simp only [diff, h0, Nat.zero_add, Nat.cast_sub (by omega : b₁ ≤ b₂)]; ring
      have hdiff_le : diff * diff * D * D ≤ A * A := by
        have h1' : diff * D ≤ A := by omega
        have h2' := Nat.mul_le_mul h1' h1'
        linarith
      have hu1_eq : (u + 1) * 512 =
          (((A * A - diff * diff * D * D) * 512 : ℕ) : ℚ) / ((2 * b₁ * b₂ * D * D : ℕ) : ℚ) := by
        dsimp only [u, p₁, p₂]; rw [hAD', Nat.cast_mul, Nat.cast_sub hdiff_le]
        push_cast; rw [hdiff_sq]
        have hΔne : ΔP ≠ 0 := hΔ.ne'
        have hb1ne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb1_pos.ne'
        have hb2ne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb2_pos.ne'
        field_simp [hDQ.ne', hΔne, hb1ne, hb2ne]; ring
      have hidx_eq : ((A * A - diff * diff * D * D) * 512) / (2 * b₁ * b₂ * D * D) = (⌊(u + 1) * 512⌋).toNat := by
        rw [hu1_eq, nat_div_eq_rat_floor_toNat (by positivity)]
      have hacos := (buildAcosTree_sound hacos hu1 hu2).2
      have huR : (u : ℝ) = ((aLo : ℝ) ^ 2 - (p₁ : ℝ) ^ 2 - (p₂ : ℝ) ^ 2) / (2 * (p₁ : ℝ) * (p₂ : ℝ)) := by
        dsimp [u]; push_cast; ring
      rw [huR] at hacos
      have hs_ge : Real.arccos (((aLo : ℝ) ^ 2 - (p₁ : ℝ) ^ 2 - (p₂ : ℝ) ^ 2) / (2 * (p₁ : ℝ) * (p₂ : ℝ))) / Real.pi +
          1 / (n : ℝ) ≤ (((buildAcosTree acosCert).get (min 1023 (((A * A - diff * diff * D * D) * 512) / (2 * b₁ * b₂ * D * D)))).2.addHi 64 nInvHi).val := by
        rw [hidx_eq]
        exact (add_le_add hacos hnInv).trans (Dyad.val_le_addHi 64 _ _)
      split_ifs with hle1
      · exact (min_le_right _ _).trans hs_ge
      · simp only [Dyad.one, Dyad.val, Nat.cast_one, zpow_zero, mul_one]; exact min_le_left _ _

lemma sum2DLoInner_le {n : ℕ} {nInvHi halfMinusNLo : Dyad}
    (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    (hhalf : halfMinusNLo.val ≤ max 0 (1 / 2 - 1 / (n : ℝ)))
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {qTree sufTree : BinTree Dyad} {aHi ΔP : ℚ} (haHi : 0 < aHi) (hΔ : 0 < ΔP)
    {A D : ℕ} (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aHi * (D : ℚ)) {B_lo : ℕ}
    (hsuf : ∀ b < B_lo + 1, (sufTree.get b).val ≤ ∑ j ∈ Finset.Ico b (B_lo + 1), (qTree.get j).val)
    (b₁ : ℕ) :
    ∀ (rem b₂ : ℕ) (_hb : b₂ + rem = B_lo + 1) (acc : Dyad),
      (sum2DLoInner nInvHi halfMinusNLo (buildAcosTree acosCert) qTree sufTree A D B_lo b₁ rem b₂ acc).val ≤
        acc.val + ∑ j ∈ Finset.Ico b₂ (B_lo + 1),
          (qTree.get j).val * psiNMinus n (aHi : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((j : ℚ) * ΔP : ℚ) : ℝ)
  | 0, b₂, hb, acc => by
    have : b₂ = B_lo + 1 := by omega
    subst this; simp [sum2DLoInner]
  | rem + 1, b₂, hb, acc => by
    unfold sum2DLoInner
    dsimp only
    by_cases hsq : A * A ≤ (b₁ * b₁ + b₂ * b₂) * D * D
    · simp only [hsq, ↓reduceIte]
      have h1 := Dyad.val_addLo_le 64 acc ((sufTree.get b₂).mulLo 64 halfMinusNLo)
      have h2 := (Dyad.val_mulLo_le 64 (sufTree.get b₂) halfMinusNLo).trans
        (mul_le_mul_of_nonneg_right (hsuf b₂ (by omega)) halfMinusNLo.val_nonneg)
      rw [Finset.sum_mul] at h2
      have h3 : (∑ j ∈ Finset.Ico b₂ (B_lo + 1), (qTree.get j).val * halfMinusNLo.val) ≤
          ∑ j ∈ Finset.Ico b₂ (B_lo + 1),
            (qTree.get j).val * psiNMinus n (aHi : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((j : ℚ) * ΔP : ℚ) : ℝ) := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Dyad.val_nonneg _)
        have hjb : b₂ ≤ j := (Finset.mem_Ico.mp hj).1
        have hsq_j : A * A ≤ (b₁ * b₁ + j * j) * D * D := by
          have hj2 : b₂ * b₂ ≤ j * j := Nat.mul_le_mul hjb hjb
          have h1' : (b₁ * b₁ + b₂ * b₂) * D * D ≤ (b₁ * b₁ + j * j) * D * D :=
            Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (Nat.add_le_add_left hj2 _))
          omega
        have hsum_j : ¬ (b₁ + j) * D < A := by
          intro hlt
          have h1' : (b₁ + j) * D * ((b₁ + j) * D) < A * A := Nat.mul_lt_mul'' hlt hlt
          have h2' : (b₁ * b₁ + j * j) * D * D ≤ (b₁ + j) * D * ((b₁ + j) * D) := by
            have : (b₁ * b₁ + j * j) * D * D + 2 * b₁ * j * D * D = (b₁ + j) * D * ((b₁ + j) * D) := by ring
            omega
          omega
        have hpsi := psiNMinusLoDyad_le hnInv hhalf hacos haHi hΔ hD hAD b₁ j
        unfold psiNMinusLoDyad at hpsi
        simp only [hsum_j, hsq_j, ↓reduceIte] at hpsi
        exact hpsi
      linarith
    · simp only [hsq, ↓reduceIte]
      set acc' := if (qTree.get b₂).m == 0 || ((b₁ + b₂) * D < A) then acc
        else acc.addLo 64 ((qTree.get b₂).mulLo 64 (psiNMinusLoDyad nInvHi halfMinusNLo (buildAcosTree acosCert) A D b₁ b₂))
      have hih := sum2DLoInner_le hnInv hhalf hacos haHi hΔ hD hAD hsuf b₁ rem (b₂ + 1) (by omega) acc'
      have hico : Finset.Ico b₂ (B_lo + 1) = insert b₂ (Finset.Ico (b₂ + 1) (B_lo + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have hacc' : acc'.val ≤ acc.val + (qTree.get b₂).val *
          psiNMinus n (aHi : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((b₂ : ℚ) * ΔP : ℚ) : ℝ) := by
        dsimp only [acc']; split_ifs
        · exact le_add_of_nonneg_right (mul_nonneg (Dyad.val_nonneg _) (psiNMinus_nonneg _ _ _ _))
        · have h1 := Dyad.val_addLo_le 64 acc ((qTree.get b₂).mulLo 64 (psiNMinusLoDyad nInvHi halfMinusNLo (buildAcosTree acosCert) A D b₁ b₂))
          have h2 := (Dyad.val_mulLo_le 64 (qTree.get b₂) (psiNMinusLoDyad nInvHi halfMinusNLo (buildAcosTree acosCert) A D b₁ b₂)).trans
            (mul_le_mul_of_nonneg_left (psiNMinusLoDyad_le hnInv hhalf hacos haHi hΔ hD hAD b₁ b₂) (qTree.get b₂).val_nonneg)
          linarith
      linarith

lemma sum2DLoOuter_le {n : ℕ} {nInvHi halfMinusNLo : Dyad}
    (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    (hhalf : halfMinusNLo.val ≤ max 0 (1 / 2 - 1 / (n : ℝ)))
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {qTree sufTree : BinTree Dyad} {aHi ΔP : ℚ} (haHi : 0 < aHi) (hΔ : 0 < ΔP)
    {A D : ℕ} (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aHi * (D : ℚ)) {B_lo : ℕ}
    (hsuf : ∀ b < B_lo + 1, (sufTree.get b).val ≤ ∑ j ∈ Finset.Ico b (B_lo + 1), (qTree.get j).val) :
    ∀ (rem b₁ : ℕ) (_hb : b₁ + rem = B_lo + 1) (acc : Dyad),
      (sum2DLoOuter nInvHi halfMinusNLo (buildAcosTree acosCert) qTree sufTree A D B_lo rem b₁ acc).val ≤
        acc.val + ∑ i ∈ Finset.Ico b₁ (B_lo + 1), (qTree.get i).val *
          ∑ j ∈ Finset.range (B_lo + 1),
            (qTree.get j).val * psiNMinus n (aHi : ℝ) (((i : ℚ) * ΔP : ℚ) : ℝ) (((j : ℚ) * ΔP : ℚ) : ℝ)
  | 0, b₁, hb, acc => by
    have : b₁ = B_lo + 1 := by omega
    subst this; simp [sum2DLoOuter]
  | rem + 1, b₁, hb, acc => by
    unfold sum2DLoOuter
    dsimp only
    set inner := sum2DLoInner nInvHi halfMinusNLo (buildAcosTree acosCert) qTree sufTree A D B_lo b₁ (B_lo + 1) 0 Dyad.zero
    set acc' := if (qTree.get b₁).m == 0 then acc else acc.addLo 64 ((qTree.get b₁).mulLo 64 inner)
    have hih := sum2DLoOuter_le hnInv hhalf hacos haHi hΔ hD hAD hsuf rem (b₁ + 1) (by omega) acc'
    have hico : Finset.Ico b₁ (B_lo + 1) = insert b₁ (Finset.Ico (b₁ + 1) (B_lo + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have hacc' : acc'.val ≤ acc.val + (qTree.get b₁).val *
        ∑ j ∈ Finset.range (B_lo + 1),
          (qTree.get j).val * psiNMinus n (aHi : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((j : ℚ) * ΔP : ℚ) : ℝ) := by
      dsimp only [acc']; split_ifs
      · exact le_add_of_nonneg_right (mul_nonneg (Dyad.val_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Dyad.val_nonneg _) (psiNMinus_nonneg _ _ _ _)))
      · have h1 := Dyad.val_addLo_le 64 acc ((qTree.get b₁).mulLo 64 inner)
        have hin := sum2DLoInner_le hnInv hhalf hacos haHi hΔ hD hAD hsuf b₁ (B_lo + 1) 0 (by omega) Dyad.zero
        have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
        rw [hzero, zero_add, Nat.Ico_zero_eq_range] at hin
        have h2 := (Dyad.val_mulLo_le 64 (qTree.get b₁) inner).trans
          (mul_le_mul_of_nonneg_left hin (qTree.get b₁).val_nonneg)
        linarith
    change (sum2DLoOuter nInvHi halfMinusNLo (buildAcosTree acosCert) qTree sufTree A D B_lo rem (b₁ + 1) acc').val ≤ _
    exact hih.trans (by linarith)

lemma sum2DHiInner_ge {n w wr : ℕ} {nInvHi : Dyad} (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {qTree sufTree : BinTree Dyad} {aLo ΔP : ℚ} (haLo : 0 < aLo) (hΔ : 0 < ΔP)
    {A D : ℕ} (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aLo * (D : ℚ)) {B_hi : ℕ}
    (hsuf : ∀ b < B_hi + 2, (∑ j ∈ Finset.Ico b (B_hi + 2), (qTree.get j).val) ≤ (sufTree.get b).val)
    (b₁ : ℕ) :
    let ptHi : ℕ → ℝ := fun b => if b ≤ B_hi then (((b : ℚ) * ΔP : ℚ) : ℝ) else ((w * wr : ℕ) : ℝ)
    ∀ (rem b₂ : ℕ) (_hb : b₂ + rem = B_hi + 2) (acc : Dyad),
      acc.val + (∑ j ∈ Finset.Ico b₂ (B_hi + 2), (qTree.get j).val * psiNPlus n (aLo : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (ptHi j)) ≤
        (sum2DHiInner nInvHi (buildAcosTree acosCert) qTree sufTree A D B_hi b₁ rem b₂ acc).val
  | 0, b₂, hb, acc => by
    have : b₂ = B_hi + 2 := by omega
    subst this; simp [sum2DHiInner]
  | rem + 1, b₂, hb, acc => by
    let ptHi : ℕ → ℝ := fun b => if b ≤ B_hi then (((b : ℚ) * ΔP : ℚ) : ℝ) else ((w * wr : ℕ) : ℝ)
    unfold sum2DHiInner
    dsimp only
    have hpsi_le1 : ∀ x y : ℝ, psiNPlus n (aLo : ℝ) x y ≤ 1 := fun x y => by
      unfold psiNPlus; split_ifs; exact min_le_left _ _; norm_num
    by_cases hstop : b₂ > B_hi || A ≤ b₂ * D
    · simp only [hstop, ↓reduceIte]
      have h1 := Dyad.val_le_addHi 64 acc (sufTree.get b₂)
      have h2 := hsuf b₂ (by omega)
      have h3 : (∑ j ∈ Finset.Ico b₂ (B_hi + 2), (qTree.get j).val * psiNPlus n (aLo : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (ptHi j)) ≤
          ∑ j ∈ Finset.Ico b₂ (B_hi + 2), (qTree.get j).val :=
        Finset.sum_le_sum fun j _ => by nlinarith [hpsi_le1 (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (ptHi j), (qTree.get j).val_nonneg]
      linarith
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hstop
      obtain ⟨hb2_le, _⟩ := hstop
      set acc' := if (qTree.get b₂).m == 0 || ((b₁ + b₂) * D < A) then acc
        else acc.addHi 64 ((qTree.get b₂).mulHi 64 (psiNPlusHiDyad nInvHi (buildAcosTree acosCert) A D b₁ b₂))
      have hih := sum2DHiInner_ge (w := w) (wr := wr) hnInv hacos haLo hΔ hD hAD hsuf b₁ rem (b₂ + 1) (by omega) acc'
      have hico : Finset.Ico b₂ (B_hi + 2) = insert b₂ (Finset.Ico (b₂ + 1) (B_hi + 2)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      simp only [hb2_le, ↓reduceIte]
      have hacc' : acc.val + (qTree.get b₂).val * psiNPlus n (aLo : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((b₂ : ℚ) * ΔP : ℚ) : ℝ) ≤ acc'.val := by
        dsimp only [acc']; split_ifs with hskip
        · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip
          rcases hskip with hm0 | hlt
          · have : (qTree.get b₂).val = 0 := by simp [Dyad.val, hm0]
            rw [this, zero_mul, add_zero]
          · have hltQ : (b₁ : ℚ) * ΔP + (b₂ : ℚ) * ΔP < aLo := by
              have hDQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
              have hAD' : aLo = (A : ℚ) / (D : ℚ) * ΔP := by field_simp [hDQ.ne']; linarith
              rw [hAD']
              have h1 : (b₁ : ℚ) * ΔP + (b₂ : ℚ) * ΔP = ((b₁ + b₂ : ℕ) : ℚ) * ΔP := by push_cast; ring
              rw [h1, mul_lt_mul_iff_left₀ hΔ, lt_div_iff₀ hDQ]; exact_mod_cast hlt
            have hnot : ¬ (aLo : ℝ) ≤ (((b₁ : ℚ) * ΔP : ℚ) : ℝ) + (((b₂ : ℚ) * ΔP : ℚ) : ℝ) := by
              have hltR : (((b₁ : ℚ) * ΔP + (b₂ : ℚ) * ΔP : ℚ) : ℝ) < (aLo : ℝ) := Rat.cast_lt.mpr hltQ
              simpa only [Rat.cast_add] using not_le.mpr hltR
            have h0 : psiNPlus n (aLo : ℝ) (((b₁ : ℚ) * ΔP : ℚ) : ℝ) (((b₂ : ℚ) * ΔP : ℚ) : ℝ) = 0 := by
              simp only [psiNPlus, hnot, ↓reduceIte]
            rw [h0, mul_zero, add_zero]
        · set psiD := psiNPlusHiDyad nInvHi (buildAcosTree acosCert) A D b₁ b₂
          set prodD := (qTree.get b₂).mulHi 64 psiD
          have hpsi := psiNPlusHiDyad_ge hnInv hacos haLo hΔ hD hAD b₁ b₂
          have h1 := (mul_le_mul_of_nonneg_left hpsi (qTree.get b₂).val_nonneg).trans
            (Dyad.val_le_mulHi 64 (qTree.get b₂) psiD)
          exact (add_le_add (le_refl acc.val) h1).trans (Dyad.val_le_addHi 64 acc prodD)
      change _ ≤ (sum2DHiInner nInvHi (buildAcosTree acosCert) qTree sufTree A D B_hi b₁ rem (b₂ + 1) acc').val
      exact (by linarith : acc.val + _ ≤ acc'.val + _).trans hih

lemma sum2DHiOuter_ge {n w wr : ℕ} {nInvHi : Dyad} (hnInv : 1 / (n : ℝ) ≤ nInvHi.val)
    {acosCert : AcosTableCert} (hacos : verifyAcosTable acosCert = true)
    {qTree sufTree : BinTree Dyad} {aLo ΔP : ℚ} (haLo : 0 < aLo) (hΔ : 0 < ΔP)
    {A D : ℕ} (hD : 0 < D) (hAD : (A : ℚ) * ΔP = aLo * (D : ℚ)) {B_hi : ℕ}
    (hsuf : ∀ b < B_hi + 2, (∑ j ∈ Finset.Ico b (B_hi + 2), (qTree.get j).val) ≤ (sufTree.get b).val) :
    let ptHi : ℕ → ℝ := fun b => if b ≤ B_hi then (((b : ℚ) * ΔP : ℚ) : ℝ) else ((w * wr : ℕ) : ℝ)
    ∀ (rem b₁ : ℕ) (_hb : b₁ + rem = B_hi + 2) (acc : Dyad),
      acc.val + (∑ i ∈ Finset.Ico b₁ (B_hi + 2), (qTree.get i).val *
        ∑ j ∈ Finset.range (B_hi + 2), (qTree.get j).val * psiNPlus n (aLo : ℝ) (ptHi i) (ptHi j)) ≤
        (sum2DHiOuter nInvHi (buildAcosTree acosCert) qTree sufTree A D B_hi rem b₁ acc).val
  | 0, b₁, hb, acc => by
    have : b₁ = B_hi + 2 := by omega
    subst this; simp [sum2DHiOuter]
  | rem + 1, b₁, hb, acc => by
    let ptHi : ℕ → ℝ := fun b => if b ≤ B_hi then (((b : ℚ) * ΔP : ℚ) : ℝ) else ((w * wr : ℕ) : ℝ)
    unfold sum2DHiOuter
    dsimp only
    have hpsi_le1 : ∀ x y : ℝ, psiNPlus n (aLo : ℝ) x y ≤ 1 := fun x y => by
      unfold psiNPlus; split_ifs; exact min_le_left _ _; norm_num
    set inner := sum2DHiInner nInvHi (buildAcosTree acosCert) qTree sufTree A D B_hi b₁ (B_hi + 2) 0 Dyad.zero
    set acc' := if (qTree.get b₁).m == 0 then acc
      else if b₁ > B_hi || A ≤ b₁ * D then acc.addHi 64 ((qTree.get b₁).mulHi 64 (sufTree.get 0))
      else acc.addHi 64 ((qTree.get b₁).mulHi 64 inner)
    have hih := sum2DHiOuter_ge (w := w) (wr := wr) hnInv hacos haLo hΔ hD hAD hsuf rem (b₁ + 1) (by omega) acc'
    have hico : Finset.Ico b₁ (B_hi + 2) = insert b₁ (Finset.Ico (b₁ + 1) (B_hi + 2)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    have hacc' : acc.val + (qTree.get b₁).val *
        (∑ j ∈ Finset.range (B_hi + 2), (qTree.get j).val * psiNPlus n (aLo : ℝ) (ptHi b₁) (ptHi j)) ≤ acc'.val := by
      dsimp only [acc']; split_ifs with hm0 hge
      · simp only [beq_iff_eq] at hm0
        have : (qTree.get b₁).val = 0 := by simp [Dyad.val, hm0]
        rw [this, zero_mul, add_zero]
      · have hs0 := hsuf 0 (by omega)
        rw [Nat.Ico_zero_eq_range] at hs0
        have hsum1 : (∑ j ∈ Finset.range (B_hi + 2), (qTree.get j).val * psiNPlus n (aLo : ℝ) (ptHi b₁) (ptHi j)) ≤
            (sufTree.get 0).val :=
          (Finset.sum_le_sum fun j _ => by nlinarith [hpsi_le1 (ptHi b₁) (ptHi j), (qTree.get j).val_nonneg]).trans hs0
        have h1 := (mul_le_mul_of_nonneg_left hsum1 (qTree.get b₁).val_nonneg).trans (Dyad.val_le_mulHi 64 (qTree.get b₁) (sufTree.get 0))
        exact (add_le_add (le_refl acc.val) h1).trans (Dyad.val_le_addHi 64 acc ((qTree.get b₁).mulHi 64 (sufTree.get 0)))
      · have hnot1 : ¬ b₁ > B_hi := fun h => hge (by simp [h])
        have hb1_le : b₁ ≤ B_hi := by omega
        have hpt : ptHi b₁ = (((b₁ : ℚ) * ΔP : ℚ) : ℝ) := by dsimp [ptHi]; simp [hb1_le]
        rw [hpt]
        have hin := sum2DHiInner_ge (w := w) (wr := wr) hnInv hacos haLo hΔ hD hAD hsuf b₁
          (B_hi + 2) 0 (by omega) Dyad.zero
        have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
        rw [hzero, zero_add, Nat.Ico_zero_eq_range] at hin
        have h1 := (mul_le_mul_of_nonneg_left hin (qTree.get b₁).val_nonneg).trans (Dyad.val_le_mulHi 64 (qTree.get b₁) inner)
        exact (add_le_add (le_refl acc.val) h1).trans (Dyad.val_le_addHi 64 acc ((qTree.get b₁).mulHi 64 inner))
    change _ ≤ (sum2DHiOuter nInvHi (buildAcosTree acosCert) qTree sufTree A D B_hi rem (b₁ + 1) acc').val
    exact (by linarith : acc.val + _ ≤ acc'.val + _).trans hih

lemma rat_cross_mul {a Δ : ℚ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((a.num.toNat * Δ.den : ℕ) : ℚ) * Δ = a * ((Δ.num.toNat * a.den : ℕ) : ℚ) := by
  have h1 : ((a.num.toNat : ℕ) : ℚ) = (a.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)
  have h2 : ((Δ.num.toNat : ℕ) : ℚ) = (Δ.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hΔ)
  push_cast; rw [h1, h2]
  have ha_mul : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have hΔ_mul : Δ * (Δ.den : ℚ) = (Δ.num : ℚ) := Rat.mul_den_eq_num Δ
  calc (a.num : ℚ) * (Δ.den : ℚ) * Δ
      = (a.num : ℚ) * (Δ * (Δ.den : ℚ)) := by ring
    _ = (a * (a.den : ℚ)) * (Δ.num : ℚ) := by rw [hΔ_mul, ← ha_mul]
    _ = a * ((Δ.num : ℚ) * (a.den : ℚ)) := by ring

lemma zipGridLo_eq_ofFn :
    ∀ (rs : List ℚ) (fs : List Dyad), rs.length = fs.length → 1 ≤ rs.length →
      (zipGridLo rs fs).length = rs.length ∧
      ∀ k < rs.length, (zipGridLo rs fs).getD k (0, Dyad.zero) =
        (rs.getD k 0, if k < rs.length - 1 then (fs.getD k Dyad.zero).subLo (fs.getD (k + 1) Dyad.zero)
          else fs.getD (rs.length - 1) Dyad.zero)
  | [], _, _, h1 => by simp at h1
  | [_], [f0], _, _ => ⟨by simp [zipGridLo], fun k hk => by
      have : k = 0 := by simp at hk; omega
      subst this; simp [zipGridLo]⟩
  | [r0], [], hlen, _ => by simp at hlen
  | [r0], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen
  | r0 :: r1 :: rRest, f0 :: f1 :: fRest, hlen, _ => by
    have hlen' : (r1 :: rRest).length = (f1 :: fRest).length := by simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨hl, hg⟩ := zipGridLo_eq_ofFn (r1 :: rRest) (f1 :: fRest) hlen' (by simp)
    refine ⟨by simp [zipGridLo, hl], fun k hk => ?_⟩
    cases k with
    | zero => simp [zipGridLo]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < (r1 :: rRest).length := by simp; omega
      have hsub := hg k' hk'
      simp only [zipGridLo, List.getD_cons_succ, List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      have hiff : k' + 1 < rRest.length + 1 ↔ k' < rRest.length := by omega
      simp only [hiff]
      exact hsub

lemma zipGridHi_eq_ofFn (w : ℕ) :
    ∀ (rs : List ℚ) (fs : List Dyad), rs.length = fs.length → 1 ≤ rs.length →
      (zipGridHi w rs fs).length = rs.length ∧
      ∀ k < rs.length, (zipGridHi w rs fs).getD k (0, Dyad.zero) =
        (if k < rs.length - 1 then rs.getD (k + 1) 0 else (w : ℚ),
         if k < rs.length - 1 then (fs.getD k Dyad.zero).subHi 64 (fs.getD (k + 1) Dyad.zero)
          else fs.getD (rs.length - 1) Dyad.zero)
  | [], _, _, h1 => by simp at h1
  | [_], [f0], _, _ => ⟨by simp [zipGridHi], fun k hk => by
      have : k = 0 := by simp at hk; omega
      subst this; simp [zipGridHi]⟩
  | [r0], [], hlen, _ => by simp at hlen
  | [r0], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen
  | r0 :: r1 :: rRest, f0 :: f1 :: fRest, hlen, _ => by
    have hlen' : (r1 :: rRest).length = (f1 :: fRest).length := by simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨hl, hg⟩ := zipGridHi_eq_ofFn w (r1 :: rRest) (f1 :: fRest) hlen' (by simp)
    refine ⟨by simp [zipGridHi, hl], fun k hk => ?_⟩
    cases k with
    | zero => simp [zipGridHi]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < (r1 :: rRest).length := by simp; omega
      have hsub := hg k' hk'
      simp only [zipGridHi, List.getD_cons_succ, List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      have hiff : k' + 1 < rRest.length + 1 ↔ k' < rRest.length := by omega
      simp only [hiff]
      exact hsub

lemma binProdLoListInner_eq (B_lo : ℕ) (ΔP x : ℚ) (mW : Dyad)
    (rWr : Array ℚ) (FLWr : Array Dyad) (Mwr : ℕ) :
    ∀ (ys : List (ℚ × Dyad)) (j : ℕ) (t : BinTree Dyad),
      (∀ k < ys.length, ys.getD k (0, Dyad.zero) = (rWr.getD (j + k) 0, gridMassLo FLWr Mwr (j + k))) →
      binProdLoListInner B_lo ΔP x mW ys t = binProdLoInner B_lo ΔP x mW rWr FLWr Mwr ys.length j t
  | [], _, _, _ => rfl
  | (y, mWr) :: rest, j, t, h => by
    have h0 : (y, mWr) = (rWr.getD j 0, gridMassLo FLWr Mwr j) := by simpa using h 0 (by simp)
    obtain ⟨hy, hm⟩ := Prod.mk.inj h0
    subst hy; subst hm
    simp only [binProdLoListInner, binProdLoInner, List.length_cons]
    refine binProdLoListInner_eq B_lo ΔP x mW rWr FLWr Mwr rest (j + 1) _ (fun k hk => ?_)
    have := h (k + 1) (by simp; omega)
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

lemma binProdLoListOuter_eq (B_lo : ℕ) (ΔP : ℚ)
    (rW : Array ℚ) (FLW : Array Dyad) (Mw : ℕ)
    (rWr : Array ℚ) (FLWr : Array Dyad) (Mwr : ℕ) (ys : List (ℚ × Dyad))
    (hys_len : ys.length = Mwr + 1)
    (hys : ∀ k < ys.length, ys.getD k (0, Dyad.zero) = (rWr.getD k 0, gridMassLo FLWr Mwr k)) :
    ∀ (xs : List (ℚ × Dyad)) (i : ℕ) (t : BinTree Dyad),
      (∀ k < xs.length, xs.getD k (0, Dyad.zero) = (rW.getD (i + k) 0, gridMassLo FLW Mw (i + k))) →
      binProdLoListOuter B_lo ΔP ys xs t = binProdLoOuter B_lo ΔP rW FLW Mw rWr FLWr Mwr xs.length i t
  | [], _, _, _ => rfl
  | (x, mW) :: rest, i, t, h => by
    have h0 : (x, mW) = (rW.getD i 0, gridMassLo FLW Mw i) := by simpa using h 0 (by simp)
    obtain ⟨hx, hm⟩ := Prod.mk.inj h0
    subst hx; subst hm
    simp only [binProdLoListOuter, binProdLoOuter, List.length_cons]
    have hin : binProdLoListInner B_lo ΔP (rW.getD i 0) (gridMassLo FLW Mw i) ys t =
        binProdLoInner B_lo ΔP (rW.getD i 0) (gridMassLo FLW Mw i) rWr FLWr Mwr (Mwr + 1) 0 t := by
      rw [← hys_len]
      exact binProdLoListInner_eq B_lo ΔP _ _ rWr FLWr Mwr ys 0 t (fun k hk => by simpa using hys k hk)
    rw [hin]
    refine binProdLoListOuter_eq B_lo ΔP rW FLW Mw rWr FLWr Mwr ys hys_len hys rest (i + 1) _ (fun k hk => ?_)
    have := h (k + 1) (by simp; omega)
    simpa [show i + (k + 1) = i + 1 + k by omega] using this

lemma binProdHiListInner_eq (B_hi wr : ℕ) (ΔP x : ℚ) (mW : Dyad)
    (rWr : Array ℚ) (FHWr : Array Dyad) (Mwr : ℕ) :
    ∀ (ys : List (ℚ × Dyad)) (j : ℕ) (t : BinTree Dyad),
      (∀ k < ys.length, ys.getD k (0, Dyad.zero) = (gridPtHiQ wr rWr Mwr (j + k), gridMassHi FHWr Mwr (j + k))) →
      binProdHiListInner B_hi ΔP x mW ys t = binProdHiInner B_hi wr ΔP x mW rWr FHWr Mwr ys.length j t
  | [], _, _, _ => rfl
  | (y, mWr) :: rest, j, t, h => by
    have h0 : (y, mWr) = (gridPtHiQ wr rWr Mwr j, gridMassHi FHWr Mwr j) := by simpa using h 0 (by simp)
    obtain ⟨hy, hm⟩ := Prod.mk.inj h0
    subst hy; subst hm
    simp only [binProdHiListInner, binProdHiInner, List.length_cons]
    refine binProdHiListInner_eq B_hi wr ΔP x mW rWr FHWr Mwr rest (j + 1) _ (fun k hk => ?_)
    have := h (k + 1) (by simp; omega)
    simpa [show j + (k + 1) = j + 1 + k by omega] using this

lemma binProdHiListOuter_eq (B_hi w wr : ℕ) (ΔP : ℚ)
    (rW : Array ℚ) (FHW : Array Dyad) (Mw : ℕ)
    (rWr : Array ℚ) (FHWr : Array Dyad) (Mwr : ℕ) (ys : List (ℚ × Dyad))
    (hys_len : ys.length = Mwr + 1)
    (hys : ∀ k < ys.length, ys.getD k (0, Dyad.zero) = (gridPtHiQ wr rWr Mwr k, gridMassHi FHWr Mwr k)) :
    ∀ (xs : List (ℚ × Dyad)) (i : ℕ) (t : BinTree Dyad),
      (∀ k < xs.length, xs.getD k (0, Dyad.zero) = (gridPtHiQ w rW Mw (i + k), gridMassHi FHW Mw (i + k))) →
      binProdHiListOuter B_hi ΔP ys xs t = binProdHiOuter B_hi w wr ΔP rW FHW Mw rWr FHWr Mwr xs.length i t
  | [], _, _, _ => rfl
  | (x, mW) :: rest, i, t, h => by
    have h0 : (x, mW) = (gridPtHiQ w rW Mw i, gridMassHi FHW Mw i) := by simpa using h 0 (by simp)
    obtain ⟨hx, hm⟩ := Prod.mk.inj h0
    subst hx; subst hm
    simp only [binProdHiListOuter, binProdHiOuter, List.length_cons]
    have hin : binProdHiListInner B_hi ΔP (gridPtHiQ w rW Mw i) (gridMassHi FHW Mw i) ys t =
        binProdHiInner B_hi wr ΔP (gridPtHiQ w rW Mw i) (gridMassHi FHW Mw i) rWr FHWr Mwr (Mwr + 1) 0 t := by
      rw [← hys_len]
      exact binProdHiListInner_eq B_hi wr ΔP _ _ rWr FHWr Mwr ys 0 t (fun k hk => by simpa using hys k hk)
    rw [hin]
    refine binProdHiListOuter_eq B_hi w wr ΔP rW FHW Mw rWr FHWr Mwr ys hys_len hys rest (i + 1) _ (fun k hk => ?_)
    have := h (k + 1) (by simp; omega)
    simpa [show i + (k + 1) = i + 1 + k by omega] using this

/-- Master soundness theorem for `verifyCyclic2D`:
given certified single-factor survival bounds on `rW` and `rWr`, proves
`lCycLo ≤ probCyclic n w wr f (threshA n w wr η) ≤ uCycHi`. -/
theorem verifyCyclic2D_sound (acosCert : AcosTableCert) (cert : Cyclic2DCert)
    [Fact (Nat.Prime cert.n)] {f : ZMod cert.n} (hf : f ≠ 0)
    (hacos : verifyAcosTable acosCert = true)
    (hFLW : ∀ i : Fin cert.rW.size, (cert.FLW.getD i.val Dyad.zero).val ≤
      probSingle cert.n cert.w (fun S => (cert.rW.getD i.val 0 : ℝ) ≤ ‖fourierCoeff cert.n f S‖))
    (hFHW : ∀ i : Fin cert.rW.size,
      probSingle cert.n cert.w (fun S => (cert.rW.getD i.val 0 : ℝ) ≤ ‖fourierCoeff cert.n f S‖) ≤
      (cert.FHW.getD i.val Dyad.zero).val)
    (hFLWr : ∀ j : Fin cert.rWr.size, (cert.FLWr.getD j.val Dyad.zero).val ≤
      probSingle cert.n cert.wr (fun S => (cert.rWr.getD j.val 0 : ℝ) ≤ ‖fourierCoeff cert.n f S‖))
    (hFHWr : ∀ j : Fin cert.rWr.size,
      probSingle cert.n cert.wr (fun S => (cert.rWr.getD j.val 0 : ℝ) ≤ ‖fourierCoeff cert.n f S‖) ≤
      (cert.FHWr.getD j.val Dyad.zero).val)
    (hcert : verifyCyclic2D acosCert cert = true) :
    cert.lCycLo.val ≤ probCyclic cert.n cert.w cert.wr f (threshA cert.n cert.w cert.wr (cert.η : ℝ)) ∧
    probCyclic cert.n cert.w cert.wr f (threshA cert.n cert.w cert.wr (cert.η : ℝ)) ≤ cert.uCycHi.val := by
  unfold verifyCyclic2D at hcert
  dsimp only at hcert
  split_ifs at hcert with hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hw⟩, hwr⟩, hη⟩, haLo⟩, haLoHi⟩, hΔ⟩, hBlo⟩, hBhi⟩, haLoW⟩, ⟨ha1, ha2⟩⟩, ⟨hgridW, hgridWr⟩⟩ := hpre
  obtain ⟨hloOk, hhiOk⟩ := hcert
  have hn_pos : 0 < cert.n := by omega
  have haLoR : (0 : ℝ) < (cert.aLo : ℝ) := by exact_mod_cast haLo
  have haHiR : (0 : ℝ) < (cert.aHi : ℝ) := by exact_mod_cast (lt_of_lt_of_le haLo haLoHi)
  have hΔR : (0 : ℝ) < (cert.ΔP : ℝ) := by exact_mod_cast hΔ
  -- 1. Threshold enclosure `aLo ≤ threshA ≤ aHi`
  have ha_encl : (cert.aLo : ℝ) ≤ threshA cert.n cert.w cert.wr (cert.η : ℝ) ∧
      threshA cert.n cert.w cert.wr (cert.η : ℝ) ≤ (cert.aHi : ℝ) := by
    unfold threshA varSingle
    have hn1 : ((cert.n - 1 : ℕ) : ℝ) = (cert.n : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ cert.n); simpa using this
    have hnw : ((cert.n - cert.w : ℕ) : ℝ) = (cert.n : ℝ) - (cert.w : ℝ) := Nat.cast_sub hw
    have hnwr : ((cert.n - cert.wr : ℕ) : ℝ) = (cert.n : ℝ) - (cert.wr : ℝ) := Nat.cast_sub hwr
    have h1 : ((cert.aLo * cert.aLo : ℚ) : ℝ) ≤
        ((2 * ((cert.w : ℚ) * ((cert.n - cert.w : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) *
          ((cert.wr : ℚ) * ((cert.n - cert.wr : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) * cert.η : ℚ) : ℝ) := by
      exact_mod_cast ha1
    have h2 : ((2 * ((cert.w : ℚ) * ((cert.n - cert.w : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) *
          ((cert.wr : ℚ) * ((cert.n - cert.wr : ℕ) : ℚ) / ((cert.n - 1 : ℕ) : ℚ)) * cert.η : ℚ) : ℝ) ≤
        ((cert.aHi * cert.aHi : ℚ) : ℝ) := by exact_mod_cast ha2
    push_cast [hn1, hnw, hnwr] at h1 h2
    exact ⟨sqrt_ge_of_sq_le haLoR.le (by linarith [sq (cert.aLo : ℝ)]),
           sqrt_le_of_le_sq haHiR.le (by linarith [sq (cert.aHi : ℝ)])⟩
  -- 2. Build radial grid measures via `radial_grid_measures_dom`
  obtain ⟨hszW, hFLWsz, hFHWsz, hrW0, hrWEnd, _, _, hFLW_anti, hrW_mono⟩ := checkRadialArrays_spec hgridW
  obtain ⟨hszWr, hFLWrsz, hFHWrsz, hrWr0, hrWrEnd, _, _, hFLWr_anti, hrWr_mono⟩ := checkRadialArrays_spec hgridWr
  set Mw := cert.rW.size - 1
  set Mwr := cert.rWr.size - 1
  let rWfn : Fin (Mw + 1) → ℝ := fun k => (cert.rW.getD k.val 0 : ℝ)
  let rWrfn : Fin (Mwr + 1) → ℝ := fun k => (cert.rWr.getD k.val 0 : ℝ)
  let mLoWfn : Fin (Mw + 1) → ℝ := fun k => (gridMassLo cert.FLW Mw k.val).val
  let mHiWfn : Fin (Mw + 1) → ℝ := fun k => (gridMassHi cert.FHW Mw k.val).val
  let mLoWrfn : Fin (Mwr + 1) → ℝ := fun k => (gridMassLo cert.FLWr Mwr k.val).val
  let mHiWrfn : Fin (Mwr + 1) → ℝ := fun k => (gridMassHi cert.FHWr Mwr k.val).val
  have hrW_mono' : StrictMono rWfn := fun a b hab =>
    hrW_mono (show (⟨a.val, by omega⟩ : Fin cert.rW.size) < ⟨b.val, by omega⟩ from hab)
  have hrWr_mono' : StrictMono rWrfn := fun a b hab =>
    hrWr_mono (show (⟨a.val, by omega⟩ : Fin cert.rWr.size) < ⟨b.val, by omega⟩ from hab)
  have hrW_zero : rWfn ⟨0, Nat.zero_lt_succ Mw⟩ = 0 := by dsimp only [rWfn]; rw [hrW0]; norm_num
  have hrWr_zero : rWrfn ⟨0, Nat.zero_lt_succ Mwr⟩ = 0 := by dsimp only [rWrfn]; rw [hrWr0]; norm_num
  have hrW_nn : ∀ k, 0 ≤ rWfn k := fun k => hrW_zero ▸ hrW_mono'.monotone (Nat.zero_le k.val)
  have hrWr_nn : ∀ k, 0 ≤ rWrfn k := fun k => hrWr_zero ▸ hrWr_mono'.monotone (Nat.zero_le k.val)
  have hdomW := radial_grid_measures_dom (n := cert.n) (w := cert.w) (M := Mw) f rWfn
    (fun k => (cert.FLW.getD k.val Dyad.zero).val) (fun k => (cert.FHW.getD k.val Dyad.zero).val)
    mLoWfn mHiWfn hrW_zero hrW_mono'
    (fun k => hFLW ⟨k.val, by omega⟩) (fun k => hFHW ⟨k.val, by omega⟩)
    (fun _ => Dyad.val_nonneg _)
    (fun k => by
      dsimp only [mLoWfn, gridMassLo]; simp only [k.isLt, ↓reduceIte]
      have h1 := Dyad.val_subLo_le (cert.FLW.getD k.val Dyad.zero) (cert.FLW.getD (k.val + 1) Dyad.zero)
      have h2 := hFLW_anti k.val k.isLt
      rwa [max_eq_right (sub_nonneg.mpr h2)] at h1)
    (by simp [mLoWfn, gridMassLo])
    (fun _ => Dyad.val_nonneg _)
    (fun k => by dsimp only [mHiWfn, gridMassHi]; simp only [k.isLt, ↓reduceIte]; exact Dyad.val_sub_le_subHi 64 _ _)
    (by simp [mHiWfn, gridMassHi])
  have hdomWr := radial_grid_measures_dom (n := cert.n) (w := cert.wr) (M := Mwr) f rWrfn
    (fun k => (cert.FLWr.getD k.val Dyad.zero).val) (fun k => (cert.FHWr.getD k.val Dyad.zero).val)
    mLoWrfn mHiWrfn hrWr_zero hrWr_mono'
    (fun k => hFLWr ⟨k.val, by omega⟩) (fun k => hFHWr ⟨k.val, by omega⟩)
    (fun _ => Dyad.val_nonneg _)
    (fun k => by
      dsimp only [mLoWrfn, gridMassLo]; simp only [k.isLt, ↓reduceIte]
      have h1 := Dyad.val_subLo_le (cert.FLWr.getD k.val Dyad.zero) (cert.FLWr.getD (k.val + 1) Dyad.zero)
      have h2 := hFLWr_anti k.val k.isLt
      rwa [max_eq_right (sub_nonneg.mpr h2)] at h1)
    (by simp [mLoWrfn, gridMassLo])
    (fun _ => Dyad.val_nonneg _)
    (fun k => by dsimp only [mHiWrfn, gridMassHi]; simp only [k.isLt, ↓reduceIte]; exact Dyad.val_sub_le_subHi 64 _ _)
    (by simp [mHiWrfn, gridMassHi])
  -- 3. Apply `cyclic_measure_domination_general` with `gLo` (at `aHi`) and `gHi` (at `aLo`)
  let gLo : ℝ → ℝ := fun x => min ((cert.B_lo : ℝ) * (cert.ΔP : ℝ)) ((cert.ΔP : ℝ) * (⌊x / (cert.ΔP : ℝ)⌋ : ℝ))
  let gHi : ℝ → ℝ := fun x => if x ≤ (cert.B_hi : ℝ) * (cert.ΔP : ℝ)
    then (cert.ΔP : ℝ) * (⌈x / (cert.ΔP : ℝ)⌉ : ℝ) else max x ((cert.w * cert.wr : ℕ) : ℝ)
  have hgLo_nn : ∀ x ≥ 0, 0 ≤ gLo x := fun x hx =>
    le_min (by positivity) (mul_nonneg hΔR.le (by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hx hΔR.le)))
  have hgLo_le : ∀ x ≥ 0, gLo x ≤ x := fun x _ =>
    (min_le_right _ _).trans (by have := (le_div_iff₀ hΔR).mp (Int.floor_le (x / (cert.ΔP : ℝ))); linarith)
  have hgHi_nn : ∀ x ≥ 0, 0 ≤ gHi x := fun x hx => by
    dsimp only [gHi]; split_ifs
    · exact mul_nonneg hΔR.le (le_trans (div_nonneg hx hΔR.le) (Int.le_ceil _))
    · exact hx.trans (le_max_left _ _)
  have hgHi_ge : ∀ x ≥ 0, x ≤ gHi x := fun x _ => by
    dsimp only [gHi]; split_ifs
    · have := (div_le_iff₀ hΔR).mp (Int.le_ceil (x / (cert.ΔP : ℝ))); linarith
    · exact le_max_left _ _
  have hcyc_lo := (cyclic_measure_domination_general hf haHiR hdomW.1 hdomW.2 hdomWr.1 hdomWr.2
    gLo gHi hgLo_nn hgLo_le hgHi_nn hgHi_ge).1
  have hcyc_hi := (cyclic_measure_domination_general hf haLoR hdomW.1 hdomW.2 hdomWr.1 hdomWr.2
    gLo gHi hgLo_nn hgLo_le hgHi_nn hgHi_ge).2
  set zeroTree := BinTree.ofFn (fun _ => Dyad.zero) 10 0 1
  have hqLo_eq : binProdLoListOuter cert.B_lo cert.ΔP
      (zipGridLo cert.rWr.toList cert.FLWr.toList) (zipGridLo cert.rW.toList cert.FLW.toList) zeroTree =
      binProdLoOuter cert.B_lo cert.ΔP cert.rW cert.FLW Mw cert.rWr cert.FLWr Mwr (Mw + 1) 0 zeroTree := by
    obtain ⟨hlW, hgW⟩ := zipGridLo_eq_ofFn cert.rW.toList cert.FLW.toList (by simp [hFLWsz]) (by simp; omega)
    obtain ⟨hlWr, hgWr⟩ := zipGridLo_eq_ofFn cert.rWr.toList cert.FLWr.toList (by simp [hFLWrsz]) (by simp; omega)
    have hlenW : (zipGridLo cert.rW.toList cert.FLW.toList).length = Mw + 1 := by rw [hlW, Array.length_toList]; omega
    have hlenWr : (zipGridLo cert.rWr.toList cert.FLWr.toList).length = Mwr + 1 := by rw [hlWr, Array.length_toList]; omega
    rw [← hlenW]
    exact binProdLoListOuter_eq cert.B_lo cert.ΔP cert.rW cert.FLW Mw cert.rWr cert.FLWr Mwr _ hlenWr
      (fun k hk => by
        rw [hgWr k (by rw [← hlWr]; exact hk)]
        simp only [Array.length_toList, gridMassLo, array_getD_eq_toList_getD]; rfl)
      _ 0 zeroTree (fun k hk => by
        rw [hgW k (by rw [← hlW]; exact hk)]
        simp only [Nat.zero_add, Array.length_toList, gridMassLo, array_getD_eq_toList_getD]; rfl)
  have hqHi_eq : binProdHiListOuter cert.B_hi cert.ΔP
      (zipGridHi cert.wr cert.rWr.toList cert.FHWr.toList) (zipGridHi cert.w cert.rW.toList cert.FHW.toList) zeroTree =
      binProdHiOuter cert.B_hi cert.w cert.wr cert.ΔP cert.rW cert.FHW Mw cert.rWr cert.FHWr Mwr (Mw + 1) 0 zeroTree := by
    obtain ⟨hlW, hgW⟩ := zipGridHi_eq_ofFn cert.w cert.rW.toList cert.FHW.toList (by simp [hFHWsz]) (by simp; omega)
    obtain ⟨hlWr, hgWr⟩ := zipGridHi_eq_ofFn cert.wr cert.rWr.toList cert.FHWr.toList (by simp [hFHWrsz]) (by simp; omega)
    have hlenW : (zipGridHi cert.w cert.rW.toList cert.FHW.toList).length = Mw + 1 := by rw [hlW, Array.length_toList]; omega
    have hlenWr : (zipGridHi cert.wr cert.rWr.toList cert.FHWr.toList).length = Mwr + 1 := by rw [hlWr, Array.length_toList]; omega
    rw [← hlenW]
    exact binProdHiListOuter_eq cert.B_hi cert.w cert.wr cert.ΔP cert.rW cert.FHW Mw cert.rWr cert.FHWr Mwr _ hlenWr
      (fun k hk => by
        rw [hgWr k (by rw [← hlWr]; exact hk)]
        simp only [Array.length_toList, gridPtHiQ, gridMassHi, array_getD_eq_toList_getD]; rfl)
      _ 0 zeroTree (fun k hk => by
        rw [hgW k (by rw [← hlW]; exact hk)]
        simp only [Nat.zero_add, Array.length_toList, gridPtHiQ, gridMassHi, array_getD_eq_toList_getD]; rfl)
  rw [hqLo_eq] at hloOk
  rw [hqHi_eq] at hhiOk
  set qLoTree := binProdLoOuter cert.B_lo cert.ΔP cert.rW cert.FLW Mw cert.rWr cert.FLWr Mwr (Mw + 1) 0 zeroTree
  set qHiTree := binProdHiOuter cert.B_hi cert.w cert.wr cert.ΔP cert.rW cert.FHW Mw cert.rWr cert.FHWr Mwr (Mw + 1) 0 zeroTree
  set sufLo := buildSufLoGo qLoTree (cert.B_lo + 1) Dyad.zero zeroTree
  set sufHi := buildSufHiGo qHiTree (cert.B_hi + 2) Dyad.zero zeroTree
  set nInvHi := Dyad.divHi 64 Dyad.one (Dyad.ofNat cert.n)
  set halfMinusNLo := (Dyad.mk 1 (-1)).subLo nInvHi
  have hnInv : 1 / (cert.n : ℝ) ≤ nInvHi.val := by
    have hn_ne : (Dyad.ofNat cert.n).m ≠ 0 := by simp [Dyad.ofNat, hn_pos.ne']
    have hn_val : (Dyad.ofNat cert.n).val = (cert.n : ℝ) := by simp [Dyad.ofNat, Dyad.val]
    have hone : Dyad.one.val = 1 := by simp [Dyad.one, Dyad.val]
    simpa [hone, hn_val] using Dyad.val_le_divHi 64 Dyad.one (Dyad.ofNat cert.n) hn_ne
  have hhalf : halfMinusNLo.val ≤ max 0 (1 / 2 - 1 / (cert.n : ℝ)) := by
    have h1 := Dyad.val_subLo_le (Dyad.mk 1 (-1)) nInvHi
    have h2 : (Dyad.mk 1 (-1)).val = (1 / 2 : ℝ) := by unfold Dyad.val; norm_num
    rw [h2] at h1
    exact h1.trans (max_le_max_left 0 (by linarith))
  have hzero_get : ∀ b, (zeroTree.get b).val = 0 := fun b => by
    dsimp only [zeroTree]; rw [BinTree.get_ofFn]; simp [Dyad.zero, Dyad.val]
  have hzero_full : BinTree.Full 10 zeroTree := BinTree.full_ofFn _ 10 0 1
  constructor
  · -- Lower bound: `lCycLo ≤ loSum ≤ νLo.integral ... ≤ probCyclic aHi ≤ probCyclic threshA`
    have hsufLo : ∀ b < cert.B_lo + 1, (sufLo.get b).val ≤ ∑ j ∈ Finset.Ico b (cert.B_lo + 1), (qLoTree.get j).val :=
      buildSufLoGo_spec qLoTree (by omega) (cert.B_lo + 1) le_rfl Dyad.zero zeroTree hzero_full
        (by simp [Dyad.zero, Dyad.val]) (fun _ h1 h2 => by omega)
    have hDHi : 0 < cert.ΔP.num.toNat * cert.aHi.den :=
      Nat.mul_pos (by have := Rat.num_pos.mpr hΔ; omega) cert.aHi.den_pos
    have hADHi : ((cert.aHi.num.toNat * cert.ΔP.den : ℕ) : ℚ) * cert.ΔP =
        cert.aHi * ((cert.ΔP.num.toNat * cert.aHi.den : ℕ) : ℚ) :=
      rat_cross_mul (lt_of_lt_of_le haLo haLoHi).le hΔ.le
    have hsumLo := sum2DLoOuter_le hnInv hhalf hacos (lt_of_lt_of_le haLo haLoHi) hΔ hDHi hADHi hsufLo (cert.B_lo + 1) 0 (by omega) Dyad.zero
    simp only [Dyad.zero, Dyad.val, Nat.cast_zero, zero_mul, zero_add, Nat.Ico_zero_eq_range] at hsumLo
    have hqLo_le : ∀ b ≤ cert.B_lo, (qLoTree.get b).val ≤
        ∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
          if binIdxLo cert.B_lo cert.ΔP (cert.rW.getD i.val 0) (cert.rWr.getD j.val 0) = b then
            mLoWfn i * mLoWrfn j else 0 := by
      intro b hb
      have h1 := (binProdLoOuter_spec (ΔP := cert.ΔP) (rW := cert.rW) (FLW := cert.FLW) (Mw := Mw)
        (rWr := cert.rWr) (FLWr := cert.FLWr) (Mwr := Mwr) hBlo (Mw + 1) 0 zeroTree hzero_full).2 b hb
      rw [hzero_get, zero_add, Nat.zero_add, Nat.Ico_zero_eq_range] at h1
      refine h1.trans_eq ?_
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (Mwr + 1),
        if binIdxLo cert.B_lo cert.ΔP (cert.rW.getD i 0) (cert.rWr.getD j.val 0) = b then
          (gridMassLo cert.FLW Mw i).val * (gridMassLo cert.FLWr Mwr j.val).val else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if binIdxLo cert.B_lo cert.ΔP (cert.rW.getD i 0) (cert.rWr.getD j 0) = b then
          (gridMassLo cert.FLW Mw i).val * (gridMassLo cert.FLWr Mwr j).val else 0)]
    have hgLo_eq : ∀ (i : Fin (Mw + 1)) (j : Fin (Mwr + 1)),
        gLo (rWfn i * rWrfn j) = (((binIdxLo cert.B_lo cert.ΔP (cert.rW.getD i.val 0) (cert.rWr.getD j.val 0) : ℚ) * cert.ΔP : ℚ) : ℝ) := by
      intro i j
      have h1q : 0 ≤ cert.rW.getD i.val 0 := by
        have h1 : (0 : ℝ) ≤ (cert.rW.getD i.val 0 : ℝ) := hrW_nn i
        exact_mod_cast h1
      have h2q : 0 ≤ cert.rWr.getD j.val 0 := by
        have h2 : (0 : ℝ) ≤ (cert.rWr.getD j.val 0 : ℝ) := hrWr_nn j
        exact_mod_cast h2
      rw [binIdxLo_eq hΔ h1q h2q]
      dsimp only [gLo, rWfn, rWrfn]
      have hq_nn : 0 ≤ cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP := by positivity
      have hfl_eq : ⌊((cert.rW.getD i.val 0 : ℝ) * (cert.rWr.getD j.val 0 : ℝ)) / (cert.ΔP : ℝ)⌋ =
          ⌊cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP⌋ := by
        have hcast : ((cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP : ℚ) : ℝ) =
            (cert.rW.getD i.val 0 : ℝ) * (cert.rWr.getD j.val 0 : ℝ) / (cert.ΔP : ℝ) := by push_cast; rfl
        rw [← hcast, Rat.floor_cast]
      rw [hfl_eq]
      have hfl_nn : (0 : ℤ) ≤ ⌊cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP⌋ := Int.floor_nonneg.mpr hq_nn
      have htoNat : ((⌊cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP⌋.toNat : ℕ) : ℝ) =
          (⌊cert.rW.getD i.val 0 * cert.rWr.getD j.val 0 / cert.ΔP⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      push_cast
      rw [htoNat, min_mul_of_nonneg _ _ hΔR.le, mul_comm (cert.ΔP : ℝ)]
    have h2d_le : (∑ b₁ ∈ Finset.range (cert.B_lo + 1), (qLoTree.get b₁).val *
        ∑ b₂ ∈ Finset.range (cert.B_lo + 1), (qLoTree.get b₂).val *
          psiNMinus cert.n (cert.aHi : ℝ) (((b₁ : ℚ) * cert.ΔP : ℚ) : ℝ) (((b₂ : ℚ) * cert.ΔP : ℚ) : ℝ)) ≤
        ((radialGridMeasLo Mw rWfn mLoWfn hrW_nn (fun _ => Dyad.val_nonneg _)).productPushforward
          (radialGridMeasLo Mwr rWrfn mLoWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)) gLo hgLo_nn).integral
          (fun p₁ => ((radialGridMeasLo Mw rWfn mLoWfn hrW_nn (fun _ => Dyad.val_nonneg _)).productPushforward
            (radialGridMeasLo Mwr rWrfn mLoWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)) gLo hgLo_nn).integral
            (fun p₂ => psiNMinus cert.n (cert.aHi : ℝ) p₁ p₂)) := by
      simp_rw [DiscMeas.productPushforward_integral]
      dsimp only [radialGridMeasLo]
      let fIdx : Fin (Mw + 1) × Fin (Mwr + 1) → ℕ := fun p =>
        binIdxLo cert.B_lo cert.ΔP (cert.rW.getD p.1.val 0) (cert.rWr.getD p.2.val 0)
      have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin (Mw + 1) × Fin (Mwr + 1))), fIdx p ∈ Finset.range (cert.B_lo + 1) := by
        intro p _; simp only [Finset.mem_range, fIdx, binIdxLo]; omega
      have hfib_sum : ∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
          (∑ b ∈ Finset.range (cert.B_lo + 1), (qLoTree.get b).val * h (((b : ℚ) * cert.ΔP : ℚ) : ℝ)) ≤
          ∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1), mLoWfn i * mLoWrfn j * h (gLo (rWfn i * rWrfn j)) := by
        intro h hh
        calc ∑ b ∈ Finset.range (cert.B_lo + 1), (qLoTree.get b).val * h (((b : ℚ) * cert.ΔP : ℚ) : ℝ)
            ≤ ∑ b ∈ Finset.range (cert.B_lo + 1),
                (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
                  if binIdxLo cert.B_lo cert.ΔP (cert.rW.getD i.val 0) (cert.rWr.getD j.val 0) = b then
                    mLoWfn i * mLoWrfn j else 0) * h (((b : ℚ) * cert.ΔP : ℚ) : ℝ) :=
              Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hqLo_le b (by have := Finset.mem_range.mp hb; omega)) (hh _)
          _ = ∑ b ∈ Finset.range (cert.B_lo + 1),
                ∑ p ∈ Finset.univ.filter (fun p : Fin (Mw + 1) × Fin (Mwr + 1) => fIdx p = b),
                  mLoWfn p.1 * mLoWrfn p.2 * h (gLo (rWfn p.1 * rWrfn p.2)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              simp_rw [Finset.sum_mul, ite_mul, zero_mul]
              rw [← Fintype.sum_prod_type' (fun i j => if fIdx (i, j) = b then mLoWfn i * mLoWrfn j * h (((b : ℚ) * cert.ΔP : ℚ) : ℝ) else 0)]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpb : fIdx p = b := (Finset.mem_filter.mp hp).2
              rw [hgLo_eq p.1 p.2]; dsimp [fIdx] at hpb; rw [hpb]
          _ = ∑ p : Fin (Mw + 1) × Fin (Mwr + 1), mLoWfn p.1 * mLoWrfn p.2 * h (gLo (rWfn p.1 * rWrfn p.2)) :=
              Finset.sum_fiberwise_of_maps_to hmaps _
          _ = _ := Fintype.sum_prod_type' (fun i j => mLoWfn i * mLoWrfn j * h (gLo (rWfn i * rWrfn j)))
      have hstep1 := hfib_sum (fun p₁ => ∑ b₂ ∈ Finset.range (cert.B_lo + 1), (qLoTree.get b₂).val *
          psiNMinus cert.n (cert.aHi : ℝ) p₁ (((b₂ : ℚ) * cert.ΔP : ℚ) : ℝ))
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Dyad.val_nonneg _) (psiNMinus_nonneg _ _ _ _))
      refine hstep1.trans ?_
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hfib_sum (fun p₂ => psiNMinus cert.n (cert.aHi : ℝ) (gLo (rWfn i * rWrfn j)) p₂)
          (fun _ => psiNMinus_nonneg _ _ _ _)) (mul_nonneg (Dyad.val_nonneg _) (Dyad.val_nonneg _))
    exact (Dyad.val_le_of_le hloOk).trans (hsumLo.trans (h2d_le.trans (hcyc_lo.trans (probCyclic_anti f ha_encl.2))))
  · -- Upper bound: `probCyclic threshA ≤ probCyclic aLo ≤ νHi.integral ... ≤ hiSum ≤ uCycHi`
    have hsufHi : ∀ b < cert.B_hi + 2, (∑ j ∈ Finset.Ico b (cert.B_hi + 2), (qHiTree.get j).val) ≤ (sufHi.get b).val :=
      buildSufHiGo_spec qHiTree (by omega) (cert.B_hi + 2) le_rfl Dyad.zero zeroTree hzero_full
        (by simp [Dyad.zero, Dyad.val]) (fun _ h1 h2 => by omega)
    have hDLo : 0 < cert.ΔP.num.toNat * cert.aLo.den :=
      Nat.mul_pos (by have := Rat.num_pos.mpr hΔ; omega) cert.aLo.den_pos
    have hADLo : ((cert.aLo.num.toNat * cert.ΔP.den : ℕ) : ℚ) * cert.ΔP =
        cert.aLo * ((cert.ΔP.num.toNat * cert.aLo.den : ℕ) : ℚ) :=
      rat_cross_mul haLo.le hΔ.le
    have hsumHi := sum2DHiOuter_ge (w := cert.w) (wr := cert.wr) hnInv hacos haLo hΔ hDLo hADLo hsufHi (cert.B_hi + 2) 0 (by omega) Dyad.zero
    simp only [Dyad.zero, Dyad.val, Nat.cast_zero, zero_mul, zero_add, Nat.Ico_zero_eq_range] at hsumHi
    have hqHi_ge : ∀ b ≤ cert.B_hi + 1,
        (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
          if binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw i.val) (gridPtHiQ cert.wr cert.rWr Mwr j.val) = b then
            mHiWfn i * mHiWrfn j else 0) ≤ (qHiTree.get b).val := by
      intro b hb
      have h1 := (binProdHiOuter_spec (w := cert.w) (wr := cert.wr) (ΔP := cert.ΔP) (rW := cert.rW)
        (FHW := cert.FHW) (Mw := Mw) (rWr := cert.rWr) (FHWr := cert.FHWr) (Mwr := Mwr) hBhi (Mw + 1) 0 zeroTree hzero_full).2 b hb
      rw [hzero_get, zero_add, Nat.zero_add, Nat.Ico_zero_eq_range] at h1
      refine le_trans ?_ h1
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (Mwr + 1),
        if binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw i) (gridPtHiQ cert.wr cert.rWr Mwr j.val) = b then
          (gridMassHi cert.FHW Mw i).val * (gridMassHi cert.FHWr Mwr j.val).val else 0)]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw i) (gridPtHiQ cert.wr cert.rWr Mwr j) = b then
          (gridMassHi cert.FHW Mw i).val * (gridMassHi cert.FHWr Mwr j).val else 0)]
    let ptHiR : ℕ → ℝ := fun b => if b ≤ cert.B_hi then (((b : ℚ) * cert.ΔP : ℚ) : ℝ) else ((cert.w * cert.wr : ℕ) : ℝ)
    have hptW_eq : ∀ i : Fin (Mw + 1),
        (radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).pt i =
          (gridPtHiQ cert.w cert.rW Mw i.val : ℝ) := fun i => by
      dsimp only [radialGridMeasHi, gridPtHiQ, rWfn]; split_ifs <;> simp
    have hptWr_eq : ∀ j : Fin (Mwr + 1),
        (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)).pt j =
          (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ) := fun j => by
      dsimp only [radialGridMeasHi, gridPtHiQ, rWrfn]; split_ifs <;> simp
    have hgHi_eq : ∀ (i : Fin (Mw + 1)) (j : Fin (Mwr + 1)),
        gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)) =
          ptHiR (binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw i.val) (gridPtHiQ cert.wr cert.rWr Mwr j.val)) := by
      intro i j
      set xQ := gridPtHiQ cert.w cert.rW Mw i.val
      set yQ := gridPtHiQ cert.wr cert.rWr Mwr j.val
      have hx_le : xQ ≤ (cert.w : ℚ) := by
        dsimp only [xQ, gridPtHiQ]; split_ifs with hi
        · have hle := hrW_mono'.monotone (show (⟨i.val + 1, by omega⟩ : Fin (Mw + 1)) ≤ ⟨Mw, Nat.lt_succ_self Mw⟩ from by simp; omega)
          dsimp only [rWfn] at hle
          have h1 : (cert.rW.getD (i.val + 1) 0 : ℝ) ≤ (cert.w : ℝ) := hle.trans (by exact_mod_cast hrWEnd)
          exact_mod_cast h1
        · exact le_rfl
      have hy_le : yQ ≤ (cert.wr : ℚ) := by
        dsimp only [yQ, gridPtHiQ]; split_ifs with hj
        · have hle := hrWr_mono'.monotone (show (⟨j.val + 1, by omega⟩ : Fin (Mwr + 1)) ≤ ⟨Mwr, Nat.lt_succ_self Mwr⟩ from by simp; omega)
          dsimp only [rWrfn] at hle
          have h1 : (cert.rWr.getD (j.val + 1) 0 : ℝ) ≤ (cert.wr : ℝ) := hle.trans (by exact_mod_cast hrWrEnd)
          exact_mod_cast h1
        · exact le_rfl
      have hx_nn : 0 ≤ xQ := by
        dsimp only [xQ, gridPtHiQ]; split_ifs with hi
        · have h0 := hrW_nn ⟨i.val + 1, by omega⟩; dsimp only [rWfn] at h0; exact_mod_cast h0
        · exact Nat.cast_nonneg _
      have hy_nn : 0 ≤ yQ := by
        dsimp only [yQ, gridPtHiQ]; split_ifs with hj
        · have h0 := hrWr_nn ⟨j.val + 1, by omega⟩; dsimp only [rWrfn] at h0; exact_mod_cast h0
        · exact Nat.cast_nonneg _
      rw [binIdxHi_eq hΔ hx_nn hy_nn]
      dsimp only [gHi, ptHiR]
      by_cases hle : xQ * yQ ≤ (cert.B_hi : ℚ) * cert.ΔP
      · have hleR : (xQ : ℝ) * (yQ : ℝ) ≤ (cert.B_hi : ℝ) * (cert.ΔP : ℝ) := by exact_mod_cast hle
        simp only [hle, hleR, ↓reduceIte]
        have hceil_le : ⌈xQ * yQ / cert.ΔP⌉ ≤ (cert.B_hi : ℤ) :=
          Int.ceil_le.mpr (by rw [div_le_iff₀ hΔ]; exact hle)
        have hceil_nn : (0 : ℤ) ≤ ⌈xQ * yQ / cert.ΔP⌉ := Int.ceil_nonneg (by positivity)
        have hmin_eq : min cert.B_hi (⌈xQ * yQ / cert.ΔP⌉).toNat = (⌈xQ * yQ / cert.ΔP⌉).toNat :=
          Nat.min_eq_right (by omega)
        have hleB : (⌈xQ * yQ / cert.ΔP⌉).toNat ≤ cert.B_hi := by omega
        simp only [hmin_eq, hleB, ↓reduceIte]
        have hceil_cast : ⌈(xQ : ℝ) * (yQ : ℝ) / (cert.ΔP : ℝ)⌉ = ⌈xQ * yQ / cert.ΔP⌉ := by
          have hc : ((xQ * yQ / cert.ΔP : ℚ) : ℝ) = (xQ : ℝ) * (yQ : ℝ) / (cert.ΔP : ℝ) := by push_cast; rfl
          rw [← hc, Rat.ceil_cast]
        have htoNat : ((⌈xQ * yQ / cert.ΔP⌉.toNat : ℕ) : ℝ) = (⌈xQ * yQ / cert.ΔP⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hceil_nn
        rw [hceil_cast]; push_cast
        rw [htoNat, mul_comm]
      · have hgtR : ¬ (xQ : ℝ) * (yQ : ℝ) ≤ (cert.B_hi : ℝ) * (cert.ΔP : ℝ) := by
          intro h; apply hle; exact_mod_cast h
        simp only [hle, hgtR, ↓reduceIte, show ¬ (cert.B_hi + 1 ≤ cert.B_hi) by omega]
        have hprod_le : (xQ : ℝ) * (yQ : ℝ) ≤ ((cert.w * cert.wr : ℕ) : ℝ) := by
          have : xQ * yQ ≤ (cert.w : ℚ) * (cert.wr : ℚ) := mul_le_mul hx_le hy_le hy_nn (Nat.cast_nonneg _)
          have hR : (xQ : ℝ) * (yQ : ℝ) ≤ (cert.w : ℝ) * (cert.wr : ℝ) := by exact_mod_cast this
          simpa [Nat.cast_mul] using hR
        exact max_eq_right hprod_le
    have h2d_ge :
        ((radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).productPushforward
          (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)) gHi hgHi_nn).integral
          (fun p₁ => ((radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).productPushforward
            (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)) gHi hgHi_nn).integral
            (fun p₂ => psiNPlus cert.n (cert.aLo : ℝ) p₁ p₂)) ≤
        ∑ b₁ ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b₁).val *
          ∑ b₂ ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b₂).val *
            psiNPlus cert.n (cert.aLo : ℝ) (ptHiR b₁) (ptHiR b₂) := by
      simp_rw [DiscMeas.productPushforward_integral]
      have hrew_int :
          (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
            (radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).wt i *
            (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)).wt j *
            (∑ k : Fin (Mw + 1), ∑ l : Fin (Mwr + 1),
              (radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).wt k *
              (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)).wt l *
              psiNPlus cert.n (cert.aLo : ℝ)
                (gHi ((radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).pt i *
                      (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)).pt j))
                (gHi ((radialGridMeasHi Mw cert.w rWfn mHiWfn hrW_nn (fun _ => Dyad.val_nonneg _)).pt k *
                      (radialGridMeasHi Mwr cert.wr rWrfn mHiWrfn hrWr_nn (fun _ => Dyad.val_nonneg _)).pt l)))) =
          ∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1), mHiWfn i * mHiWrfn j *
            (∑ k : Fin (Mw + 1), ∑ l : Fin (Mwr + 1), mHiWfn k * mHiWrfn l *
              psiNPlus cert.n (cert.aLo : ℝ)
                (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))
                (gHi ((gridPtHiQ cert.w cert.rW Mw k.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr l.val : ℝ)))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hptW_eq i, hptWr_eq j, hptW_eq k, hptWr_eq l]; rfl
      refine (le_of_eq hrew_int).trans ?_
      let fIdx : Fin (Mw + 1) × Fin (Mwr + 1) → ℕ := fun p =>
        binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw p.1.val) (gridPtHiQ cert.wr cert.rWr Mwr p.2.val)
      have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin (Mw + 1) × Fin (Mwr + 1))), fIdx p ∈ Finset.range (cert.B_hi + 2) := by
        intro p _; simp only [Finset.mem_range, fIdx, binIdxHi]; split_ifs <;> omega
      have hfib_sum : ∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
          (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
            mHiWfn i * mHiWrfn j * h (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))) ≤
          ∑ b ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b).val * h (ptHiR b) := by
        intro h hh
        calc _ = ∑ p : Fin (Mw + 1) × Fin (Mwr + 1),
                mHiWfn p.1 * mHiWrfn p.2 * h (gHi ((gridPtHiQ cert.w cert.rW Mw p.1.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr p.2.val : ℝ))) :=
              (Fintype.sum_prod_type' (fun i j => mHiWfn i * mHiWrfn j * h (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ))))).symm
          _ = ∑ b ∈ Finset.range (cert.B_hi + 2),
                ∑ p ∈ Finset.univ.filter (fun p : Fin (Mw + 1) × Fin (Mwr + 1) => fIdx p = b),
                  mHiWfn p.1 * mHiWrfn p.2 * h (gHi ((gridPtHiQ cert.w cert.rW Mw p.1.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr p.2.val : ℝ))) :=
              (Finset.sum_fiberwise_of_maps_to hmaps _).symm
          _ = ∑ b ∈ Finset.range (cert.B_hi + 2),
                (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1),
                  if binIdxHi cert.B_hi cert.ΔP (gridPtHiQ cert.w cert.rW Mw i.val) (gridPtHiQ cert.wr cert.rWr Mwr j.val) = b then
                    mHiWfn i * mHiWrfn j else 0) * h (ptHiR b) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              symm
              rw [Finset.sum_mul]
              simp_rw [Finset.sum_mul, ite_mul, zero_mul]
              rw [← Fintype.sum_prod_type' (fun i j => if fIdx (i, j) = b then mHiWfn i * mHiWrfn j * h (ptHiR b) else 0)]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpb : fIdx p = b := (Finset.mem_filter.mp hp).2
              rw [hgHi_eq p.1 p.2]; dsimp [fIdx] at hpb; rw [hpb]
          _ ≤ _ := Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_right (hqHi_ge b (by have := Finset.mem_range.mp hb; omega)) (hh _)
      have hinner_le : ∀ i : Fin (Mw + 1), ∀ j : Fin (Mwr + 1),
          (∑ k : Fin (Mw + 1), ∑ l : Fin (Mwr + 1),
            mHiWfn k * mHiWrfn l * psiNPlus cert.n (cert.aLo : ℝ)
              (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))
              (gHi ((gridPtHiQ cert.w cert.rW Mw k.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr l.val : ℝ)))) ≤
          ∑ b₂ ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b₂).val *
            psiNPlus cert.n (cert.aLo : ℝ)
              (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))
              (ptHiR b₂) := fun i j =>
        hfib_sum (fun p₂ => psiNPlus cert.n (cert.aLo : ℝ) _ p₂) (fun _ => psiNPlus_nonneg _ _ _ _)
      have h1 : (∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1), mHiWfn i * mHiWrfn j *
          (∑ k : Fin (Mw + 1), ∑ l : Fin (Mwr + 1), mHiWfn k * mHiWrfn l *
            psiNPlus cert.n (cert.aLo : ℝ)
              (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))
              (gHi ((gridPtHiQ cert.w cert.rW Mw k.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr l.val : ℝ))))) ≤
          ∑ i : Fin (Mw + 1), ∑ j : Fin (Mwr + 1), mHiWfn i * mHiWrfn j *
            (∑ b₂ ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b₂).val *
              psiNPlus cert.n (cert.aLo : ℝ)
                (gHi ((gridPtHiQ cert.w cert.rW Mw i.val : ℝ) * (gridPtHiQ cert.wr cert.rWr Mwr j.val : ℝ)))
                (ptHiR b₂)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hinner_le i j) (mul_nonneg (Dyad.val_nonneg _) (Dyad.val_nonneg _))
      exact h1.trans (hfib_sum (fun p₁ => ∑ b₂ ∈ Finset.range (cert.B_hi + 2), (qHiTree.get b₂).val *
        psiNPlus cert.n (cert.aLo : ℝ) p₁ (ptHiR b₂))
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Dyad.val_nonneg _) (psiNPlus_nonneg _ _ _ _)))
    exact (probCyclic_anti f ha_encl.1).trans (hcyc_hi.trans (h2d_ge.trans (hsumHi.trans (Dyad.val_le_of_le hhiOk))))

/-! ### Section 4: Certified Gaussian Lower Bound (`GaussLowerCert`) -/

/-- Certified lower Riemann sum certificate for `gaussTailPG η`. -/
structure GaussLowerCert where
  η : ℚ
  u : Array ℚ
  targetLo : Dyad
  deriving Repr

/-- Single-pass `O(K)` strict monotonicity check + lower Riemann sum for `gaussTailPG η`. -/
def gaussLowerList (η : ℚ) : List ℚ → Dyad → Option Dyad
  | [], acc => some acc
  | [_], acc => some acc
  | a :: b :: rest, acc =>
    if a < b then
      let term := ((ratToDyadLo (b - a)).mulLo 64 (ratToDyadLo a)).mulLo 64 (expLoQ (-b - 2 * η / a))
      gaussLowerList η (b :: rest) (acc.addLo 64 term)
    else none

def verifyGaussLower (cert : GaussLowerCert) : Bool :=
  let sz := cert.u.size
  if decide (0 ≤ cert.η) && decide (2 ≤ sz) && decide (0 < cert.u.getD 0 0) then
    match gaussLowerList cert.η cert.u.toList Dyad.zero with
    | none => false
    | some total => cert.targetLo.le total
  else false

lemma gaussLowerList_spec (η : ℚ) :
    ∀ (xs : List ℚ) (acc total : Dyad),
      gaussLowerList η xs acc = some total →
      (∀ i < xs.length - 1, xs.getD i 0 < xs.getD (i + 1) 0) ∧
      ((∀ i < xs.length, 0 < xs.getD i 0) →
        total.val ≤ acc.val + ∑ j ∈ Finset.range (xs.length - 1),
          ((xs.getD (j + 1) 0 - xs.getD j 0 : ℚ) : ℝ) *
          (xs.getD j 0 : ℝ) *
          (expLoQ (-xs.getD (j + 1) 0 - 2 * η / xs.getD j 0)).val)
  | [], acc, total, h => by
    simp only [gaussLowerList, Option.some.injEq] at h; subst h
    exact ⟨fun _ hi => by simp at hi, fun _ => by simp⟩
  | [_], acc, total, h => by
    simp only [gaussLowerList, Option.some.injEq] at h; subst h
    exact ⟨fun _ hi => by simp at hi, fun _ => by simp⟩
  | a :: b :: rest, acc, total, h => by
    unfold gaussLowerList at h
    split_ifs at h with hab
    set term := ((ratToDyadLo (b - a)).mulLo 64 (ratToDyadLo a)).mulLo 64 (expLoQ (-b - 2 * η / a))
    obtain ⟨hstep, hsum⟩ := gaussLowerList_spec η (b :: rest) (acc.addLo 64 term) total h
    refine ⟨fun i hi => ?_, fun hpos => ?_⟩
    · cases i with
      | zero => simpa using hab
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa using hstep i' (by simp; omega)
    · have ha_pos : 0 < a := by simpa using hpos 0 (by simp)
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have ht1 : (ratToDyadLo (b - a)).val ≤ ((b - a : ℚ) : ℝ) := by
        have := ratToDyadLo_le (b - a); rwa [max_eq_right (by exact_mod_cast hba_pos.le)] at this
      have ht2 : (ratToDyadLo a).val ≤ (a : ℝ) := by
        have := ratToDyadLo_le a; rwa [max_eq_right (by exact_mod_cast ha_pos.le)] at this
      have hterm : term.val ≤ ((b - a : ℚ) : ℝ) * (a : ℝ) * (expLoQ (-b - 2 * η / a)).val := by
        have h1 := Dyad.val_mulLo_le 64 ((ratToDyadLo (b - a)).mulLo 64 (ratToDyadLo a)) (expLoQ (-b - 2 * η / a))
        have h2 := (Dyad.val_mulLo_le 64 (ratToDyadLo (b - a)) (ratToDyadLo a)).trans
          (mul_le_mul ht1 ht2 (Dyad.val_nonneg _) (by exact_mod_cast hba_pos.le))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Dyad.val_nonneg _))
      have hpos' : ∀ i < (b :: rest).length, 0 < (b :: rest).getD i 0 := fun i hi => by
        simpa using hpos (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      have hsub := hsum hpos'
      have hacc := Dyad.val_addLo_le 64 acc term
      simp only [List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hsub ⊢
      linarith

theorem verifyGaussLower_sound (cert : GaussLowerCert) (hc : verifyGaussLower cert = true) :
    cert.targetLo.val ≤ gaussTailPG (cert.η : ℝ) := by
  unfold verifyGaussLower at hc
  dsimp only at hc
  split_ifs at hc with hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨hη, hsz⟩, hu0⟩ := hpre
  cases hg : gaussLowerList cert.η cert.u.toList Dyad.zero with
  | none => simp [hg] at hc
  | some total =>
    simp only [hg] at hc
    obtain ⟨hstepL, hsumL⟩ := gaussLowerList_spec cert.η cert.u.toList Dyad.zero total hg
    have hstep : ∀ i < cert.u.size - 1, cert.u.getD i 0 < cert.u.getD (i + 1) 0 := fun i hi => by
      simpa only [array_getD_eq_toList_getD] using hstepL i (by rw [Array.length_toList]; exact hi)
    set K := cert.u.size - 1
    have hK : K + 1 = cert.u.size := by omega
    let uFn : Fin (K + 1) → ℚ := fun j => cert.u.getD j.val 0
    have hu_mono : StrictMono uFn := by
      intro i j hij
      have hlt : ∀ d : ℕ, i.val + d + 1 < cert.u.size → cert.u.getD i.val 0 < cert.u.getD (i.val + d + 1) 0 := by
        intro d
        induction d with
        | zero => intro h; exact hstep i.val (by omega)
        | succ d ih => intro h; exact lt_trans (ih (by omega)) (hstep (i.val + d + 1) (by omega))
      have hd : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
      dsimp only [uFn]; rw [hd]; exact hlt (j.val - i.val - 1) (by omega)
    have hpos : ∀ i < cert.u.toList.length, 0 < cert.u.toList.getD i 0 := fun i hi => by
      rw [← array_getD_eq_toList_getD]
      have hi' : i < K + 1 := by rw [Array.length_toList] at hi; omega
      exact lt_of_lt_of_le hu0 (hu_mono.monotone (Fin.zero_le (⟨i, hi'⟩ : Fin (K + 1))))
    have hsum := hsumL hpos
    have hzero : Dyad.zero.val = 0 := by simp [Dyad.zero, Dyad.val]
    rw [hzero, zero_add, Array.length_toList] at hsum
    have hsum' : total.val ≤ ∑ j ∈ Finset.range K,
        ((cert.u.getD (j + 1) 0 - cert.u.getD j 0 : ℚ) : ℝ) * (cert.u.getD j 0 : ℝ) *
        (expLoQ (-cert.u.getD (j + 1) 0 - 2 * cert.η / cert.u.getD j 0)).val := by
      simpa only [array_getD_eq_toList_getD] using hsum
    have hriem := gaussTailPG_lower_riemann hη uFn hu0 hu_mono
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      ((cert.u.getD (j + 1) 0 - cert.u.getD j 0 : ℚ) : ℝ) * (cert.u.getD j 0 : ℝ) *
      (expLoQ (-cert.u.getD (j + 1) 0 - 2 * cert.η / cert.u.getD j 0)).val) K] at hriem
    exact (Dyad.val_le_of_le hc).trans (hsum'.trans hriem)

end FourierBounds.Cert
