module

public import FourierBounds.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Certified Dyadic Arithmetic and Elementary Function Bounds

Provides exact outward-rounded nonnegative dyadic arithmetic `Dyad` (`m * 2^e`),
signed dyadics `SDyad` (`s * 2^e`), certified bounds on `π`, `ln 2`, `exp`, `cos`,
witness-based verifiers for `sqrt`, `log`, `arccos`, `arcsin`, power-of-two comparators,
and the certified lower Riemann sum for `gaussTailPG η`.
-/

@[expose] public section

namespace FourierBounds.Cert

open Finset MeasureTheory Set

/-! ### Nonnegative dyadic numbers `Dyad` -/

/-- Exact nonnegative dyadic number representing `(m : ℝ) * (2 : ℝ) ^ e`. -/
structure Dyad where
  m : ℕ
  e : ℤ
  deriving DecidableEq, Repr

/-- Exact signed dyadic number representing `(s : ℝ) * (2 : ℝ) ^ e`. -/
structure SDyad where
  s : ℤ
  e : ℤ
  deriving DecidableEq, Repr

namespace Dyad

noncomputable def val (d : Dyad) : ℝ := (d.m : ℝ) * (2 : ℝ) ^ d.e

lemma val_nonneg (d : Dyad) : 0 ≤ d.val := by
  unfold val; positivity

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def ofNat (n : ℕ) : Dyad := ⟨n, 0⟩

@[simp] lemma val_zero : zero.val = 0 := by simp [zero, val]
@[simp] lemma val_one : one.val = 1 := by simp [one, val]
@[simp] lemma val_ofNat (n : ℕ) : (ofNat n).val = (n : ℝ) := by simp [ofNat, val]

/-- Exact dyadic multiplication. -/
def mul (a b : Dyad) : Dyad := ⟨a.m * b.m, a.e + b.e⟩

lemma val_mul (a b : Dyad) : (a.mul b).val = a.val * b.val := by
  unfold mul val
  rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Exact comparison `a.val ≤ b.val`. -/
def le (a b : Dyad) : Bool :=
  if a.m == 0 then true
  else if b.m == 0 then false
  else if a.e ≤ b.e then decide (a.m ≤ b.m <<< (b.e - a.e).toNat)
  else decide (a.m <<< (a.e - b.e).toNat ≤ b.m)

lemma val_le_of_le {a b : Dyad} (h : a.le b = true) : a.val ≤ b.val := by
  unfold le at h
  by_cases ha : a.m = 0
  · simp [val, ha]; exact b.val_nonneg
  · simp only [beq_iff_eq, ha, ↓reduceIte] at h
    by_cases hb : b.m = 0
    · simp [hb] at h
    · simp only [hb, ↓reduceIte] at h
      split_ifs at h with he
      · simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (a.m : ℝ) ≤ (b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat := by exact_mod_cast h
        have hexp : (2 : ℝ) ^ (b.e - a.e).toNat * (2 : ℝ) ^ a.e = (2 : ℝ) ^ b.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold val
        calc
          (a.m : ℝ) * (2 : ℝ) ^ a.e ≤ ((b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat) * (2 : ℝ) ^ a.e :=
            mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (b.m : ℝ) * ((2 : ℝ) ^ (b.e - a.e).toNat * (2 : ℝ) ^ a.e) := by ring
          _ = (b.m : ℝ) * (2 : ℝ) ^ b.e := by rw [hexp]
      · push Not at he
        simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat ≤ (b.m : ℝ) := by exact_mod_cast h
        have hexp : (2 : ℝ) ^ (a.e - b.e).toNat * (2 : ℝ) ^ b.e = (2 : ℝ) ^ a.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he.le), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold val
        calc
          (a.m : ℝ) * (2 : ℝ) ^ a.e = ((a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat) * (2 : ℝ) ^ b.e := by
            rw [mul_assoc, hexp]
          _ ≤ (b.m : ℝ) * (2 : ℝ) ^ b.e := mul_le_mul_of_nonneg_right hR (by positivity)

/-- Strict comparison `a.val < b.val`. -/
def lt (a b : Dyad) : Bool :=
  if b.m == 0 then false
  else if a.m == 0 then true
  else if a.e ≤ b.e then decide (a.m < b.m <<< (b.e - a.e).toNat)
  else decide (a.m <<< (a.e - b.e).toNat < b.m)

lemma val_lt_of_lt {a b : Dyad} (h : a.lt b = true) : a.val < b.val := by
  unfold lt at h
  by_cases hb : b.m = 0
  · simp [hb] at h
  · simp only [beq_iff_eq, hb, ↓reduceIte] at h
    by_cases ha : a.m = 0
    · simp only [val, ha, Nat.cast_zero, zero_mul]
      have hb_pos : (0 : ℝ) < (b.m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      positivity
    · simp only [ha, ↓reduceIte] at h
      split_ifs at h with he
      · simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (a.m : ℝ) < (b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat := by exact_mod_cast h
        have hexp : (2 : ℝ) ^ (b.e - a.e).toNat * (2 : ℝ) ^ a.e = (2 : ℝ) ^ b.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold val
        calc
          (a.m : ℝ) * (2 : ℝ) ^ a.e < ((b.m : ℝ) * (2 : ℝ) ^ (b.e - a.e).toNat) * (2 : ℝ) ^ a.e :=
            mul_lt_mul_of_pos_right hR (by positivity)
          _ = (b.m : ℝ) * ((2 : ℝ) ^ (b.e - a.e).toNat * (2 : ℝ) ^ a.e) := by ring
          _ = (b.m : ℝ) * (2 : ℝ) ^ b.e := by rw [hexp]
      · push Not at he
        simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat < (b.m : ℝ) := by exact_mod_cast h
        have hexp : (2 : ℝ) ^ (a.e - b.e).toNat * (2 : ℝ) ^ b.e = (2 : ℝ) ^ a.e := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he.le), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        unfold val
        calc
          (a.m : ℝ) * (2 : ℝ) ^ a.e = ((a.m : ℝ) * (2 : ℝ) ^ (a.e - b.e).toNat) * (2 : ℝ) ^ b.e := by
            rw [mul_assoc, hexp]
          _ < (b.m : ℝ) * (2 : ℝ) ^ b.e := mul_lt_mul_of_pos_right hR (by positivity)

/-- Non-recursive bit-length helper (returns `s` such that `m >>> s < 2^(p+1)` for `m < 2^(p+512)`). -/
def shiftAmount (p m : ℕ) : ℕ :=
  let s0 := 0
  let (m, s0) := if (1 <<< (p + 1024)) ≤ m then (m >>> 1024, s0 + 1024) else (m, s0)
  let (m, s0) := if (1 <<< (p + 512)) ≤ m then (m >>> 512, s0 + 512) else (m, s0)
  let (m, s0) := if (1 <<< (p + 256)) ≤ m then (m >>> 256, s0 + 256) else (m, s0)
  let (m, s0) := if (1 <<< (p + 128)) ≤ m then (m >>> 128, s0 + 128) else (m, s0)
  let (m, s0) := if (1 <<< (p + 64)) ≤ m then (m >>> 64, s0 + 64) else (m, s0)
  let (m, s0) := if (1 <<< (p + 32)) ≤ m then (m >>> 32, s0 + 32) else (m, s0)
  let (m, s0) := if (1 <<< (p + 16)) ≤ m then (m >>> 16, s0 + 16) else (m, s0)
  let (m, s0) := if (1 <<< (p + 8)) ≤ m then (m >>> 8, s0 + 8) else (m, s0)
  let (m, s0) := if (1 <<< (p + 4)) ≤ m then (m >>> 4, s0 + 4) else (m, s0)
  let (m, s0) := if (1 <<< (p + 2)) ≤ m then (m >>> 2, s0 + 2) else (m, s0)
  if (1 <<< (p + 1)) ≤ m then s0 + 1 else s0

/-- Round down mantissa to at most `p + 1` bits (`val (roundDown p d) ≤ val d`). -/
def roundDown (p : ℕ) (d : Dyad) : Dyad :=
  let s := shiftAmount p d.m
  ⟨d.m >>> s, d.e + (s : ℤ)⟩

lemma val_roundDown_le (p : ℕ) (d : Dyad) : (d.roundDown p).val ≤ d.val := by
  unfold roundDown
  dsimp only
  set s : ℕ := shiftAmount p d.m
  unfold val
  rw [Nat.shiftRight_eq_div_pow, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hdiv : ((d.m / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ s ≤ (d.m : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d.m (2 ^ s)
  calc
    ((d.m / 2 ^ s : ℕ) : ℝ) * ((2 : ℝ) ^ d.e * (2 : ℝ) ^ s)
        = (((d.m / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ d.e := by ring
    _ ≤ (d.m : ℝ) * (2 : ℝ) ^ d.e := mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- Round up mantissa to at most `p + 1` bits (`val d ≤ val (roundUp p d)`). -/
def roundUp (p : ℕ) (d : Dyad) : Dyad :=
  let s := shiftAmount p d.m
  ⟨(d.m + (1 <<< s) - 1) >>> s, d.e + (s : ℤ)⟩

lemma val_le_roundUp (p : ℕ) (d : Dyad) : d.val ≤ (d.roundUp p).val := by
  unfold roundUp
  dsimp only
  set s : ℕ := shiftAmount p d.m
  unfold val
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hceil : d.m ≤ (d.m + 2 ^ s - 1) / 2 ^ s * 2 ^ s := by
    have hpos : 0 < 2 ^ s := by positivity
    have h1 := Nat.div_add_mod (d.m + 2 ^ s - 1) (2 ^ s)
    have h2 := Nat.mod_lt (d.m + 2 ^ s - 1) hpos
    rw [mul_comm] at h1
    omega
  have hR : (d.m : ℝ) ≤ (((d.m + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ s := by
    exact_mod_cast hceil
  calc
    (d.m : ℝ) * (2 : ℝ) ^ d.e
        ≤ ((((d.m + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ s) * (2 : ℝ) ^ d.e :=
          mul_le_mul_of_nonneg_right hR (by positivity)
    _ = (((d.m + 2 ^ s - 1) / 2 ^ s : ℕ) : ℝ) * ((2 : ℝ) ^ d.e * (2 : ℝ) ^ s) := by ring

/-- Rounded dyadic multiplication. -/
def mulLo (p : ℕ) (a b : Dyad) : Dyad := (a.mul b).roundDown p
def mulHi (p : ℕ) (a b : Dyad) : Dyad := (a.mul b).roundUp p

lemma val_mulLo_le (p : ℕ) (a b : Dyad) : (a.mulLo p b).val ≤ a.val * b.val := by
  rw [← val_mul]; exact val_roundDown_le p _

lemma val_le_mulHi (p : ℕ) (a b : Dyad) : a.val * b.val ≤ (a.mulHi p b).val := by
  rw [← val_mul]; exact val_le_roundUp p _

/-- Exact dyadic addition (shifts the larger exponent down to the smaller exponent). -/
def addExact (a b : Dyad) : Dyad :=
  if a.m == 0 then b
  else if b.m == 0 then a
  else if a.e ≤ b.e then ⟨a.m + (b.m <<< (b.e - a.e).toNat), a.e⟩
  else ⟨(a.m <<< (a.e - b.e).toNat) + b.m, b.e⟩

lemma val_addExact (a b : Dyad) : (a.addExact b).val = a.val + b.val := by
  unfold addExact
  by_cases ha : a.m = 0
  · simp [ha, val]
  · simp only [beq_iff_eq, ha, ↓reduceIte]
    by_cases hb : b.m = 0
    · simp [hb, val]
    · simp only [hb, ↓reduceIte]
      split_ifs with he
      · unfold val
        rw [Nat.cast_add, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc,
          ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          sub_add_cancel]
      · push Not at he
        unfold val
        rw [Nat.cast_add, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc,
          ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he.le), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          sub_add_cancel]

/-- Outward-rounded dyadic addition. -/
def addLo (p : ℕ) (a b : Dyad) : Dyad := (a.addExact b).roundDown p
def addHi (p : ℕ) (a b : Dyad) : Dyad := (a.addExact b).roundUp p

lemma val_addLo_le (p : ℕ) (a b : Dyad) : (a.addLo p b).val ≤ a.val + b.val := by
  rw [← val_addExact]; exact val_roundDown_le p _

lemma val_le_addHi (p : ℕ) (a b : Dyad) : a.val + b.val ≤ (a.addHi p b).val := by
  rw [← val_addExact]; exact val_le_roundUp p _

/-- Clamped dyadic subtraction lower bound: `(a.subLo b).val ≤ a.val - b.val` (when `b.val ≤ a.val`). -/
def subLo (a b : Dyad) : Dyad :=
  if a.le b then zero
  else if a.e ≤ b.e then ⟨a.m - (b.m <<< (b.e - a.e).toNat), a.e⟩
  else ⟨(a.m <<< (a.e - b.e).toNat) - b.m, b.e⟩

lemma val_subLo_le (a b : Dyad) : (a.subLo b).val ≤ max 0 (a.val - b.val) := by
  unfold subLo
  split_ifs with hle he
  · simp [val_zero]
  · refine le_trans ?_ (le_max_right 0 _)
    have hnat : b.m <<< (b.e - a.e).toNat ≤ a.m := by
      unfold le at hle
      by_cases ha : a.m = 0
      · simp [ha] at hle
      · by_cases hb : b.m = 0
        · simp [hb]
        · simp only [beq_iff_eq, ha, hb, he, ↓reduceIte, decide_eq_true_eq] at hle
          omega
    unfold val
    rw [Nat.cast_sub hnat, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_mul, mul_assoc,
      ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : b.e - a.e + a.e = b.e := by ring
    rw [hexp]
  · push Not at he
    refine le_trans ?_ (le_max_right 0 _)
    have hnat : b.m ≤ a.m <<< (a.e - b.e).toNat := by
      unfold le at hle
      by_cases ha : a.m = 0
      · simp [ha] at hle
      · by_cases hb : b.m = 0
        · simp [hb]
        · simp only [beq_iff_eq, ha, hb, not_le.mpr he, ↓reduceIte, decide_eq_true_eq] at hle
          omega
    unfold val
    rw [Nat.cast_sub hnat, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_mul, mul_assoc,
      ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr he.le), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : a.e - b.e + b.e = a.e := by ring
    rw [hexp]

/-- Outward-rounded dyadic division `a / b` (for `b.m > 0`). -/
def divLo (p : ℕ) (a b : Dyad) : Dyad :=
  if a.m == 0 || b.m == 0 then zero
  else
    let s : ℕ := p + shiftAmount 0 b.m + 2 - shiftAmount 0 a.m
    ⟨(a.m <<< s) / b.m, a.e - b.e - (s : ℤ)⟩

lemma val_divLo_le (p : ℕ) (a b : Dyad) (hb : b.m ≠ 0) :
    (a.divLo p b).val ≤ a.val / b.val := by
  unfold divLo
  by_cases ha : a.m = 0
  · simp [ha, val, zero]
  · have hcond : (a.m == 0 || b.m == 0) = false := by simp [ha, hb]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set s : ℕ := p + shiftAmount 0 b.m + 2 - shiftAmount 0 a.m
    have hb_pos : (0 : ℝ) < (b.m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    have hdiv : (((a.m <<< s) / b.m : ℕ) : ℝ) * (b.m : ℝ) ≤ (a.m : ℝ) * (2 : ℝ) ^ s := by
      have h1 : (a.m <<< s) / b.m * b.m ≤ a.m * 2 ^ s := by
        simpa [Nat.shiftLeft_eq] using Nat.div_mul_le_self (a.m <<< s) b.m
      exact_mod_cast h1
    unfold val
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (b.m : ℝ) * (2 : ℝ) ^ b.e)]
    calc
      (((a.m <<< s) / b.m : ℕ) : ℝ) * (2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * ((b.m : ℝ) * (2 : ℝ) ^ b.e)
          = ((((a.m <<< s) / b.m : ℕ) : ℝ) * (b.m : ℝ)) * ((2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * (2 : ℝ) ^ b.e) := by ring
      _ ≤ ((a.m : ℝ) * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * (2 : ℝ) ^ b.e) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (a.m : ℝ) * ((2 : ℝ) ^ (s : ℤ) * (2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * (2 : ℝ) ^ b.e) := by
            rw [zpow_natCast]; ring
      _ = (a.m : ℝ) * (2 : ℝ) ^ a.e := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2; ring

def divHi (p : ℕ) (a b : Dyad) : Dyad :=
  if a.m == 0 || b.m == 0 then zero
  else
    let s : ℕ := p + shiftAmount 0 b.m + 2 - shiftAmount 0 a.m
    ⟨((a.m <<< s) + b.m - 1) / b.m, a.e - b.e - (s : ℤ)⟩

lemma val_le_divHi (p : ℕ) (a b : Dyad) (hb : b.m ≠ 0) :
    a.val / b.val ≤ (a.divHi p b).val := by
  unfold divHi
  by_cases ha : a.m = 0
  · simp [ha, val, zero]
  · have hcond : (a.m == 0 || b.m == 0) = false := by simp [ha, hb]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set s : ℕ := p + shiftAmount 0 b.m + 2 - shiftAmount 0 a.m
    have hb_posN : 0 < b.m := Nat.pos_of_ne_zero hb
    have hceil : a.m * 2 ^ s ≤ ((a.m <<< s) + b.m - 1) / b.m * b.m := by
      rw [Nat.shiftLeft_eq]
      have h1 := Nat.div_add_mod (a.m * 2 ^ s + b.m - 1) b.m
      have h2 := Nat.mod_lt (a.m * 2 ^ s + b.m - 1) hb_posN
      rw [mul_comm] at h1
      omega
    have hR : (a.m : ℝ) * (2 : ℝ) ^ s ≤ ((((a.m <<< s) + b.m - 1) / b.m : ℕ) : ℝ) * (b.m : ℝ) := by
      exact_mod_cast hceil
    unfold val
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b.m : ℝ) * (2 : ℝ) ^ b.e)]
    calc
      (a.m : ℝ) * (2 : ℝ) ^ a.e
          = ((a.m : ℝ) * (2 : ℝ) ^ s) * ((2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * (2 : ℝ) ^ b.e) := by
            rw [← zpow_natCast, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have hexp : (s : ℤ) + (a.e - b.e - (s : ℤ)) + b.e = a.e := by ring
            rw [← add_assoc, hexp]
      _ ≤ ((((a.m <<< s) + b.m - 1) / b.m : ℕ) : ℝ) * (b.m : ℝ) *
            ((2 : ℝ) ^ (a.e - b.e - (s : ℤ)) * (2 : ℝ) ^ b.e) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by ring

/-- Structurally recursive binary exponentiation for `Dyad` (reduces cleanly in `decide +kernel`). -/
def powLoAux (p : ℕ) : ℕ → Dyad → ℕ → Dyad
  | 0, _, _ => one
  | fuel + 1, a, n =>
    if n == 0 then one
    else if n % 2 == 0 then powLoAux p fuel (a.mulLo p a) (n / 2)
    else a.mulLo p (powLoAux p fuel (a.mulLo p a) (n / 2))

def powLo (p : ℕ) (a : Dyad) (n : ℕ) : Dyad := powLoAux p (shiftAmount 0 n + 2) a n

lemma val_powLoAux_le (p fuel : ℕ) (a : Dyad) (n : ℕ) (hf : n < 2 ^ fuel) :
    (powLoAux p fuel a n).val ≤ a.val ^ n := by
  induction fuel generalizing a n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [powLoAux]
  | succ fuel ih =>
    unfold powLoAux
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have ih1 := ih (a.mulLo p a) (n / 2) hhalf
      have hsq : (a.mulLo p a).val ^ (n / 2) ≤ (a.val ^ 2) ^ (n / 2) :=
        pow_le_pow_left₀ (val_nonneg _) (by rw [sq]; exact val_mulLo_le p a a) _
      split_ifs with hev
      · have heq : 2 * (n / 2) = n := by omega
        exact ih1.trans (hsq.trans (by rw [← pow_mul, heq]))
      · have heq : 2 * (n / 2) + 1 = n := by omega
        refine (val_mulLo_le p a _).trans ?_
        calc
          a.val * (powLoAux p fuel (a.mulLo p a) (n / 2)).val
              ≤ a.val * (a.val ^ 2) ^ (n / 2) := mul_le_mul_of_nonneg_left (ih1.trans hsq) a.val_nonneg
          _ = a.val ^ (2 * (n / 2) + 1) := by rw [← pow_mul, pow_succ']
          _ = a.val ^ n := by rw [heq]

/-- Simple structural power `a^n` for small exponents (always exact in kernel). -/
def powLoSmall (p : ℕ) (a : Dyad) : ℕ → Dyad
  | 0 => one
  | n + 1 => a.mulLo p (powLoSmall p a n)

lemma val_powLoSmall_le (p : ℕ) (a : Dyad) (n : ℕ) : (powLoSmall p a n).val ≤ a.val ^ n := by
  induction n with
  | zero => simp [powLoSmall]
  | succ n ih =>
    exact (val_mulLo_le p a _).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih a.val_nonneg)

def powHiSmall (p : ℕ) (a : Dyad) : ℕ → Dyad
  | 0 => one
  | n + 1 => a.mulHi p (powHiSmall p a n)

lemma val_le_powHiSmall (p : ℕ) (a : Dyad) (n : ℕ) : a.val ^ n ≤ (powHiSmall p a n).val := by
  induction n with
  | zero => simp [powHiSmall]
  | succ n ih =>
    refine le_trans ?_ (val_le_mulHi p a _)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ih a.val_nonneg

def powHiAux (p : ℕ) : ℕ → Dyad → ℕ → Dyad
  | 0, _, _ => one
  | fuel + 1, a, n =>
    if n == 0 then one
    else if n % 2 == 0 then powHiAux p fuel (a.mulHi p a) (n / 2)
    else a.mulHi p (powHiAux p fuel (a.mulHi p a) (n / 2))

lemma val_le_powHiAux (p fuel : ℕ) (a : Dyad) (n : ℕ) (hf : n < 2 ^ fuel) :
    a.val ^ n ≤ (powHiAux p fuel a n).val := by
  induction fuel generalizing a n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [powHiAux]
  | succ fuel ih =>
    unfold powHiAux
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [beq_iff_eq, hn0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have ih1 := ih (a.mulHi p a) (n / 2) hhalf
      have hsq : (a.val ^ 2) ^ (n / 2) ≤ (a.mulHi p a).val ^ (n / 2) :=
        pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact val_le_mulHi p a a) _
      split_ifs with hev
      · have heq : 2 * (n / 2) = n := by omega
        have hpow : a.val ^ n = (a.val ^ 2) ^ (n / 2) := by rw [← pow_mul, heq]
        rw [hpow]
        exact hsq.trans ih1
      · have heq : 2 * (n / 2) + 1 = n := by omega
        refine le_trans ?_ (val_le_mulHi p a _)
        calc
          a.val ^ n = a.val ^ (2 * (n / 2) + 1) := by rw [heq]
          _ = a.val * (a.val ^ 2) ^ (n / 2) := by rw [← pow_mul, pow_succ']
          _ ≤ a.val * (powHiAux p fuel (a.mulHi p a) (n / 2)).val :=
                mul_le_mul_of_nonneg_left (hsq.trans ih1) a.val_nonneg

/-- Check `d.val ≤ 2 ^ (-(q : ℝ) / 100)` via exact 100th-power `Nat` inequality. -/
def lePow2Neg100 (d : Dyad) (q : ℕ) : Bool :=
  if d.m == 0 then true
  else
    let exp : ℤ := 100 * d.e + (q : ℤ)
    if exp ≤ 0 then decide (d.m ^ 100 ≤ 1 <<< (-exp).toNat)
    else decide (d.m ^ 100 <<< exp.toNat ≤ 1)

lemma val_le_pow2_neg100 {d : Dyad} {q : ℕ} (h : d.lePow2Neg100 q = true) :
    d.val ≤ (2 : ℝ) ^ (-(q : ℝ) / 100) := by
  unfold lePow2Neg100 at h
  by_cases hm : d.m = 0
  · simp only [val, hm, Nat.cast_zero, zero_mul]
    exact Real.rpow_nonneg (by norm_num) _
  · simp only [beq_iff_eq, hm, ↓reduceIte] at h
    have hpow100 : d.val ^ 100 ≤ ((2 : ℝ) ^ (-(q : ℝ) / 100)) ^ 100 := by
      have hrhs : ((2 : ℝ) ^ (-(q : ℝ) / 100)) ^ 100 = (2 : ℝ) ^ (-(q : ℤ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have harg : -(q : ℝ) / 100 * (100 : ℕ) = (((-(q : ℤ)) : ℤ) : ℝ) := by push_cast; ring
        rw [harg, Real.rpow_intCast]
      rw [hrhs]
      unfold val
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ d.e) 100, ← zpow_mul]
      have h100 : d.e * ((100 : ℕ) : ℤ) = 100 * d.e := by ring
      rw [h100]
      split_ifs at h with hexp
      · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at h
        have hR : (d.m : ℝ) ^ 100 ≤ (2 : ℝ) ^ (-(100 * d.e + (q : ℤ))).toNat := by exact_mod_cast h
        calc
          (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e)
              ≤ (2 : ℝ) ^ (-(100 * d.e + (q : ℤ))).toNat * (2 : ℝ) ^ (100 * d.e) :=
                mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (2 : ℝ) ^ (-(q : ℤ)) := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 1; ring
      · push Not at hexp
        simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e + (q : ℤ)).toNat ≤ 1 := by exact_mod_cast h
        calc
          (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e)
              = ((d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e + (q : ℤ)).toNat) * (2 : ℝ) ^ (-(q : ℤ)) := by
                rw [mul_assoc, ← zpow_natCast (2 : ℝ) (100 * d.e + (q : ℤ)).toNat,
                  Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 2; ring
          _ ≤ 1 * (2 : ℝ) ^ (-(q : ℤ)) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (2 : ℝ) ^ (-(q : ℤ)) := one_mul _
    exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (Real.rpow_nonneg (by norm_num) _) hpow100

/-- Check `2 ^ (-(q : ℝ) / 100) ≤ d.val` via exact 100th-power `Nat` inequality. -/
def gePow2Neg100 (d : Dyad) (q : ℕ) : Bool :=
  if d.m == 0 then false
  else
    let exp : ℤ := 100 * d.e + (q : ℤ)
    if exp ≤ 0 then decide (1 <<< (-exp).toNat ≤ d.m ^ 100)
    else decide (1 ≤ d.m ^ 100 <<< exp.toNat)

lemma pow2_neg100_le_val {d : Dyad} {q : ℕ} (h : d.gePow2Neg100 q = true) :
    (2 : ℝ) ^ (-(q : ℝ) / 100) ≤ d.val := by
  unfold gePow2Neg100 at h
  by_cases hm : d.m = 0
  · simp [hm] at h
  · simp only [beq_iff_eq, hm, ↓reduceIte] at h
    have hpow100 : ((2 : ℝ) ^ (-(q : ℝ) / 100)) ^ 100 ≤ d.val ^ 100 := by
      have hlhs : ((2 : ℝ) ^ (-(q : ℝ) / 100)) ^ 100 = (2 : ℝ) ^ (-(q : ℤ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have harg : -(q : ℝ) / 100 * (100 : ℕ) = (((-(q : ℤ)) : ℤ) : ℝ) := by push_cast; ring
        rw [harg, Real.rpow_intCast]
      rw [hlhs]
      unfold val
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ d.e) 100, ← zpow_mul]
      have h100 : d.e * ((100 : ℕ) : ℤ) = 100 * d.e := by ring
      rw [h100]
      split_ifs at h with hexp
      · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at h
        have hR : (2 : ℝ) ^ (-(100 * d.e + (q : ℤ))).toNat ≤ (d.m : ℝ) ^ 100 := by exact_mod_cast h
        calc
          (2 : ℝ) ^ (-(q : ℤ))
              = (2 : ℝ) ^ (-(100 * d.e + (q : ℤ))).toNat * (2 : ℝ) ^ (100 * d.e) := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 1; ring
          _ ≤ (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e) :=
                mul_le_mul_of_nonneg_right hR (by positivity)
      · push Not at hexp
        simp only [decide_eq_true_eq, Nat.shiftLeft_eq] at h
        have hR : (1 : ℝ) ≤ (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e + (q : ℤ)).toNat := by exact_mod_cast h
        calc
          (2 : ℝ) ^ (-(q : ℤ)) = 1 * (2 : ℝ) ^ (-(q : ℤ)) := (one_mul _).symm
          _ ≤ ((d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e + (q : ℤ)).toNat) * (2 : ℝ) ^ (-(q : ℤ)) :=
                mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (d.m : ℝ) ^ 100 * (2 : ℝ) ^ (100 * d.e) := by
                rw [mul_assoc, ← zpow_natCast (2 : ℝ) (100 * d.e + (q : ℤ)).toNat,
                  Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 2; ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) d.val_nonneg hpow100

end Dyad

/-! ### Certified bounds on `π`, `ln 2`, `exp`, and `cos` -/

/-- Certified 64-bit dyadic enclosure for `π`. -/
def piLo : Dyad := ⟨57952155664616982739, -64⟩
def piHi : Dyad := ⟨57952155664616982740, -64⟩

lemma piLo_le_pi : piLo.val ≤ Real.pi := by
  have h1 := Real.pi_gt_d20
  unfold piLo Dyad.val
  norm_num at h1 ⊢
  linarith

lemma pi_le_piHi : Real.pi ≤ piHi.val := by
  have h1 := Real.pi_lt_d20
  unfold piHi Dyad.val
  norm_num at h1 ⊢
  linarith

/-- Kernel-friendly recursive sum over `0, ..., n - 1`. -/
def sumUp {α : Type*} [Add α] [Zero α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | n + 1 => sumUp f n + f n

lemma sumUp_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    sumUp f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp, ih, Finset.sum_range_succ]

/-- Certified `exp` bounds for rational `x` with `|x| ≤ 1/2` via 16-term Taylor series + `Real.exp_bound`. -/
def taylorExpQ (q : ℚ) (N : ℕ) : ℚ :=
  sumUp (fun k => q ^ k / (Nat.factorial k : ℚ)) N

lemma taylorExpQ_eq (q : ℚ) (N : ℕ) :
    taylorExpQ q N = ∑ k ∈ Finset.range N, q ^ k / (Nat.factorial k : ℚ) :=
  sumUp_eq _ N

lemma exp_abs_sub_taylor_le {x : ℝ} (hx : |x| ≤ 1) {N : ℕ} (hN : 0 < N) :
    |Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ)| ≤
      |x| ^ N * ((N.succ : ℝ) / ((Nat.factorial N : ℝ) * (N : ℝ))) :=
  Real.exp_bound hx hN

/-- Certified `exp(r)` bounds for a signed dyadic `r = s * 2^e` with `|r| ≤ 1/2`,
returning a 64-bit `Dyad` bracket `[expSmallLo r, expSmallHi r]`. -/
def expSmallTerm (s : ℤ) (e : ℤ) (k : ℕ) : ℚ :=
  ((s : ℚ) * (2 : ℚ) ^ e) ^ k / (Nat.factorial k : ℚ)

/-- Compute `∑_{k=0}^{15} r^k / k!` as a `ℚ` for `r = s * 2^e`. -/
def expSmallPoly (r : SDyad) : ℚ :=
  let rq : ℚ := (r.s : ℚ) * (2 : ℚ) ^ r.e
  let rec go : ℕ → ℚ → ℚ → ℚ
    | 0, _, acc => acc
    | k + 1, term, acc =>
      let idx := 16 - (k + 1)
      let nextTerm := term * rq / ((idx + 1 : ℕ) : ℚ)
      go k nextTerm (acc + term)
  go 16 1 0

/-- Exact `Dyad` lower/upper conversion from a nonnegative rational `q` at binary scale `2^(-64)`. -/
def ratToDyadLo (q : ℚ) : Dyad :=
  if q ≤ 0 then Dyad.zero
  else ⟨((q.num * (1 <<< 64)) / (q.den : ℤ)).toNat, -64⟩

def ratToDyadHi (q : ℚ) : Dyad :=
  if q ≤ 0 then Dyad.zero
  else ⟨(((q.num * (1 <<< 64)) + (q.den : ℤ) - 1) / (q.den : ℤ)).toNat, -64⟩

lemma ratToDyadLo_le (q : ℚ) : (ratToDyadLo q).val ≤ max 0 (q : ℝ) := by
  unfold ratToDyadLo
  split_ifs with hq
  · simp [Dyad.val_zero]
  · push Not at hq
    refine le_trans ?_ (le_max_right 0 _)
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hden_pos : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.pos
    have hdiv_nn : 0 ≤ q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) :=
      Int.ediv_nonneg (by positivity) hden_pos.le
    have hdiv_le : (q.num * (1 <<< 64 : ℤ) / (q.den : ℤ)) * (q.den : ℤ) ≤ q.num * (1 <<< 64 : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (q.num * (1 <<< 64 : ℤ)) (q.den : ℤ)
      have h2 := Int.emod_nonneg (q.num * (1 <<< 64 : ℤ)) hden_pos.ne'
      linarith
    unfold Dyad.val
    have htoNat : (((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ)).toNat : ℕ) : ℝ) =
        ((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiv_nn
    rw [htoNat, Rat.cast_def]
    have hR : ((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (2 : ℝ) ^ (64 : ℤ) := by
      have hshift : ((1 <<< 64 : ℤ) : ℝ) = (2 : ℝ) ^ (64 : ℤ) := by norm_num
      have hR' : ((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) := by
        exact_mod_cast hdiv_le
      rwa [hshift] at hR'
    have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    rw [le_div_iff₀ hdenR]
    calc
      ((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-64 : ℤ) * (q.den : ℝ)
          = (((q.num * (1 <<< 64 : ℤ) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ)) * (2 : ℝ) ^ (-64 : ℤ) := by ring
      _ ≤ ((q.num : ℝ) * (2 : ℝ) ^ (64 : ℤ)) * (2 : ℝ) ^ (-64 : ℤ) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
      _ = (q.num : ℝ) := by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

lemma le_ratToDyadHi (q : ℚ) (hq : 0 ≤ q) : (q : ℝ) ≤ (ratToDyadHi q).val := by
  unfold ratToDyadHi
  split_ifs with hq0
  · have : q = 0 := le_antisymm hq0 hq
    simp [this, Dyad.val_zero]
  · push Not at hq0
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
    have hden_pos : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.pos
    have hnum_ge : (0 : ℤ) ≤ q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1 := by
      have h1 : (1 : ℤ) ≤ (q.den : ℤ) := hden_pos
      have h2 : (0 : ℤ) ≤ q.num * (1 <<< 64 : ℤ) := mul_nonneg hnum_pos.le (by decide)
      omega
    have hdiv_nn : (0 : ℤ) ≤ (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) :=
      Int.ediv_nonneg hnum_ge hden_pos.le
    have hceil : q.num * (1 <<< 64 : ℤ) ≤
        ((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ)) * (q.den : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) (q.den : ℤ)
      have h2 := Int.emod_lt_of_pos (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) hden_pos
      linarith
    unfold Dyad.val
    have htoNat : ((((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ)).toNat : ℕ) : ℝ) =
        (((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiv_nn
    rw [htoNat, Rat.cast_def]
    have hdenR : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hR : (q.num : ℝ) * (2 : ℝ) ^ (64 : ℤ) ≤
        (((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
      have hshift : ((1 <<< 64 : ℤ) : ℝ) = (2 : ℝ) ^ (64 : ℤ) := by norm_num
      have hR' : (q.num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) ≤
          (((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
        exact_mod_cast hceil
      rwa [hshift] at hR'
    rw [div_le_iff₀ hdenR]
    calc
      (q.num : ℝ) = ((q.num : ℝ) * (2 : ℝ) ^ (64 : ℤ)) * (2 : ℝ) ^ (-64 : ℤ) := by
        rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ ((((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ)) * (2 : ℝ) ^ (-64 : ℤ) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by ring

/-- Pure-integer exact 16-term Taylor numerator for `exp(num / den)` over common denominator
`D = 15! * den^15`. Reduces directly in `decide +kernel` without `ℚ` GCD overhead. -/
def expSmallNum (num : ℤ) (den : ℕ) : ℤ :=
  sumUp (fun k => num ^ k * (den : ℤ) ^ (15 - k) * ((Nat.factorial 15 / Nat.factorial k : ℕ) : ℤ)) 16

def expSmallDen (den : ℕ) : ℕ :=
  Nat.factorial 15 * den ^ 15

lemma expSmallNum_div_den (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (expSmallNum num den : ℝ) / (expSmallDen den : ℝ) =
      ∑ k ∈ Finset.range 16, ((num : ℝ) / (den : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
  unfold expSmallNum expSmallDen
  rw [sumUp_eq, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk15 : k ≤ 15 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdvd : Nat.factorial k ∣ Nat.factorial 15 := Nat.factorial_dvd_factorial hk15
  have hfac_eq : ((Nat.factorial 15 / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ) = (Nat.factorial 15 : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hden_pow : (den : ℝ) ^ k * (den : ℝ) ^ (15 - k) = (den : ℝ) ^ 15 := by
    rw [← pow_add, Nat.add_sub_of_le hk15]
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hfacK : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac15 : (Nat.factorial 15 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 15)
  push_cast
  rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
  calc
    (num : ℝ) ^ k * (den : ℝ) ^ (15 - k) * ((Nat.factorial 15 / Nat.factorial k : ℕ) : ℝ) * ((den : ℝ) ^ k * (Nat.factorial k : ℝ))
        = (num : ℝ) ^ k * ((den : ℝ) ^ k * (den : ℝ) ^ (15 - k)) * (((Nat.factorial 15 / Nat.factorial k : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by ring
    _ = (num : ℝ) ^ k * ((Nat.factorial 15 : ℝ) * (den : ℝ) ^ 15) := by rw [hden_pow, hfac_eq]; ring

/-- Pure-`ℕ` 16-term Horner evaluator for `exp(±p / q)` over common denominator `15! * q^15`:
returns `(evenSum, oddSum, den)` using only GMP-accelerated `Nat` ops in the Lean 4 kernel. -/
def expSmallPosNeg (p q : ℕ) : ℕ × ℕ × ℕ :=
  let x2 := p * p
  let q2 := q * q
  let q4 := q2 * q2
  let q6 := q4 * q2
  let q8 := q4 * q4
  let q10 := q8 * q2
  let q12 := q8 * q4
  let q14 := q12 * q2
  let pe := 1307674368000 * q14 + x2 * (653837184000 * q12 + x2 * (54486432000 * q10 +
    x2 * (1816214400 * q8 + x2 * (32432400 * q6 + x2 * (360360 * q4 + x2 * (2730 * q2 + x2 * 15))))))
  let po := 1307674368000 * q14 + x2 * (217945728000 * q12 + x2 * (10897286400 * q10 +
    x2 * (259459200 * q8 + x2 * (3603600 * q6 + x2 * (32760 * q4 + x2 * (210 * q2 + x2))))))
  (pe * q, po * p, 1307674368000 * (q14 * q))

lemma expSmallPosNeg_spec (num : ℤ) (den : ℕ) :
    (expSmallPosNeg num.natAbs den).2.2 = expSmallDen den ∧
    (if 0 ≤ num then ((expSmallPosNeg num.natAbs den).1 : ℤ) + ((expSmallPosNeg num.natAbs den).2.1 : ℤ)
     else ((expSmallPosNeg num.natAbs den).1 : ℤ) - ((expSmallPosNeg num.natAbs den).2.1 : ℤ)) =
      expSmallNum num den := by
  constructor
  · simp only [expSmallPosNeg, expSmallDen, Nat.factorial]; ring
  · split_ifs with h0
    · simp only [expSmallPosNeg, expSmallNum, sumUp, Nat.factorial]
      push_cast
      rw [abs_of_nonneg h0]; ring
    · push Not at h0
      simp only [expSmallPosNeg, expSmallNum, sumUp, Nat.factorial]
      push_cast
      rw [abs_of_neg h0]; ring

/-- Pure-`ℕ` certified `exp(num / den)` bounds for `|num / den| ≤ 1/2` (scale `2^(-64)`). -/
def expSmallLoInt (num : ℤ) (den : ℕ) : Dyad :=
  let (ev, od, D) := expSmallPosNeg num.natAbs den
  if 0 ≤ num then
    let q := ((ev + od) <<< 64) / D
    if q ≤ 16 then Dyad.zero else ⟨q - 16, -64⟩
  else if ev ≤ od then Dyad.zero
  else
    let q := ((ev - od) <<< 64) / D
    if q ≤ 16 then Dyad.zero else ⟨q - 16, -64⟩

def expSmallHiInt (num : ℤ) (den : ℕ) : Dyad :=
  let (ev, od, D) := expSmallPosNeg num.natAbs den
  if 0 ≤ num then
    ⟨(((ev + od) <<< 64) + D - 1) / D + 16, -64⟩
  else if ev ≤ od then ⟨16, -64⟩
  else
    ⟨(((ev - od) <<< 64) + D - 1) / D + 16, -64⟩

lemma expSmallLoInt_le {num : ℤ} {den : ℕ} (hden : 0 < den) (habs : 2 * |num| ≤ (den : ℤ)) :
    (expSmallLoInt num den).val ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hqR : |(num : ℝ) / (den : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]
    have h1 : 2 * |(num : ℝ)| ≤ (den : ℝ) := by exact_mod_cast habs
    linarith
  have hbd := Real.exp_bound (x := (num : ℝ) / (den : ℝ)) (n := 16) (by linarith) (by norm_num)
  have herr : |(num : ℝ) / (den : ℝ)| ^ 16 * ((17 : ℝ) / ((Nat.factorial 16 : ℝ) * 16)) ≤ 16 * (2 : ℝ) ^ (-64 : ℤ) := by
    have hpow : |(num : ℝ) / (den : ℝ)| ^ 16 ≤ (1 / 2 : ℝ) ^ 16 := pow_le_pow_left₀ (abs_nonneg _) hqR 16
    have hconst : (1 / 2 : ℝ) ^ 16 * ((17 : ℝ) / ((Nat.factorial 16 : ℝ) * 16)) ≤ 16 * (2 : ℝ) ^ (-64 : ℤ) := by
      norm_num [Nat.factorial]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hconst
  obtain ⟨hD_eq, hN_eq⟩ := expSmallPosNeg_spec num den
  set res := expSmallPosNeg num.natAbs den
  have hD_posN : 0 < res.2.2 := by rw [hD_eq]; unfold expSmallDen; positivity
  have hDR : (0 : ℝ) < (res.2.2 : ℝ) := Nat.cast_pos.mpr hD_posN
  have hND : (expSmallNum num den : ℝ) / (res.2.2 : ℝ) =
      ∑ k ∈ Finset.range 16, ((num : ℝ) / (den : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
    rw [hD_eq]; exact expSmallNum_div_den num hden
  have hmain : ∀ M : ℕ, (M : ℝ) = (expSmallNum num den : ℝ) →
      (if ((M <<< 64) / res.2.2) ≤ 16 then Dyad.zero else ⟨((M <<< 64) / res.2.2) - 16, -64⟩).val ≤
        Real.exp ((num : ℝ) / (den : ℝ)) := by
    intro M hM
    split_ifs with hq
    · simp [Dyad.val_zero, (Real.exp_pos _).le]
    · push Not at hq
      have hdiv_le : ((M <<< 64) / res.2.2 : ℕ) * res.2.2 ≤ M * 2 ^ 64 := by
        simpa [Nat.shiftLeft_eq] using Nat.div_mul_le_self (M <<< 64) res.2.2
      have hdivR : (((M <<< 64) / res.2.2 : ℕ) : ℝ) ≤ (M : ℝ) / (res.2.2 : ℝ) * (2 : ℝ) ^ (64 : ℤ) := by
        rw [← mul_div_right_comm, le_div_iff₀ hDR]
        have h1 : (((M <<< 64) / res.2.2 : ℕ) : ℝ) * (res.2.2 : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (64 : ℕ) := by
          exact_mod_cast hdiv_le
        simpa using h1
      have hsubR : ((((M <<< 64) / res.2.2 - 16 : ℕ) : ℝ)) = (((M <<< 64) / res.2.2 : ℕ) : ℝ) - 16 := by
        rw [Nat.cast_sub hq.le]; norm_num
      have hpoly_le : (⟨((M <<< 64) / res.2.2) - 16, -64⟩ : Dyad).val ≤
          (M : ℝ) / (res.2.2 : ℝ) - 16 * (2 : ℝ) ^ (-64 : ℤ) := by
        unfold Dyad.val
        rw [hsubR]
        have hmul := mul_le_mul_of_nonneg_right hdivR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-64 : ℤ))
        have hcancel : (M : ℝ) / (res.2.2 : ℝ) * (2 : ℝ) ^ (64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) = (M : ℝ) / (res.2.2 : ℝ) := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith
      rw [hM, hND] at hpoly_le
      rw [abs_le] at hbd
      linarith
  unfold expSmallLoInt
  dsimp only
  by_cases h0 : 0 ≤ num
  · simp only [h0, ↓reduceIte]
    have hM : ((res.1 + res.2.1 : ℕ) : ℝ) = (expSmallNum num den : ℝ) := by
      simp only [h0, ↓reduceIte] at hN_eq
      rw [← hN_eq]; push_cast; rfl
    exact hmain (res.1 + res.2.1) hM
  · simp only [h0, ↓reduceIte]
    by_cases hle : res.1 ≤ res.2.1
    · change (if res.1 ≤ res.2.1 then Dyad.zero else _).val ≤ _
      simp only [hle, ↓reduceIte, Dyad.val_zero]; exact (Real.exp_pos _).le
    · change (if res.1 ≤ res.2.1 then Dyad.zero else _).val ≤ _
      simp only [hle, ↓reduceIte]
      have hM : ((res.1 - res.2.1 : ℕ) : ℝ) = (expSmallNum num den : ℝ) := by
        simp only [h0, ↓reduceIte] at hN_eq
        rw [← hN_eq, Nat.cast_sub (Nat.le_of_not_le hle)]; push_cast; rfl
      exact hmain (res.1 - res.2.1) hM

lemma le_expSmallHiInt {num : ℤ} {den : ℕ} (hden : 0 < den) (habs : 2 * |num| ≤ (den : ℤ)) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expSmallHiInt num den).val := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hqR : |(num : ℝ) / (den : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]
    have h1 : 2 * |(num : ℝ)| ≤ (den : ℝ) := by exact_mod_cast habs
    linarith
  have hbd := Real.exp_bound (x := (num : ℝ) / (den : ℝ)) (n := 16) (by linarith) (by norm_num)
  have herr : |(num : ℝ) / (den : ℝ)| ^ 16 * ((17 : ℝ) / ((Nat.factorial 16 : ℝ) * 16)) ≤ 16 * (2 : ℝ) ^ (-64 : ℤ) := by
    have hpow : |(num : ℝ) / (den : ℝ)| ^ 16 ≤ (1 / 2 : ℝ) ^ 16 := pow_le_pow_left₀ (abs_nonneg _) hqR 16
    have hconst : (1 / 2 : ℝ) ^ 16 * ((17 : ℝ) / ((Nat.factorial 16 : ℝ) * 16)) ≤ 16 * (2 : ℝ) ^ (-64 : ℤ) := by
      norm_num [Nat.factorial]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hconst
  obtain ⟨hD_eq, hN_eq⟩ := expSmallPosNeg_spec num den
  set res := expSmallPosNeg num.natAbs den
  have hD_posN : 0 < res.2.2 := by rw [hD_eq]; unfold expSmallDen; positivity
  have hDR : (0 : ℝ) < (res.2.2 : ℝ) := Nat.cast_pos.mpr hD_posN
  have hND : (expSmallNum num den : ℝ) / (res.2.2 : ℝ) =
      ∑ k ∈ Finset.range 16, ((num : ℝ) / (den : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
    rw [hD_eq]; exact expSmallNum_div_den num hden
  have hmain : ∀ M : ℕ, (M : ℝ) = (expSmallNum num den : ℝ) →
      Real.exp ((num : ℝ) / (den : ℝ)) ≤
        (⟨(((M <<< 64) + res.2.2 - 1) / res.2.2) + 16, -64⟩ : Dyad).val := by
    intro M hM
    have hceil : M * 2 ^ 64 ≤ (((M <<< 64) + res.2.2 - 1) / res.2.2) * res.2.2 := by
      rw [Nat.shiftLeft_eq]
      have h1 := Nat.div_add_mod (M * 2 ^ 64 + res.2.2 - 1) res.2.2
      have h2 := Nat.mod_lt (M * 2 ^ 64 + res.2.2 - 1) hD_posN
      rw [mul_comm] at h1; omega
    have hdivR : (M : ℝ) / (res.2.2 : ℝ) * (2 : ℝ) ^ (64 : ℤ) ≤
        ((((M <<< 64) + res.2.2 - 1) / res.2.2 : ℕ) : ℝ) := by
      rw [← mul_div_right_comm, div_le_iff₀ hDR]
      have h1 : (M : ℝ) * (2 : ℝ) ^ (64 : ℕ) ≤ ((((M <<< 64) + res.2.2 - 1) / res.2.2 : ℕ) : ℝ) * (res.2.2 : ℝ) := by
        exact_mod_cast hceil
      simpa using h1
    unfold Dyad.val
    dsimp only
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_right hdivR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-64 : ℤ))
    have hcancel : (M : ℝ) / (res.2.2 : ℝ) * (2 : ℝ) ^ (64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) = (M : ℝ) / (res.2.2 : ℝ) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hM, hND] at hmul hcancel
    rw [abs_le] at hbd
    linarith
  unfold expSmallHiInt
  dsimp only
  split_ifs with h0 hle
  · have hM : ((res.1 + res.2.1 : ℕ) : ℝ) = (expSmallNum num den : ℝ) := by
      simp only [h0, ↓reduceIte] at hN_eq
      rw [← hN_eq]; push_cast; rfl
    exact hmain (res.1 + res.2.1) hM
  · have hneg : (expSmallNum num den : ℝ) ≤ 0 := by
      simp only [h0, ↓reduceIte] at hN_eq
      rw [← hN_eq]; push_cast
      have : (res.1 : ℝ) ≤ (res.2.1 : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hdiv_le0 : (expSmallNum num den : ℝ) / (res.2.2 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hDR.le
    rw [hND] at hdiv_le0
    rw [abs_le] at hbd
    unfold Dyad.val; norm_num at hbd herr ⊢; linarith
  · push Not at hle
    have hM : ((res.1 - res.2.1 : ℕ) : ℝ) = (expSmallNum num den : ℝ) := by
      simp only [h0, ↓reduceIte] at hN_eq
      rw [← hN_eq, Nat.cast_sub hle.le]; push_cast; rfl
    exact hmain (res.1 - res.2.1) hM

/-- Certified `exp(q)` lower/upper bounds on `|q| ≤ 1/2` via pure-integer `expSmallLoInt`/`HiInt`. -/
def expSmallLoQ (q : ℚ) : Dyad := expSmallLoInt q.num q.den
def expSmallHiQ (q : ℚ) : Dyad := expSmallHiInt q.num q.den

lemma expSmallLoQ_le {q : ℚ} (hq : |q| ≤ 1 / 2) :
    (expSmallLoQ q).val ≤ Real.exp (q : ℝ) := by
  have habs : 2 * |q.num| ≤ (q.den : ℤ) := by
    have h1 : |(q : ℝ)| ≤ 1 / 2 := by rw [← Rat.cast_abs]; simpa using (Rat.cast_le (K := ℝ)).mpr hq
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (q.den : ℝ)) (Nat.cast_pos.mpr q.pos),
      div_le_iff₀ (Nat.cast_pos.mpr q.pos)] at h1
    have h2 : (2 * |q.num| : ℝ) ≤ (q.den : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have h := expSmallLoInt_le q.pos habs
  rwa [← Rat.cast_def] at h

lemma le_expSmallHiQ {q : ℚ} (hq : |q| ≤ 1 / 2) :
    Real.exp (q : ℝ) ≤ (expSmallHiQ q).val := by
  have habs : 2 * |q.num| ≤ (q.den : ℤ) := by
    have h1 : |(q : ℝ)| ≤ 1 / 2 := by rw [← Rat.cast_abs]; simpa using (Rat.cast_le (K := ℝ)).mpr hq
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (q.den : ℝ)) (Nat.cast_pos.mpr q.pos),
      div_le_iff₀ (Nat.cast_pos.mpr q.pos)] at h1
    have h2 : (2 * |q.num| : ℝ) ≤ (q.den : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have h := le_expSmallHiInt q.pos habs
  rwa [← Rat.cast_def] at h

/-- Certified 64-bit dyadic enclosure for `ln 2` (`0.693147180559945309417...`). -/
def ln2LoNum : ℤ := 12786308645202655500
def ln2HiNum : ℤ := 12786308645202655800
def ln2Den : ℕ := 2 ^ 64
def ln2LoQ : ℚ := (ln2LoNum : ℚ) / (ln2Den : ℚ)
def ln2HiQ : ℚ := (ln2HiNum : ℚ) / (ln2Den : ℚ)

lemma ln2Lo_le_log2 : (ln2LoQ : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  have h4 : Real.exp (ln2LoQ : ℝ) = (Real.exp ((ln2LoNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ))) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; unfold ln2LoQ; push_cast; ring
  rw [h4]
  have hsmall : Real.exp ((ln2LoNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ)) ≤ (expSmallHiInt ln2LoNum (4 * ln2Den)).val :=
    le_expSmallHiInt (by decide) (by decide)
  have hcheck : ((expSmallHiInt ln2LoNum (4 * ln2Den)).powHiSmall 80 4).le (Dyad.ofNat 2) = true := by
    decide +kernel
  calc
    (Real.exp ((ln2LoNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ))) ^ 4
        ≤ (expSmallHiInt ln2LoNum (4 * ln2Den)).val ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hsmall 4
    _ ≤ ((expSmallHiInt ln2LoNum (4 * ln2Den)).powHiSmall 80 4).val := Dyad.val_le_powHiSmall 80 _ 4
    _ ≤ (Dyad.ofNat 2).val := Dyad.val_le_of_le hcheck
    _ = 2 := by simp

lemma log2_le_ln2Hi : Real.log 2 ≤ (ln2HiQ : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  have h4 : Real.exp (ln2HiQ : ℝ) = (Real.exp ((ln2HiNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ))) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; unfold ln2HiQ; push_cast; ring
  rw [h4]
  have hsmall : (expSmallLoInt ln2HiNum (4 * ln2Den)).val ≤ Real.exp ((ln2HiNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ)) :=
    expSmallLoInt_le (by decide) (by decide)
  have hcheck : (Dyad.ofNat 2).le ((expSmallLoInt ln2HiNum (4 * ln2Den)).powLoSmall 80 4) = true := by
    decide +kernel
  calc
    (2 : ℝ) = (Dyad.ofNat 2).val := by simp
    _ ≤ ((expSmallLoInt ln2HiNum (4 * ln2Den)).powLoSmall 80 4).val := Dyad.val_le_of_le hcheck
    _ ≤ (expSmallLoInt ln2HiNum (4 * ln2Den)).val ^ 4 := Dyad.val_powLoSmall_le 80 _ 4
    _ ≤ (Real.exp ((ln2HiNum : ℝ) / ((4 * ln2Den : ℕ) : ℝ))) ^ 4 := pow_le_pow_left₀ (Dyad.val_nonneg _) hsmall 4

/-- Pure-integer 64-bit floor of `q * 2^64` (avoids `Rat.floor` and `Nat.gcd` in `decide +kernel`). -/
def ratFloor64 (q : ℚ) : ℤ :=
  (q.num * (1 <<< 64 : ℤ)) / (q.den : ℤ)

/-- Pure-integer 64-bit ceiling of `q * 2^64`. -/
def ratCeil64 (q : ℚ) : ℤ :=
  (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ)

lemma ratFloor64_le (q : ℚ) : (ratFloor64 q : ℝ) / (ln2Den : ℝ) ≤ (q : ℝ) := by
  unfold ratFloor64 ln2Den
  have hden_pos : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.pos
  have hdiv_le : ((q.num * (1 <<< 64 : ℤ)) / (q.den : ℤ)) * (q.den : ℤ) ≤ q.num * (1 <<< 64 : ℤ) := by
    have h1 := Int.mul_ediv_add_emod (q.num * (1 <<< 64 : ℤ)) (q.den : ℤ)
    have h2 := Int.emod_nonneg (q.num * (1 <<< 64 : ℤ)) hden_pos.ne'
    linarith
  have hR : (((q.num * (1 <<< 64 : ℤ)) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤
      (q.num : ℝ) * ((2 : ℕ) ^ 64 : ℝ) := by
    have hshift : ((1 <<< 64 : ℤ) : ℝ) = ((2 : ℕ) ^ 64 : ℝ) := by norm_num
    have h1 : (((q.num * (1 <<< 64 : ℤ)) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) ≤
        (q.num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) := by exact_mod_cast hdiv_le
    rwa [hshift] at h1
  rw [Rat.cast_def, div_le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ)) (Nat.cast_pos.mpr q.pos)]
  convert hR using 2; norm_num

lemma le_ratCeil64 (q : ℚ) : (q : ℝ) ≤ (ratCeil64 q : ℝ) / (ln2Den : ℝ) := by
  unfold ratCeil64 ln2Den
  have hden_pos : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.pos
  have hceil : q.num * (1 <<< 64 : ℤ) ≤
      ((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ)) * (q.den : ℤ) := by
    have h1 := Int.mul_ediv_add_emod (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) (q.den : ℤ)
    have h2 := Int.emod_lt_of_pos (q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) hden_pos
    linarith
  have hR : (q.num : ℝ) * ((2 : ℕ) ^ 64 : ℝ) ≤
      (((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
    have hshift : ((1 <<< 64 : ℤ) : ℝ) = ((2 : ℕ) ^ 64 : ℝ) := by norm_num
    have h1 : (q.num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) ≤
        (((q.num * (1 <<< 64 : ℤ) + (q.den : ℤ) - 1) / (q.den : ℤ) : ℤ) : ℝ) * (q.den : ℝ) := by
      exact_mod_cast hceil
    rwa [hshift] at h1
  rw [Rat.cast_def, div_le_div_iff₀ (Nat.cast_pos.mpr q.pos) (by positivity : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ))]
  convert hR using 2; norm_num

/-- General certified `exp(q)` for any rational `q : ℚ` using pure-integer 64-bit range reduction
(no `Rat.floor`, no `ℚ` subtraction, fixed denominator `2^64`). -/
def expLoQ (q : ℚ) : Dyad :=
  let qLo := ratFloor64 q
  let k : ℤ := (qLo + ln2LoNum / 2) / ln2LoNum
  let rNum : ℤ := if 0 ≤ k then qLo - k * ln2HiNum else qLo - k * ln2LoNum
  if 2 * |rNum| ≤ (ln2Den : ℤ) then
    let d := expSmallLoInt rNum ln2Den
    ⟨d.m, d.e + k⟩
  else Dyad.zero

/-- Precondition check for `expHiQ q` (pure integer). -/
def expHiQOk (q : ℚ) : Bool :=
  let qHi := ratCeil64 q
  let k : ℤ := (qHi + ln2LoNum / 2) / ln2LoNum
  let rNum : ℤ := if 0 ≤ k then qHi - k * ln2LoNum else qHi - k * ln2HiNum
  decide (2 * |rNum| ≤ (ln2Den : ℤ))

def expHiQ (q : ℚ) : Dyad :=
  let qHi := ratCeil64 q
  let k : ℤ := (qHi + ln2LoNum / 2) / ln2LoNum
  let rNum : ℤ := if 0 ≤ k then qHi - k * ln2LoNum else qHi - k * ln2HiNum
  if 2 * |rNum| ≤ (ln2Den : ℤ) then
    let d := expSmallHiInt rNum ln2Den
    ⟨d.m, d.e + k⟩
  else Dyad.zero

lemma expLoQ_le (q : ℚ) : (expLoQ q).val ≤ Real.exp (q : ℝ) := by
  unfold expLoQ
  dsimp only
  set qLo : ℤ := ratFloor64 q
  set k : ℤ := (qLo + ln2LoNum / 2) / ln2LoNum
  set rNum : ℤ := if 0 ≤ k then qLo - k * ln2HiNum else qLo - k * ln2LoNum
  split_ifs with hr
  · have hden_pos : (0 : ℝ) < (ln2Den : ℝ) := by unfold ln2Den; positivity
    have hle_real : (rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2 ≤ (q : ℝ) := by
      have hqLo := ratFloor64_le q
      dsimp only [rNum]
      split_ifs with hk
      · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hln : Real.log 2 ≤ (ln2HiNum : ℝ) / (ln2Den : ℝ) := by
          simpa [ln2HiQ] using log2_le_ln2Hi
        push_cast; rw [sub_div, mul_div_assoc]
        nlinarith
      · push Not at hk
        have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
        have hln : (ln2LoNum : ℝ) / (ln2Den : ℝ) ≤ Real.log 2 := by
          simpa [ln2LoQ] using ln2Lo_le_log2
        push_cast; rw [sub_div, mul_div_assoc]
        nlinarith
    have hshift : (⟨(expSmallLoInt rNum ln2Den).m, (expSmallLoInt rNum ln2Den).e + k⟩ : Dyad).val =
        (expSmallLoInt rNum ln2Den).val * (2 : ℝ) ^ k := by
      unfold Dyad.val
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hshift]
    have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2k]
    calc
      (expSmallLoInt rNum ln2Den).val * Real.exp ((k : ℝ) * Real.log 2)
          ≤ Real.exp ((rNum : ℝ) / (ln2Den : ℝ)) * Real.exp ((k : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_right (expSmallLoInt_le (by decide : 0 < ln2Den) hr) (Real.exp_pos _).le
      _ = Real.exp ((rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (q : ℝ) := Real.exp_le_exp.mpr hle_real
  · simp [Dyad.val_zero, (Real.exp_pos _).le]

lemma expHiQ_sound {q : ℚ} (h : expHiQOk q = true) :
    Real.exp (q : ℝ) ≤ (expHiQ q).val := by
  unfold expHiQOk at h
  simp only [decide_eq_true_eq] at h
  unfold expHiQ
  dsimp only
  set qHi : ℤ := ratCeil64 q
  set k : ℤ := (qHi + ln2LoNum / 2) / ln2LoNum
  set rNum : ℤ := if 0 ≤ k then qHi - k * ln2LoNum else qHi - k * ln2HiNum
  simp only [h, ↓reduceIte]
  have hge_real : (q : ℝ) ≤ (rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2 := by
    have hqHi := le_ratCeil64 q
    dsimp only [rNum]
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hln : (ln2LoNum : ℝ) / (ln2Den : ℝ) ≤ Real.log 2 := by
        simpa [ln2LoQ] using ln2Lo_le_log2
      push_cast; rw [sub_div, mul_div_assoc]
      nlinarith
    · push Not at hk
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
      have hln : Real.log 2 ≤ (ln2HiNum : ℝ) / (ln2Den : ℝ) := by
        simpa [ln2HiQ] using log2_le_ln2Hi
      push_cast; rw [sub_div, mul_div_assoc]
      nlinarith
  have hshift : (⟨(expSmallHiInt rNum ln2Den).m, (expSmallHiInt rNum ln2Den).e + k⟩ : Dyad).val =
      (expSmallHiInt rNum ln2Den).val * (2 : ℝ) ^ k := by
    unfold Dyad.val
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [hshift]
  have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2k]
  calc
    Real.exp (q : ℝ) ≤ Real.exp ((rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hge_real
    _ = Real.exp ((rNum : ℝ) / (ln2Den : ℝ)) * Real.exp ((k : ℝ) * Real.log 2) := Real.exp_add _ _
    _ ≤ (expSmallHiInt rNum ln2Den).val * Real.exp ((k : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right (le_expSmallHiInt (by decide : 0 < ln2Den) h) (Real.exp_pos _).le

/-- Pure-integer 64-bit floor and ceiling of `(num / den) * 2^64` (zero `ℚ` construction / `Nat.gcd`). -/
def fracFloor64 (num : ℤ) (den : ℕ) : ℤ :=
  (num * (1 <<< 64 : ℤ)) / (den : ℤ)

def fracCeil64 (num : ℤ) (den : ℕ) : ℤ :=
  (num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) / (den : ℤ)

lemma fracFloor64_le (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (fracFloor64 num den : ℝ) / (ln2Den : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  unfold fracFloor64 ln2Den
  have hden_pos : (0 : ℤ) < (den : ℤ) := Nat.cast_pos.mpr hden
  have hdiv_le : ((num * (1 <<< 64 : ℤ)) / (den : ℤ)) * (den : ℤ) ≤ num * (1 <<< 64 : ℤ) := by
    have h1 := Int.mul_ediv_add_emod (num * (1 <<< 64 : ℤ)) (den : ℤ)
    have h2 := Int.emod_nonneg (num * (1 <<< 64 : ℤ)) hden_pos.ne'
    linarith
  have hR : (((num * (1 <<< 64 : ℤ)) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) ≤
      (num : ℝ) * ((2 : ℕ) ^ 64 : ℝ) := by
    have hshift : ((1 <<< 64 : ℤ) : ℝ) = ((2 : ℕ) ^ 64 : ℝ) := by norm_num
    have h1 : (((num * (1 <<< 64 : ℤ)) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) ≤
        (num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) := by exact_mod_cast hdiv_le
    rwa [hshift] at h1
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ)) (Nat.cast_pos.mpr hden)]
  convert hR using 2; norm_num

lemma le_fracCeil64 (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (fracCeil64 num den : ℝ) / (ln2Den : ℝ) := by
  unfold fracCeil64 ln2Den
  have hden_pos : (0 : ℤ) < (den : ℤ) := Nat.cast_pos.mpr hden
  have hceil : num * (1 <<< 64 : ℤ) ≤
      ((num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) / (den : ℤ)) * (den : ℤ) := by
    have h1 := Int.mul_ediv_add_emod (num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) (den : ℤ)
    have h2 := Int.emod_lt_of_pos (num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) hden_pos
    linarith
  have hR : (num : ℝ) * ((2 : ℕ) ^ 64 : ℝ) ≤
      (((num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) := by
    have hshift : ((1 <<< 64 : ℤ) : ℝ) = ((2 : ℕ) ^ 64 : ℝ) := by norm_num
    have h1 : (num : ℝ) * ((1 <<< 64 : ℤ) : ℝ) ≤
        (((num * (1 <<< 64 : ℤ) + (den : ℤ) - 1) / (den : ℤ) : ℤ) : ℝ) * (den : ℝ) := by
      exact_mod_cast hceil
    rwa [hshift] at h1
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden) (by positivity : (0 : ℝ) < ((2 ^ 64 : ℕ) : ℝ))]
  convert hR using 2; norm_num

/-- Pure-integer certified lower bound on `exp(num / den)` (zero `ℚ` construction / `Nat.gcd`). -/
def expLoFrac (num : ℤ) (den : ℕ) : Dyad :=
  let qLo := fracFloor64 num den
  let k : ℤ := (qLo + ln2LoNum / 2) / ln2LoNum
  let rNum : ℤ := if 0 ≤ k then qLo - k * ln2HiNum else qLo - k * ln2LoNum
  if 2 * |rNum| ≤ (ln2Den : ℤ) then
    let d := expSmallLoInt rNum ln2Den
    ⟨d.m, d.e + k⟩
  else Dyad.zero

/-- Pure-integer certified upper bound on `exp(num / den)` (checks range once, zero `ℚ` overhead). -/
def expHiFracOpt (num : ℤ) (den : ℕ) : Option Dyad :=
  let qHi := fracCeil64 num den
  let k : ℤ := (qHi + ln2LoNum / 2) / ln2LoNum
  let rNum : ℤ := if 0 ≤ k then qHi - k * ln2LoNum else qHi - k * ln2HiNum
  if 2 * |rNum| ≤ (ln2Den : ℤ) then
    let d := expSmallHiInt rNum ln2Den
    some ⟨d.m, d.e + k⟩
  else none

lemma expLoFrac_le {num : ℤ} {den : ℕ} (hden : 0 < den) :
    (expLoFrac num den).val ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold expLoFrac
  dsimp only
  set qLo : ℤ := fracFloor64 num den
  set k : ℤ := (qLo + ln2LoNum / 2) / ln2LoNum
  set rNum : ℤ := if 0 ≤ k then qLo - k * ln2HiNum else qLo - k * ln2LoNum
  split_ifs with hr
  · have hden_pos : (0 : ℝ) < (ln2Den : ℝ) := by unfold ln2Den; positivity
    have hle_real : (rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2 ≤ (num : ℝ) / (den : ℝ) := by
      have hqLo := fracFloor64_le num hden
      dsimp only [rNum]
      split_ifs with hk
      · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hln : Real.log 2 ≤ (ln2HiNum : ℝ) / (ln2Den : ℝ) := by
          simpa [ln2HiQ] using log2_le_ln2Hi
        push_cast; rw [sub_div, mul_div_assoc]; nlinarith
      · push Not at hk
        have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
        have hln : (ln2LoNum : ℝ) / (ln2Den : ℝ) ≤ Real.log 2 := by
          simpa [ln2LoQ] using ln2Lo_le_log2
        push_cast; rw [sub_div, mul_div_assoc]; nlinarith
    have hshift : (⟨(expSmallLoInt rNum ln2Den).m, (expSmallLoInt rNum ln2Den).e + k⟩ : Dyad).val =
        (expSmallLoInt rNum ln2Den).val * (2 : ℝ) ^ k := by
      unfold Dyad.val; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    rw [hshift]
    have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2k]
    calc
      (expSmallLoInt rNum ln2Den).val * Real.exp ((k : ℝ) * Real.log 2)
          ≤ Real.exp ((rNum : ℝ) / (ln2Den : ℝ)) * Real.exp ((k : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_right (expSmallLoInt_le (by decide : 0 < ln2Den) hr) (Real.exp_pos _).le
      _ = Real.exp ((rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((num : ℝ) / (den : ℝ)) := Real.exp_le_exp.mpr hle_real
  · simp [Dyad.val_zero, (Real.exp_pos _).le]

lemma expHiFracOpt_sound {num : ℤ} {den : ℕ} {d : Dyad} (hden : 0 < den)
    (h : expHiFracOpt num den = some d) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ d.val := by
  unfold expHiFracOpt at h
  dsimp only at h
  set qHi : ℤ := fracCeil64 num den
  set k : ℤ := (qHi + ln2LoNum / 2) / ln2LoNum
  set rNum : ℤ := if 0 ≤ k then qHi - k * ln2LoNum else qHi - k * ln2HiNum
  split_ifs at h with hr
  simp only [Option.some.injEq] at h
  subst h
  have hge_real : (num : ℝ) / (den : ℝ) ≤ (rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2 := by
    have hqHi := le_fracCeil64 num hden
    dsimp only [rNum]
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hln : (ln2LoNum : ℝ) / (ln2Den : ℝ) ≤ Real.log 2 := by
        simpa [ln2LoQ] using ln2Lo_le_log2
      push_cast; rw [sub_div, mul_div_assoc]; nlinarith
    · push Not at hk
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
      have hln : Real.log 2 ≤ (ln2HiNum : ℝ) / (ln2Den : ℝ) := by
        simpa [ln2HiQ] using log2_le_ln2Hi
      push_cast; rw [sub_div, mul_div_assoc]; nlinarith
  have hshift : (⟨(expSmallHiInt rNum ln2Den).m, (expSmallHiInt rNum ln2Den).e + k⟩ : Dyad).val =
      (expSmallHiInt rNum ln2Den).val * (2 : ℝ) ^ k := by
    unfold Dyad.val; rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [hshift]
  have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2k]
  calc
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ Real.exp ((rNum : ℝ) / (ln2Den : ℝ) + (k : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr hge_real
    _ = Real.exp ((rNum : ℝ) / (ln2Den : ℝ)) * Real.exp ((k : ℝ) * Real.log 2) := Real.exp_add _ _
    _ ≤ (expSmallHiInt rNum ln2Den).val * Real.exp ((k : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right (le_expSmallHiInt (by decide : 0 < ln2Den) hr) (Real.exp_pos _).le

/-! ### Alternating Taylor bounds for `cos` on `[0, ∞)` -/

/-- Alternating Taylor partial sums for `cos x` (`m` terms: degrees `0, 2, ..., 2(m-1)`). -/
def cosTaylorQ (x : ℚ) (m : ℕ) : ℚ :=
  sumUp (fun j => (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ)) m

lemma cosTaylorQ_eq (x : ℚ) (m : ℕ) :
    cosTaylorQ x m = ∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * x ^ (2 * j) / (Nat.factorial (2 * j) : ℚ) :=
  sumUp_eq _ m

/-- Alternating Taylor inequality for `cos` and `sin` for all `x ≥ 0`:
for every `k : ℕ`:
- `cos x ≤ cosTaylor (2k + 1) x`
- `sin x ≤ sinTaylor (2k + 1) x`
- `cosTaylor (2k + 2) x ≤ cos x`
- `sinTaylor (2k + 2) x ≤ sin x`. -/
lemma cos_sin_alternating_taylor :
    ∀ k : ℕ, ∀ t ≥ (0 : ℝ),
      Real.cos t ≤ (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * t ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) ∧
      Real.sin t ≤ (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) ∧
      (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * t ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)) ≤ Real.cos t ∧
      (∑ j ∈ Finset.range (2 * k + 2), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)) ≤ Real.sin t := by
  have hmono_zero : ∀ (f f' : ℝ → ℝ), f 0 = 0 →
      (∀ t, HasDerivAt f (f' t) t) → (∀ t ≥ 0, 0 ≤ f' t) → ∀ t ≥ 0, 0 ≤ f t := by
    intro f f' hf0 hd hf' t ht
    have hmono : MonotoneOn f (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(hd u).deriv]; exact hf' u hu.1.le)
    have h0 := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    linarith
  let C : ℕ → ℝ → ℝ := fun m u =>
    ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * u ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)
  let S : ℕ → ℝ → ℝ := fun m u =>
    ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)
  have hC0 : ∀ m, C (m + 1) 0 = 1 := fun m => by
    dsimp only [C]; rw [Finset.sum_range_succ']
    have h0 : ∀ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * (0 : ℝ) ^ (2 * (j + 1)) / (Nat.factorial (2 * (j + 1)) : ℝ) = 0 := by
      intro j _; rw [zero_pow (by omega)]; simp
    rw [Finset.sum_eq_zero h0]; simp
  have hS0 : ∀ m, S m 0 = 0 := fun m => by
    dsimp only [S]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zero_pow (by omega)]; simp
  have hC_deriv : ∀ m t, HasDerivAt (C (m + 1)) (-S m t) t := by
    intro m t
    have hrest : HasDerivAt
        (fun u => ∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1) * u ^ (2 * (j + 1)) / (Nat.factorial (2 * (j + 1)) : ℝ))
        (∑ j ∈ Finset.range m, -((-1 : ℝ) ^ j * t ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ))) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp := ((hasDerivAt_pow (2 * (j + 1)) t).const_mul ((-1 : ℝ) ^ (j + 1))).div_const (Nat.factorial (2 * (j + 1)) : ℝ)
      convert hp using 1
      have hfac : (Nat.factorial (2 * (j + 1)) : ℝ) = (2 * (j + 1) : ℕ) * (Nat.factorial (2 * j + 1) : ℝ) := by
        have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul]
      have hpow_sub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hfac, hpow_sub, pow_succ]
      have hne : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]; ring
    have hsum := hrest.add (hasDerivAt_const t (1 : ℝ))
    convert hsum using 1
    · funext u; dsimp only [C]; rw [Finset.sum_range_succ']; simp
    · dsimp only [S]; rw [Finset.sum_neg_distrib, add_zero]
  have hS_deriv : ∀ m t, HasDerivAt (S m) (C m t) t := by
    intro m t
    dsimp only [S, C]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp := ((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const (Nat.factorial (2 * j + 1) : ℝ)
    convert hp using 1
    have hfac : (Nat.factorial (2 * j + 1) : ℝ) = (2 * j + 1 : ℕ) * (Nat.factorial (2 * j) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, Nat.add_sub_cancel]
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  -- Four step transitions
  have step_CS : ∀ m, (∀ t ≥ 0, Real.cos t ≤ C m t) → ∀ t ≥ 0, Real.sin t ≤ S m t := fun m h t ht => by
    have := hmono_zero (fun u => S m u - Real.sin u) (fun u => C m u - Real.cos u)
      (by simp [hS0]) (fun u => (hS_deriv m u).sub (Real.hasDerivAt_sin u))
      (fun u hu => sub_nonneg.mpr (h u hu)) t ht
    linarith
  have step_SC : ∀ m, (∀ t ≥ 0, Real.sin t ≤ S m t) → ∀ t ≥ 0, C (m + 1) t ≤ Real.cos t := fun m h t ht => by
    have := hmono_zero (fun u => Real.cos u - C (m + 1) u) (fun u => S m u - Real.sin u)
      (by simp [hC0]) (fun u => by
        have h1 := (Real.hasDerivAt_cos u).sub (hC_deriv m u)
        convert h1 using 1; ring)
      (fun u hu => sub_nonneg.mpr (h u hu)) t ht
    linarith
  have step_CS' : ∀ m, (∀ t ≥ 0, C m t ≤ Real.cos t) → ∀ t ≥ 0, S m t ≤ Real.sin t := fun m h t ht => by
    have := hmono_zero (fun u => Real.sin u - S m u) (fun u => Real.cos u - C m u)
      (by simp [hS0]) (fun u => (Real.hasDerivAt_sin u).sub (hS_deriv m u))
      (fun u hu => sub_nonneg.mpr (h u hu)) t ht
    linarith
  have step_SC' : ∀ m, (∀ t ≥ 0, S m t ≤ Real.sin t) → ∀ t ≥ 0, Real.cos t ≤ C (m + 1) t := fun m h t ht => by
    have := hmono_zero (fun u => C (m + 1) u - Real.cos u) (fun u => Real.sin u - S m u)
      (by simp [hC0]) (fun u => by
        have h1 := (hC_deriv m u).sub (Real.hasDerivAt_cos u)
        convert h1 using 1; ring)
      (fun u hu => sub_nonneg.mpr (h u hu)) t ht
    linarith
  intro k
  induction k with
  | zero =>
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C 1 t := fun t _ => by simp [C, Real.cos_le_one]
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S 1 t := step_CS 1 h1
    have h3 : ∀ t ≥ 0, C 2 t ≤ Real.cos t := step_SC 1 h2
    have h4 : ∀ t ≥ 0, S 2 t ≤ Real.sin t := step_CS' 2 h3
    exact fun t ht => ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩
  | succ k ih =>
    have h1 : ∀ t ≥ 0, Real.cos t ≤ C (2 * k + 3) t := step_SC' (2 * k + 2) (fun t ht => (ih t ht).2.2.2)
    have h2 : ∀ t ≥ 0, Real.sin t ≤ S (2 * k + 3) t := step_CS (2 * k + 3) h1
    have h3 : ∀ t ≥ 0, C (2 * k + 4) t ≤ Real.cos t := step_SC (2 * k + 3) h2
    have h4 : ∀ t ≥ 0, S (2 * k + 4) t ≤ Real.sin t := step_CS' (2 * k + 4) h3
    exact fun t ht => ⟨h1 t ht, h2 t ht, h3 t ht, h4 t ht⟩

/-- Certified rational lower/upper bounds on `cos x` for `x ≥ 0` using `10` alternating terms
(degree 18–20, error `< 10^{-14}` on `[0, π/2]`). -/
def cosTaylorLoQ (x : ℚ) : ℚ := cosTaylorQ x 10
def cosTaylorHiQ (x : ℚ) : ℚ := cosTaylorQ x 9

lemma cosTaylorLoQ_le {x : ℚ} (hx : 0 ≤ x) : (cosTaylorLoQ x : ℝ) ≤ Real.cos (x : ℝ) := by
  have h := (cos_sin_alternating_taylor 4 (x : ℝ) (by exact_mod_cast hx)).2.2.1
  unfold cosTaylorLoQ
  rw [cosTaylorQ_eq]
  push_cast
  exact h

lemma le_cosTaylorHiQ {x : ℚ} (hx : 0 ≤ x) : Real.cos (x : ℝ) ≤ (cosTaylorHiQ x : ℝ) := by
  have h := (cos_sin_alternating_taylor 4 (x : ℝ) (by exact_mod_cast hx)).1
  unfold cosTaylorHiQ
  rw [cosTaylorQ_eq]
  push_cast
  exact h

/-- Pure-integer cosine Taylor numerator over common denominator `cosTaylorDen m den`
(eliminates `ℚ` GCD overhead in `decide +kernel`). -/
def cosTaylorNum (m : ℕ) (num : ℤ) (den : ℕ) : ℤ :=
  let maxF := Nat.factorial (2 * (m - 1))
  sumUp (fun j =>
    let sgn : ℤ := if j % 2 == 0 then 1 else -1
    sgn * num ^ (2 * j) * (den : ℤ) ^ (2 * (m - 1 - j)) * ((maxF / Nat.factorial (2 * j) : ℕ) : ℤ)) m

def cosTaylorDen (m : ℕ) (den : ℕ) : ℕ :=
  Nat.factorial (2 * (m - 1)) * den ^ (2 * (m - 1))

lemma cosTaylorNum_div_den {m : ℕ} (hm : 1 ≤ m) (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (cosTaylorNum m num den : ℝ) / (cosTaylorDen m den : ℝ) =
      (cosTaylorQ ((num : ℚ) / (den : ℚ)) m : ℝ) := by
  unfold cosTaylorNum cosTaylorDen cosTaylorQ
  rw [sumUp_eq, sumUp_eq, Int.cast_sum, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hj_le : 2 * j ≤ 2 * (m - 1) := by omega
  have hdvd : Nat.factorial (2 * j) ∣ Nat.factorial (2 * (m - 1)) := Nat.factorial_dvd_factorial hj_le
  have hfac_eq : ((Nat.factorial (2 * (m - 1)) / Nat.factorial (2 * j) : ℕ) : ℝ) * (Nat.factorial (2 * j) : ℝ) =
      (Nat.factorial (2 * (m - 1)) : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hden_pow : (den : ℝ) ^ (2 * j) * (den : ℝ) ^ (2 * (m - 1 - j)) = (den : ℝ) ^ (2 * (m - 1)) := by
    rw [← pow_add]; congr 1; omega
  have hsgn : (if (j % 2 == 0) = true then (1 : ℝ) else -1) = (-1 : ℝ) ^ j := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [show (k + k) % 2 = 0 by omega, show (-1 : ℝ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]
    · simp [show (2 * k + 1) % 2 = 1 by omega, show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hfacJ : (0 : ℝ) < (Nat.factorial (2 * j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfacM : (0 : ℝ) < (Nat.factorial (2 * (m - 1)) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv_nat : ((((Nat.factorial (2 * (m - 1)) : ℤ) / (Nat.factorial (2 * j) : ℤ) : ℤ) : ℝ)) =
      ((Nat.factorial (2 * (m - 1)) / Nat.factorial (2 * j) : ℕ) : ℝ) := by
    rw [← Int.natCast_ediv, Int.cast_natCast]
  push_cast
  rw [hsgn, hdiv_nat, div_pow, ← mul_div_assoc, div_div, div_eq_div_iff (by positivity) (by positivity)]
  calc (-1 : ℝ) ^ j * (num : ℝ) ^ (2 * j) * (den : ℝ) ^ (2 * (m - 1 - j)) *
        ((Nat.factorial (2 * (m - 1)) / Nat.factorial (2 * j) : ℕ) : ℝ) *
        ((den : ℝ) ^ (2 * j) * (Nat.factorial (2 * j) : ℝ))
      = (-1 : ℝ) ^ j * (num : ℝ) ^ (2 * j) * ((den : ℝ) ^ (2 * j) * (den : ℝ) ^ (2 * (m - 1 - j))) *
        (((Nat.factorial (2 * (m - 1)) / Nat.factorial (2 * j) : ℕ) : ℝ) * (Nat.factorial (2 * j) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ j * (num : ℝ) ^ (2 * j) * ((Nat.factorial (2 * (m - 1)) : ℝ) * (den : ℝ) ^ (2 * (m - 1))) := by
        rw [hden_pow, hfac_eq]; ring

lemma cosTaylorLoInt_le {num : ℤ} {den : ℕ} (hnum : 0 ≤ num) (hden : 0 < den) :
    (cosTaylorNum 10 num den : ℝ) / (cosTaylorDen 10 den : ℝ) ≤ Real.cos ((num : ℝ) / (den : ℝ)) := by
  rw [cosTaylorNum_div_den (by decide : 1 ≤ 10) num hden]
  have hq : 0 ≤ (num : ℚ) / (den : ℚ) := div_nonneg (by exact_mod_cast hnum) (Nat.cast_nonneg _)
  simpa [cosTaylorLoQ] using cosTaylorLoQ_le hq

lemma le_cosTaylorHiInt {num : ℤ} {den : ℕ} (hnum : 0 ≤ num) (hden : 0 < den) :
    Real.cos ((num : ℝ) / (den : ℝ)) ≤ (cosTaylorNum 9 num den : ℝ) / (cosTaylorDen 9 den : ℝ) := by
  rw [cosTaylorNum_div_den (by decide : 1 ≤ 9) num hden]
  have hq : 0 ≤ (num : ℚ) / (den : ℚ) := div_nonneg (by exact_mod_cast hnum) (Nat.cast_nonneg _)
  simpa [cosTaylorHiQ] using le_cosTaylorHiQ hq

/-- Pure-`ℕ` Horner cosine Taylor lower bound (`m = 10`, degree 18):
returns `(pos, neg, den)` with `((pos : ℝ) - (neg : ℝ)) / (den : ℝ) ≤ cos(p / q)`.
Uses only GMP-accelerated `Nat` ops in the Lean 4 kernel (~800× faster than `ℤ`). -/
def cosTaylorLoNat (p q : ℕ) : ℕ × ℕ × ℕ :=
  let x2 := p * p; let x4 := x2 * x2
  let d2 := q * q; let d4 := d2 * d2
  let dp1 := d4
  let dp2 := dp1 * d4
  let dp3 := dp2 * d4
  let dp4 := dp3 * d4
  let pe := 6402373705728000 * dp4 + x4 * (266765571072000 * dp3 + x4 * (158789030400 * dp2 + x4 * (13366080 * dp1 + x4 * 306)))
  let po := 3201186852864000 * dp4 + x4 * (8892185702400 * dp3 + x4 * (1764322560 * dp2 + x4 * (73440 * dp1 + x4)))
  (pe * d2, po * x2, 6402373705728000 * (dp4 * d2))

/-- Pure-`ℕ` Horner cosine Taylor upper bound (`m = 9`, degree 16):
returns `(pos, neg, den)` with `cos(p / q) ≤ ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)`. -/
def cosTaylorHiNat (p q : ℕ) : ℕ × ℕ × ℕ :=
  let x2 := p * p; let x4 := x2 * x2
  let d2 := q * q; let d4 := d2 * d2
  let dp1 := d4
  let dp2 := dp1 * d4
  let dp3 := dp2 * d4
  let dp4 := dp3 * d4
  let pe := 20922789888000 * dp4 + x4 * (871782912000 * dp3 + x4 * (518918400 * dp2 + x4 * (43680 * dp1 + x4)))
  let po := 10461394944000 * dp3 + x4 * (29059430400 * dp2 + x4 * (5765760 * dp1 + x4 * 240))
  (pe, po * x2 * d2, 20922789888000 * dp4)

lemma cosTaylorLoNat_le {p q : ℕ} (hq : 0 < q) :
    (((cosTaylorLoNat p q).1 : ℝ) - ((cosTaylorLoNat p q).2.1 : ℝ)) / ((cosTaylorLoNat p q).2.2 : ℝ) ≤
      Real.cos ((p : ℝ) / (q : ℝ)) := by
  have hle := cosTaylorLoQ_le (x := (p : ℚ) / (q : ℚ)) (by positivity)
  have hcast : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by push_cast; rfl
  rw [hcast] at hle
  refine le_trans (le_of_eq ?_) hle
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [cosTaylorLoNat, cosTaylorLoQ, cosTaylorQ, sumUp, Nat.factorial]
  push_cast
  field_simp [hqR]; ring

lemma le_cosTaylorHiNat {p q : ℕ} (hq : 0 < q) :
    Real.cos ((p : ℝ) / (q : ℝ)) ≤
      (((cosTaylorHiNat p q).1 : ℝ) - ((cosTaylorHiNat p q).2.1 : ℝ)) / ((cosTaylorHiNat p q).2.2 : ℝ) := by
  have hle := le_cosTaylorHiQ (x := (p : ℚ) / (q : ℚ)) (by positivity)
  have hcast : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by push_cast; rfl
  rw [hcast] at hle
  refine le_trans hle (le_of_eq ?_)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [cosTaylorHiNat, cosTaylorHiQ, cosTaylorQ, sumUp, Nat.factorial]
  push_cast
  field_simp [hqR]; ring

/-! ### Witness-based verifiers for `sqrt`, `arccos`, `arcsin`, `log` -/

lemma sqrt_ge_of_sq_le {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

lemma sqrt_le_of_le_sq {b x : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) : Real.sqrt x ≤ b := by
  rw [← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt h

lemma arccos_ge_of_cos_ge {y x : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ Real.pi)
    (h : x ≤ Real.cos y) : y ≤ Real.arccos x := by
  have := Real.arccos_le_arccos h
  rwa [Real.arccos_cos hy0 hypi] at this

lemma arccos_le_of_cos_le {y x : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ Real.pi)
    (h : Real.cos y ≤ x) : Real.arccos x ≤ y := by
  have := Real.arccos_le_arccos h
  rwa [Real.arccos_cos hy0 hypi] at this

lemma log_ge_of_exp_le {y x : ℝ} (hx : 0 < x) (h : Real.exp y ≤ x) : y ≤ Real.log x :=
  (Real.le_log_iff_exp_le hx).mpr h

lemma log_le_of_le_exp {y x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp y) : Real.log x ≤ y :=
  (Real.log_le_iff_le_exp hx).mpr h

/-! ### Certified lower Riemann sum for `gaussTailPG η` -/

/-- The integrand `u * exp(-u - 2η/u)` is integrable on `(0, ∞)` for `η ≥ 0`. -/
lemma integrableOn_gaussTailPG {η : ℝ} (hη : 0 ≤ η) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-u - 2 * η / u)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => u * Real.exp (-u - 2 * η / u))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun u : ℝ => u * Real.exp (-u - 2 * η / u)) (Set.Ioi 0) :=
      continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id fun u hu => (Set.mem_Ioi.mp hu).ne')))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  -- Dominated by `2 * exp(-u / 2)` on `(0, ∞)` since `u * exp(-u/2) ≤ 2` (`e^{u/2} ≥ u/2`)
  have hdom : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu_pos.le (Real.exp_pos _).le)]
  have h1 : Real.exp (-u - 2 * η / u) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (sub_le_self (-u) (by positivity))
  have h2 : u ≤ 2 * Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  calc
    u * Real.exp (-u - 2 * η / u) ≤ u * Real.exp (-u) := mul_le_mul_of_nonneg_left h1 hu_pos.le
    _ ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Certified lower Riemann sum for `gaussTailPG η = ∫_0^∞ u exp(-u - 2η/u) du`:
for any strictly increasing positive list `u₀ < u₁ < ... < u_K` of rationals,
`∑_{i < K} (u_{i+1} - u_i) * u_i * expLoQ(-u_{i+1} - 2η/u_i) ≤ gaussTailPG η`. -/
theorem gaussTailPG_lower_riemann {η : ℚ} (hη : 0 ≤ η) {K : ℕ} (u : Fin (K + 1) → ℚ)
    (hu0 : 0 < u 0) (hu_mono : StrictMono u) :
    (∑ i : Fin K,
      ((u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩ : ℚ) : ℝ) *
      (u ⟨i.val, by omega⟩ : ℝ) *
      (expLoQ (-u ⟨i.val + 1, by omega⟩ - 2 * η / u ⟨i.val, by omega⟩)).val) ≤
      gaussTailPG (η : ℝ) := by
  let h : ℝ → ℝ := fun t => t * Real.exp (-t - 2 * (η : ℝ) / t)
  have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hint : IntegrableOn h (Set.Ioi 0) volume := integrableOn_gaussTailPG hηR
  have hu_pos : ∀ j : Fin (K + 1), (0 : ℝ) < (u j : ℝ) := fun j => by
    have hle : u 0 ≤ u j := hu_mono.monotone (Fin.zero_le j)
    have : 0 < u j := lt_of_lt_of_le hu0 hle
    exact_mod_cast this
  -- First bound `∑_{i < K} ∫_{u_i}^{u_{i+1}} h ≤ gaussTailPG η`
  have hsub_le : (∑ i : Fin K, ∫ t in (u ⟨i.val, by omega⟩ : ℝ)..(u ⟨i.val + 1, by omega⟩ : ℝ), h t) ≤
      gaussTailPG (η : ℝ) := by
    have hcont : ContinuousOn h (Icc (u 0 : ℝ) (u ⟨K, Nat.lt_succ_self K⟩ : ℝ)) := by
      refine continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id fun t ht => ?_)))
      linarith [hu_pos 0, ht.1]
    have htele : ∀ m (hm : m ≤ K),
        (∑ i ∈ Finset.range m,
          if hi : i < K then ∫ t in (u ⟨i, by omega⟩ : ℝ)..(u ⟨i + 1, by omega⟩ : ℝ), h t else 0) =
        ∫ t in (u 0 : ℝ)..(u ⟨m, by omega⟩ : ℝ), h t := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [show m < K by omega, ↓reduceDIte]
        have h0m : (u 0 : ℝ) ≤ (u ⟨m, by omega⟩ : ℝ) := by
          exact_mod_cast hu_mono.monotone (Fin.zero_le (⟨m, by omega⟩ : Fin (K + 1)))
        have hmK : (u ⟨m, by omega⟩ : ℝ) ≤ (u ⟨K, Nat.lt_succ_self K⟩ : ℝ) := by
          have hfin : (⟨m, by omega⟩ : Fin (K + 1)) ≤ ⟨K, Nat.lt_succ_self K⟩ := Nat.le_of_lt hm
          exact_mod_cast hu_mono.monotone hfin
        have hmm1 : (u ⟨m, by omega⟩ : ℝ) ≤ (u ⟨m + 1, by omega⟩ : ℝ) := by
          have hfin : (⟨m, by omega⟩ : Fin (K + 1)) ≤ ⟨m + 1, by omega⟩ := Nat.le_succ m
          exact_mod_cast hu_mono.monotone hfin
        have hm1K : (u ⟨m + 1, by omega⟩ : ℝ) ≤ (u ⟨K, Nat.lt_succ_self K⟩ : ℝ) := by
          have hfin : (⟨m + 1, by omega⟩ : Fin (K + 1)) ≤ ⟨K, Nat.lt_succ_self K⟩ := hm
          exact_mod_cast hu_mono.monotone hfin
        have hi1 : IntervalIntegrable h volume (u 0 : ℝ) (u ⟨m, by omega⟩ : ℝ) :=
          (hcont.mono (by rw [Set.uIcc_of_le h0m]; exact Icc_subset_Icc_right hmK)).intervalIntegrable
        have hi2 : IntervalIntegrable h volume (u ⟨m, by omega⟩ : ℝ) (u ⟨m + 1, by omega⟩ : ℝ) :=
          (hcont.mono (by rw [Set.uIcc_of_le hmm1]; exact Icc_subset_Icc h0m hm1K)).intervalIntegrable
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsum_eq : (∑ i : Fin K, ∫ t in (u ⟨i.val, by omega⟩ : ℝ)..(u ⟨i.val + 1, by omega⟩ : ℝ), h t) =
        ∫ t in (u 0 : ℝ)..(u ⟨K, Nat.lt_succ_self K⟩ : ℝ), h t := by
      rw [← htele K le_rfl]
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if hi : i < K then ∫ t in (u ⟨i, by omega⟩ : ℝ)..(u ⟨i + 1, by omega⟩ : ℝ), h t else 0) K]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsum_eq, intervalIntegral.integral_of_le (by exact_mod_cast hu_mono.monotone (Fin.zero_le _))]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun t ht => Set.mem_Ioi.mpr (lt_trans (hu_pos 0) ht.1))
  refine le_trans ?_ hsub_le
  refine Finset.sum_le_sum fun i _ => ?_
  set a : ℚ := u ⟨i.val, by omega⟩
  set b : ℚ := u ⟨i.val + 1, by omega⟩
  have hab : a ≤ b := hu_mono.monotone (show (⟨i.val, by omega⟩ : Fin (K + 1)) ≤ ⟨i.val + 1, by omega⟩ from Nat.le_succ i.val)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := hu_pos ⟨i.val, by omega⟩
  have hcont_i : ContinuousOn h (uIcc (a : ℝ) (b : ℝ)) := by
    rw [Set.uIcc_of_le habR]
    refine continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1])))
  have hpt : ∀ t ∈ Icc (a : ℝ) (b : ℝ),
      (a : ℝ) * (expLoQ (-b - 2 * η / a)).val ≤ h t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hexp1 : (expLoQ (-b - 2 * η / a)).val ≤ Real.exp (-(b : ℝ) - 2 * (η : ℝ) / (a : ℝ)) := by
      have h1 := expLoQ_le (-b - 2 * η / a)
      simpa using h1
    have hexp2 : Real.exp (-(b : ℝ) - 2 * (η : ℝ) / (a : ℝ)) ≤ Real.exp (-t - 2 * (η : ℝ) / t) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 2 * (η : ℝ) / t ≤ 2 * (η : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) ha_pos ht.1
      linarith [ht.2]
    exact mul_le_mul ht.1 (hexp1.trans hexp2) (Dyad.val_nonneg _) ht_pos.le
  have hint_le := intervalIntegral.integral_mono_on habR (intervalIntegrable_const (μ := volume)) hcont_i.intervalIntegrable hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hsub_cast : ((b - a : ℚ) : ℝ) = (b : ℝ) - (a : ℝ) := by push_cast; rfl
  rw [hsub_cast, mul_assoc]
  exact hint_le

end FourierBounds.Cert

