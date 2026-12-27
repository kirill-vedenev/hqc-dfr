module

public import FourierBounds.Cert.ElemBounds
public import FourierBounds.QuantizedTilt

/-!
# Exact 1D and 2D Kronecker-Packed Arithmetic for Certified DP

Implements:
1. Base-`B` digit extraction, exact Cauchy convolution (`conv_digit`), and casting-out-nines
   (`sum_digits_eq_mod`).
2. 1D packed lower-bound engine (`unit64 = 2^64, base129 = 2^129`, `Win1D`, `Plan1D`)
   for certifying `PW n w wr` in Model 2.
3. 2D packed lower- and upper-bound engine (`unit40 = 2^40, base86 = 2^86`, `Win2D`, `Win2DU`)
   with `O(1)` `boxMask86`, `ceilBias86`, `repack2D`, exact `mod (base86 - 1)` dropped mass,
   and `sliceSum86` for the cyclic tilted DP.
-/

@[expose] public section

namespace FourierBounds.Cert

open Finset

/-! ### Base-`B` polynomials, digits, Cauchy convolution, and casting out nines -/

/-- Packed base-`B` polynomial `∑_{i < n} f i * B^i`. -/
def poly (B n : ℕ) (f : ℕ → ℕ) : ℕ :=
  sumUp (fun i => f i * B ^ i) n

lemma poly_zero (B : ℕ) (f : ℕ → ℕ) : poly B 0 f = 0 := rfl

lemma poly_succ (B n : ℕ) (f : ℕ → ℕ) : poly B (n + 1) f = poly B n f + f n * B ^ n := rfl

lemma poly_eq_sum (B n : ℕ) (f : ℕ → ℕ) : poly B n f = ∑ i ∈ Finset.range n, f i * B ^ i :=
  sumUp_eq _ n

lemma poly_lt {B n : ℕ} (_hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ i < n, f i < B) :
    poly B n f < B ^ n := by
  induction n with
  | zero => simp [poly_zero]
  | succ n ih =>
    rw [poly_succ, pow_succ']
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf n (Nat.lt_succ_self n)
    have h3 : (f n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
    nlinarith

lemma poly_top {B n : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ i < n + 1, f i < B) :
    poly B (n + 1) f / B ^ n = f n := by
  rw [poly_succ, Nat.add_mul_div_right _ _ (pow_pos hB n),
    Nat.div_eq_of_lt (poly_lt hB (fun i hi => hf i (Nat.lt_succ_of_lt hi))), zero_add]

lemma poly_truncate (B : ℕ) (f : ℕ → ℕ) {j h : ℕ} (hj : j < h) :
    poly B h f ≡ poly B (j + 1) f [MOD B ^ (j + 1)] := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hje : j = h
    · subst hje; rfl
    · have hlt : j < h := by omega
      rw [poly_succ]
      have hdvd : B ^ (j + 1) ∣ f h * B ^ h :=
        dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _
      have hmod : f h * B ^ h ≡ 0 [MOD B ^ (j + 1)] := Nat.modEq_zero_iff_dvd.mpr hdvd
      simpa using (ih hlt).add hmod

def push (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => f i

lemma poly_push (B n a : ℕ) (f : ℕ → ℕ) :
    poly B (n + 1) (push a f) = a + poly B n f * B := by
  induction n with
  | zero => simp [poly_succ, poly_zero, push]
  | succ n ih =>
    rw [poly_succ, ih, poly_succ, push, add_mul, add_assoc]
    congr 1; rw [pow_succ, mul_assoc]

lemma sub_one_dvd_pow_sub_one {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : B - 1 ∣ B ^ n - 1 := by
  have hBmod : B ≡ 1 [MOD B - 1] := by
    by_cases h2 : B = 2
    · subst h2; simp [Nat.ModEq]
    · have h1lt : 1 < B - 1 := by omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt]
      have hB' : B % (B - 1) = ((B - 1) * 1 + 1) % (B - 1) := by congr 1; omega
      rw [hB', Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  have hmod : B ^ n ≡ 1 [MOD B - 1] := by simpa using hBmod.pow n
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow n B (by omega))).mp hmod.symm

lemma poly_const {B : ℕ} (hB : 2 ≤ B) (n c : ℕ) :
    poly B n (fun _ => c) = (B ^ n - 1) / (B - 1) * c := by
  have hB1 : 0 < B - 1 := by omega
  have hmul : (B - 1) * poly B n (fun _ => c) = (B ^ n - 1) * c := by
    induction n with
    | zero => simp [poly_zero]
    | succ n ih =>
      rw [poly_succ, mul_add, ih, pow_succ]
      have h1 : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have h2 : B ^ n ≤ B ^ n * B := Nat.le_mul_of_pos_right _ (by omega)
      zify [show 1 ≤ B by omega, h1, show 1 ≤ B ^ n * B by omega]
      ring
  have hdvd : B - 1 ∣ B ^ n - 1 := sub_one_dvd_pow_sub_one hB n
  have hcancel : (B - 1) * ((B ^ n - 1) / (B - 1) * c) = (B ^ n - 1) * c := by
    rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
  exact Nat.eq_of_mul_eq_mul_left hB1 (hmul.trans hcancel.symm)

/-- Extract the `i`-th base-`B` digit of `x`. -/
def digit (B x i : ℕ) : ℕ := x / B ^ i % B

lemma poly_digits (B x k : ℕ) : poly B k (digit B x) = x % B ^ k := by
  induction k with
  | zero => simp [poly_zero, Nat.mod_one]
  | succ k ih =>
    rw [poly_succ, ih, Nat.mod_pow_succ]
    unfold digit
    rw [mul_comm (x / B ^ k % B)]

lemma recover_digit {B x j : ℕ} (hB : 0 < B) (f : ℕ → ℕ)
    (bound : ∀ i ≤ j, f i < B) (h : x ≡ poly B (j + 1) f [MOD B ^ (j + 1)]) :
    digit B x j = f j := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← pow_succ]
  change x % _ = _ % _ at h
  rw [h, Nat.mod_eq_of_lt (poly_lt hB (fun i hi => bound i (by omega)))]
  exact poly_top hB (fun i hi => bound i (by omega))

lemma poly_digit {B h : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (bound : ∀ i < h, f i < B) (j : ℕ) :
    digit B (poly B h f) j = if j < h then f j else 0 := by
  split_ifs with hj
  · exact recover_digit hB f (fun i hi => bound i (by omega)) (poly_truncate B f hj)
  · have hlt : poly B h f < B ^ j :=
      (poly_lt hB bound).trans_le (Nat.pow_le_pow_right hB (by omega))
    simp [digit, Nat.div_eq_of_lt hlt]

/-- 1D Cauchy convolution of base-`B` digits. -/
def conv (B x y k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), digit B x i * digit B y (k - i)

lemma digit_succ (B x i : ℕ) : digit B x (i + 1) = digit B (x / B) i := by
  rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']

lemma conv_step (B x y : ℕ) :
    conv B x y = fun k => x % B * digit B y k + push 0 (conv B (x / B) y) k := by
  funext k
  cases k with
  | zero => simp [conv, digit, push]
  | succ k =>
    rw [push, conv, Finset.sum_range_succ']
    simp only [digit_succ, Nat.add_sub_add_right, Nat.sub_zero,
      show digit B x 0 = x % B by simp [digit], conv]
    rw [add_comm]

lemma conv_mod (B x y k : ℕ) : x * y ≡ poly B k (conv B x y) [MOD B ^ k] := by
  induction k generalizing x with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have h : poly B (k + 1) (conv B x y) =
        x % B * poly B (k + 1) (digit B y) + poly B k (conv B (x / B) y) * B := by
      rw [conv_step B x y]
      have he := poly_push B k 0 (conv B (x / B) y)
      rw [zero_add] at he
      rw [← he]
      simp only [poly_eq_sum, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    rw [h, poly_digits]
    have h₁ : x % B * y ≡ x % B * (y % B ^ (k + 1)) [MOD B ^ (k + 1)] :=
      Nat.ModEq.mul_left _ (by simp [Nat.ModEq])
    have h₂ := (ih (x / B)).mul_right' B
    rw [← pow_succ] at h₂
    have hh := h₁.add h₂
    rwa [mul_right_comm (x / B) y B, mul_comm (x / B) B, ← add_mul, Nat.mod_add_div] at hh

theorem conv_digit {B : ℕ} (hB : 0 < B) {x y : ℕ}
    (h : ∀ i, conv B x y i < B) (j : ℕ) :
    digit B (x * y) j = conv B x y j :=
  recover_digit hB _ (fun i _ => h i) (conv_mod B x y (j + 1))

/-- Casting out nines: `poly B n f % (B - 1) = (∑_{i < n} f i) % (B - 1)` for `B ≥ 2`. -/
lemma poly_mod_sub_one {B : ℕ} (hB : 2 ≤ B) (n : ℕ) (f : ℕ → ℕ) :
    poly B n f ≡ ∑ i ∈ Finset.range n, f i [MOD B - 1] := by
  have hBmod : B ≡ 1 [MOD B - 1] := by
    by_cases h2 : B = 2
    · subst h2; simp [Nat.ModEq]
    · have h1lt : 1 < B - 1 := by omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt]
      have hB' : B % (B - 1) = ((B - 1) * 1 + 1) % (B - 1) := by congr 1; omega
      rw [hB', Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
  induction n with
  | zero => simp [poly_zero, Nat.ModEq]
  | succ n ih =>
    rw [poly_succ, Finset.sum_range_succ]
    have hpow : B ^ n ≡ 1 [MOD B - 1] := by simpa using hBmod.pow n
    have hterm : f n * B ^ n ≡ f n [MOD B - 1] := by simpa using hpow.mul_left (f n)
    exact ih.add hterm

/-- Exact sum of digits via `x % (B - 1)` whenever `x < B^n` and `∑_{i < n} digit B x i < B - 1`. -/
theorem sum_digits_eq_mod {B x n : ℕ} (hB : 2 ≤ B) (hx : x < B ^ n)
    (hsum : ∑ i ∈ Finset.range n, digit B x i < B - 1) :
    ∑ i ∈ Finset.range n, digit B x i = x % (B - 1) := by
  have h1 := poly_mod_sub_one hB n (digit B x)
  rw [poly_digits, Nat.mod_eq_of_lt hx] at h1
  change x % (B - 1) = (∑ i ∈ Finset.range n, digit B x i) % (B - 1) at h1
  rw [h1, Nat.mod_eq_of_lt hsum]

/-- Digit-wise bitwise AND for power-of-two radix `B = 2^b`. -/
lemma digit_and_two_pow (b x y i : ℕ) :
    digit (2 ^ b) (x &&& y) i = digit (2 ^ b) x i &&& digit (2 ^ b) y i := by
  have hshift : ∀ j, (x &&& y) >>> j = (x >>> j) &&& (y >>> j) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_and]
  unfold digit
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, hshift, Nat.and_mod_two_pow]

/-- Shifting right by `b * s` shifts base-`2^b` digits by `s`. -/
lemma digit_shiftRight_two_pow (b x s i : ℕ) :
    digit (2 ^ b) (x >>> (b * s)) i = digit (2 ^ b) x (s + i) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_mul, ← pow_add, ← mul_add]

/-! ### 1D Packed Lower-Bound Engine (`unit64 = 2^64`, `base129 = 2^129`) for Model 2 `PW` -/

def unit64 : ℕ := 2 ^ 64
def base129 : ℕ := 2 ^ 129

def laneMask1D (len : ℕ) : ℕ :=
  ((1 <<< (129 * len)) - 1) / (base129 - 1) * (unit64 - 1)

def trim1D (x start len : ℕ) : ℕ :=
  (x >>> (129 * start + 64)) &&& laneMask1D len

lemma laneMask1D_digit (i len : ℕ) :
    digit base129 (laneMask1D len) i = if i < len then unit64 - 1 else 0 := by
  have he : laneMask1D len = poly base129 len (fun _ => unit64 - 1) := by
    rw [poly_const (by decide), laneMask1D, Nat.shiftLeft_eq, one_mul, pow_mul]
    rfl
  rw [he, poly_digit (by decide) (fun _ _ => by decide)]

lemma trim1D_le (x start len i : ℕ) :
    digit base129 (trim1D x start len) i * unit64 ≤ digit base129 x (start + i) := by
  rw [trim1D, show base129 = 2 ^ 129 from rfl, digit_and_two_pow,
    show (2 ^ 129 : ℕ) = base129 from rfl, laneMask1D_digit]
  split_ifs
  · rw [show unit64 = 2 ^ 64 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold digit
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 64 ∣ base129 from pow_dvd_pow 2 (by decide : 64 ≤ 129)),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show 2 ^ (129 * start + 64) * base129 ^ i = base129 ^ (start + i) * 2 ^ 64 by
        unfold base129; rw [pow_add, pow_add, pow_mul]; ring,
      ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self]
    apply (Nat.div_mul_le_self _ _).trans
    have hd : (2 : ℕ) ^ 64 * 2 ^ 64 ∣ base129 := by
      rw [← pow_add]; exact pow_dvd_pow 2 (by decide : 64 + 64 ≤ 129)
    rw [← Nat.mod_mod_of_dvd (x / base129 ^ (start + i)) hd]
    exact Nat.mod_le _ _
  · simp

structure Win1D where
  start : ℕ
  val : ℕ
  deriving DecidableEq, Repr

def mul1D (a b : Win1D) (off len : ℕ) : Win1D :=
  ⟨a.start + b.start + off, trim1D (a.val * b.val) off len⟩

/-- Exact `k`-th coefficient of `(∑_{i=0}^{d} p_i z^i)^m` for a probability vector `p : Fin (d + 1) → ℝ`. -/
noncomputable def iidSumProb {d : ℕ} (p : Fin (d + 1) → ℝ) (m k : ℕ) : ℝ :=
  ∑ v : Fin m → Fin (d + 1),
    if (∑ j : Fin m, (v j).val) = k then ∏ j : Fin m, p (v j) else 0

lemma iidSumProb_nonneg {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) (m k : ℕ) :
    0 ≤ iidSumProb p m k :=
  Finset.sum_nonneg fun v _ => by split_ifs; exact Finset.prod_nonneg fun j _ => hp _; exact le_rfl

lemma iidSumProb_sum_le {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin (d + 1), p i = 1) (m k : ℕ) :
    iidSumProb p m k ≤ 1 := by
  calc
    iidSumProb p m k ≤ ∑ v : Fin m → Fin (d + 1), ∏ j : Fin m, p (v j) :=
      Finset.sum_le_sum fun v _ => by
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun j _ => hp _
    _ = ∏ _j : Fin m, ∑ i : Fin (d + 1), p i := (Fintype.prod_sum _).symm
    _ = 1 := by simp [hsum]

lemma iidSumProb_add {d : ℕ} {p : Fin (d + 1) → ℝ} (m₁ m₂ k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), iidSumProb p m₁ i * iidSumProb p m₂ (k - i) ≤ iidSumProb p (m₁ + m₂) k := by
  -- Bijection `(Fin m₁ → Fin (d+1)) × (Fin m₂ → Fin (d+1)) ≃ (Fin (m₁ + m₂) → Fin (d+1))`
  let e : (Fin (m₁ + m₂) → Fin (d + 1)) ≃ (Fin m₁ → Fin (d + 1)) × (Fin m₂ → Fin (d + 1)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hconv :
      (∑ i ∈ Finset.range (k + 1), iidSumProb p m₁ i * iidSumProb p m₂ (k - i)) =
      ∑ ab : (Fin m₁ → Fin (d + 1)) × (Fin m₂ → Fin (d + 1)),
        if (∑ j : Fin m₁, (ab.1 j).val) + (∑ j : Fin m₂, (ab.2 j).val) = k
        then (∏ j : Fin m₁, p (ab.1 j)) * (∏ j : Fin m₂, p (ab.2 j)) else 0 := by
    unfold iidSumProb
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 : ∀ v₁ : Fin m₁ → Fin (d + 1),
        (∑ i ∈ Finset.range (k + 1), ∑ v₂ : Fin m₂ → Fin (d + 1),
          (if (∑ j, (v₁ j).val) = i then ∏ j, p (v₁ j) else 0) *
          (if (∑ j, (v₂ j).val) = k - i then ∏ j, p (v₂ j) else 0)) =
        ∑ v₂ : Fin m₂ → Fin (d + 1), ∑ i ∈ Finset.range (k + 1),
          (if (∑ j, (v₁ j).val) = i then ∏ j, p (v₁ j) else 0) *
          (if (∑ j, (v₂ j).val) = k - i then ∏ j, p (v₂ j) else 0) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ab _ => ?_
    set s₁ := ∑ j : Fin m₁, (ab.1 j).val
    set s₂ := ∑ j : Fin m₂, (ab.2 j).val
    by_cases hsum : s₁ + s₂ = k
    · simp only [hsum, ↓reduceIte]
      have hmem : s₁ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have honly : ∀ i ∈ Finset.range (k + 1),
          (if s₁ = i then ∏ j, p (ab.1 j) else 0) * (if s₂ = k - i then ∏ j, p (ab.2 j) else 0) =
          if i = s₁ then (∏ j, p (ab.1 j)) * (∏ j, p (ab.2 j)) else 0 := by
        intro i _
        by_cases hi : i = s₁
        · subst hi; simp [show s₂ = k - s₁ by omega]
        · simp [hi, Ne.symm hi]
      rw [Finset.sum_congr rfl honly, Finset.sum_ite_eq', ite_eq_left hmem]
    · simp only [hsum, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      by_cases h1 : s₁ = i
      · have h2 : s₂ ≠ k - i := by have := Finset.mem_range.mp hi; omega
        simp [h1, h2]
      · simp [h1]
  rw [hconv]
  refine le_of_eq ?_
  unfold iidSumProb
  refine Fintype.sum_equiv e.symm _ _ fun ab => ?_
  have hsum_eq : (∑ j : Fin (m₁ + m₂), (e.symm ab j).val) =
      (∑ j : Fin m₁, (ab.1 j).val) + (∑ j : Fin m₂, (ab.2 j).val) := by
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x => (Sum.elim ab.1 ab.2 x).val)
      (fun j => by simp [e, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]),
      Fintype.sum_sum_type]
    rfl
  have hprod_eq : (∏ j : Fin (m₁ + m₂), p (e.symm ab j)) =
      (∏ j : Fin m₁, p (ab.1 j)) * (∏ j : Fin m₂, p (ab.2 j)) := by
    rw [Fintype.prod_equiv finSumFinEquiv.symm _ (fun x => p (Sum.elim ab.1 ab.2 x))
      (fun j => by simp [e, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]),
      Fintype.prod_sum_type]
    rfl
  rw [hsum_eq, hprod_eq]

/-- `Win1D` lower-bound invariant for `iidSumProb p m`. -/
def Lower1D {d : ℕ} (p : Fin (d + 1) → ℝ) (m : ℕ) (w : Win1D) : Prop :=
  ∀ j : ℕ, (digit base129 w.val j : ℝ) ≤ (unit64 : ℝ) * iidSumProb p m (w.start + j)

lemma Lower1D.product {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    {m₁ m₂ : ℕ} {a b : Win1D} (ha : Lower1D p m₁ a) (hb : Lower1D p m₂ b) (k : ℕ) :
    (conv base129 a.val b.val k : ℝ) ≤ (unit64 : ℝ) ^ 2 * iidSumProb p (m₁ + m₂) (a.start + b.start + k) := by
  have hconv_le : (conv base129 a.val b.val k : ℝ) ≤
      (unit64 : ℝ) ^ 2 * ∑ i ∈ Finset.range (k + 1), iidSumProb p m₁ (a.start + i) * iidSumProb p m₂ (b.start + (k - i)) := by
    unfold conv
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.cast_mul, sq]
    calc
      (digit base129 a.val i : ℝ) * (digit base129 b.val (k - i) : ℝ)
          ≤ ((unit64 : ℝ) * iidSumProb p m₁ (a.start + i)) * ((unit64 : ℝ) * iidSumProb p m₂ (b.start + (k - i))) :=
            mul_le_mul (ha i) (hb (k - i)) (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (iidSumProb_nonneg hp _ _))
      _ = _ := by ring
  refine hconv_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (iidSumProb_add m₁ m₂ (a.start + b.start + k))
  have hsub : (Finset.range (k + 1)).image (· + a.start) ⊆ Finset.range (a.start + b.start + k + 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi ⊢; omega
  have hsum_img :
      (∑ i ∈ Finset.range (k + 1), iidSumProb p m₁ (a.start + i) * iidSumProb p m₂ (b.start + (k - i))) =
      ∑ x ∈ (Finset.range (k + 1)).image (· + a.start),
        iidSumProb p m₁ x * iidSumProb p m₂ (a.start + b.start + k - x) := by
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [add_comm i a.start, show a.start + b.start + k - (a.start + i) = b.start + (k - i) by omega]
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    mul_nonneg (iidSumProb_nonneg hp _ _) (iidSumProb_nonneg hp _ _)

lemma Lower1D.no_carry {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin (d + 1), p i = 1)
    {m₁ m₂ : ℕ} {a b : Win1D} (ha : Lower1D p m₁ a) (hb : Lower1D p m₂ b) (k : ℕ) :
    conv base129 a.val b.val k < base129 := by
  have h1 := (ha.product hp hb k).trans (mul_le_mul_of_nonneg_left (iidSumProb_sum_le hp hsum _ _) (sq_nonneg _))
  rw [mul_one] at h1
  have hnat : conv base129 a.val b.val k ≤ unit64 ^ 2 := by exact_mod_cast h1
  exact lt_of_le_of_lt hnat (by decide : unit64 ^ 2 < base129)

lemma Lower1D.mul1D {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin (d + 1), p i = 1)
    {m₁ m₂ : ℕ} {a b : Win1D} (ha : Lower1D p m₁ a) (hb : Lower1D p m₂ b) (off len : ℕ) :
    Lower1D p (m₁ + m₂) (mul1D a b off len) := by
  intro j
  dsimp only [Cert.mul1D]
  have htrim : (digit base129 (trim1D (a.val * b.val) off len) j : ℝ) * (unit64 : ℝ) ≤
      (digit base129 (a.val * b.val) (off + j) : ℝ) := by
    exact_mod_cast trim1D_le (a.val * b.val) off len j
  rw [conv_digit (by decide) (ha.no_carry hp hsum hb)] at htrim
  have hprod := ha.product hp hb (off + j)
  have hadd : a.start + b.start + (off + j) = a.start + b.start + off + j := by omega
  rw [hadd] at hprod
  have hu_pos : (0 : ℝ) < (unit64 : ℝ) := by unfold unit64; positivity
  nlinarith

/-- Leaf `Win1D` from integer weights `f : ℕ → ℕ` summing to `den`. -/
def leaf1D (len den : ℕ) (f : ℕ → ℕ) : Win1D :=
  ⟨0, poly base129 len (fun i => unit64 * f i / den)⟩

lemma leaf1D_lower {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    {den : ℕ} (hden : 0 < den) {f : ℕ → ℕ}
    (hf : ∀ i (hi : i < d + 1), (f i : ℝ) / (den : ℝ) ≤ p ⟨i, hi⟩)
    (hbound : ∀ i < d + 1, f i ≤ den) :
    Lower1D p 1 (leaf1D (d + 1) den f) := by
  intro j
  simp only [leaf1D, Nat.zero_add]
  have hsmall : ∀ i < d + 1, unit64 * f i / den < base129 := fun i hi => by
    have h1 : unit64 * f i / den ≤ unit64 := by
      rw [Nat.div_le_iff_le_mul_add_pred hden]
      have := hbound i hi
      nlinarith
    exact lt_of_le_of_lt h1 (by decide : unit64 < base129)
  rw [poly_digit (by decide) hsmall]
  split_ifs with hj
  · have hdiv : ((unit64 * f j / den : ℕ) : ℝ) ≤ (unit64 : ℝ) * ((f j : ℝ) / (den : ℝ)) := by
      have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
      rw [← mul_div_assoc, le_div_iff₀ hdenR]
      exact_mod_cast Nat.div_mul_le_self (unit64 * f j) den
    have hiid : iidSumProb p 1 j = p ⟨j, hj⟩ := by
      unfold iidSumProb
      let v0 : Fin 1 → Fin (d + 1) := fun _ => ⟨j, hj⟩
      have honly : ∀ v : Fin 1 → Fin (d + 1),
          (if (∑ i : Fin 1, (v i).val) = j then ∏ i : Fin 1, p (v i) else 0) =
          if v = v0 then p ⟨j, hj⟩ else 0 := by
        intro v
        by_cases hv : v = v0
        · subst hv; simp [v0]
        · have hne : (v 0).val ≠ j := by
            intro h; apply hv; funext i
            rw [Fin.eq_zero i]; exact Fin.ext h
          simp [hv, hne]
      rw [Finset.sum_congr rfl fun v _ => honly v, Finset.sum_ite_eq']
      simp
    rw [hiid]
    exact hdiv.trans (mul_le_mul_of_nonneg_left (hf j hj) (Nat.cast_nonneg _))
  · simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (iidSumProb_nonneg hp _ _)

inductive Plan1D
  | one
  | square (arg : Plan1D) (off len : ℕ)
  | join (a b : Plan1D) (off len : ℕ)
  deriving Repr

namespace Plan1D

def degree : Plan1D → ℕ
  | one => 1
  | square p _ _ => p.degree + p.degree
  | join p q _ _ => p.degree + q.degree

def applyTo (init : Win1D) : Plan1D → Win1D
  | one => init
  | square p off len => let x := applyTo init p; mul1D x x off len
  | join p q off len => mul1D (applyTo init p) (applyTo init q) off len

lemma correct (plan : Plan1D) {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin (d + 1), p i = 1) {init : Win1D} (hl : Lower1D p 1 init) :
    Lower1D p plan.degree (plan.applyTo init) := by
  induction plan with
  | one => exact hl
  | square pl off len ih => exact ih.mul1D hp hsum ih off len
  | join pl qr off len ih1 ih2 => exact ih1.mul1D hp hsum ih2 off len

def verify (plan : Plan1D) (init : Win1D) (n s target : ℕ) : Bool :=
  let w := plan.applyTo init
  plan.degree == n && decide (w.start ≤ s) && decide (target ≤ digit base129 w.val (s - w.start))

theorem verified (plan : Plan1D) {d : ℕ} {p : Fin (d + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin (d + 1), p i = 1) {init : Win1D} (hl : Lower1D p 1 init)
    {n s target : ℕ} (hc : plan.verify init n s target = true) :
    (target : ℝ) / (unit64 : ℝ) ≤ iidSumProb p n s := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨rfl, hs⟩, ht⟩ := hc
  have h1 := plan.correct hp hsum hl (s - (plan.applyTo init).start)
  rw [Nat.add_sub_of_le hs] at h1
  have htR : (target : ℝ) ≤ (digit base129 (plan.applyTo init).val (s - (plan.applyTo init).start) : ℝ) := by
    exact_mod_cast ht
  rw [div_le_iff₀ (by unfold unit64; positivity : (0 : ℝ) < (unit64 : ℝ)), mul_comm]
  exact htR.trans h1

end Plan1D

/-- Bridge: `iidSumProb (fun k => hypProb n w wr k.val) n (w * wr) = PW n w wr`. -/
lemma iidSumProb_eq_PW (n w wr : ℕ) [NeZero n] :
    iidSumProb (fun k : Fin (min w wr + 1) => hypProb n w wr k.val) n (w * wr) = PW n w wr := by
  unfold iidSumProb PW m2Weight
  let e : (Fin n → Fin (min w wr + 1)) ≃ (ZMod n → Fin (min w wr + 1)) :=
    Equiv.arrowCongr (ZMod.finEquiv n).toEquiv (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun v => ?_
  have hsum : (∑ j : ZMod n, (e v j).val) = ∑ j : Fin n, (v j).val :=
    Fintype.sum_equiv (ZMod.finEquiv n).toEquiv.symm _ _ fun j => by simp [e]
  have hprod : (∏ j : ZMod n, hypProb n w wr (e v j).val) = ∏ j : Fin n, hypProb n w wr (v j).val :=
    Fintype.prod_equiv (ZMod.finEquiv n).toEquiv.symm _ _ fun j => by simp [e]
  rw [hsum, hprod]

/-! ### 2D Packed Lower & Upper Engine (`unit40 = 2^40`, `base86 = 2^86`) -/

def unit40 : ℕ := 2 ^ 40
def base86 : ℕ := 2 ^ 86
def unit46 : ℕ := 2 ^ 46

/-- `O(1)` 2D indicator mask placing `1` at every `(da, dk)` with `da < aLen, dk < kLen`
at row stride `stride` (valid whenever `kLen ≤ stride` and `0 < stride`). -/
def boxMask86 (stride aLen kLen : ℕ) : ℕ :=
  if stride == 0 || aLen == 0 || kLen == 0 then 0
  else
    let rowMask := ((1 <<< (86 * kLen)) - 1) / (base86 - 1)
    let colMask := ((1 <<< (86 * stride * aLen)) - 1) / ((1 <<< (86 * stride)) - 1)
    rowMask * colMask

/-- Digit characterization of `boxMask86`: for `kLen ≤ stride`, digit `j` is `1` iff
`j / stride < aLen ∧ j % stride < kLen`, and `0` otherwise. -/
lemma boxMask86_digit {stride aLen kLen : ℕ} (hs : 0 < stride) (hks : kLen ≤ stride) (j : ℕ) :
    digit base86 (boxMask86 stride aLen kLen) j =
      if j / stride < aLen ∧ j % stride < kLen then 1 else 0 := by
  by_cases ha : aLen = 0
  · subst ha; simp [boxMask86, digit]
  by_cases hk : kLen = 0
  · subst hk; simp [boxMask86, digit]
  have hcond : (stride == 0 || aLen == 0 || kLen == 0) = false := by
    simp [hs.ne', ha, hk]
  unfold boxMask86
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  set rowMask := ((1 <<< (86 * kLen)) - 1) / (base86 - 1)
  set colMask := ((1 <<< (86 * stride * aLen)) - 1) / ((1 <<< (86 * stride)) - 1)
  have hrow : rowMask = poly base86 kLen (fun _ => 1) := by
    rw [poly_const (by decide), mul_one]; simp [rowMask, base86, Nat.shiftLeft_eq, pow_mul]
  have hB : 2 ≤ base86 ^ stride := by
    have : 2 ≤ base86 := by decide
    exact this.trans (Nat.le_self_pow hs.ne' base86)
  have hcol : colMask = poly (base86 ^ stride) aLen (fun _ => 1) := by
    rw [poly_const hB, mul_one]
    simp [colMask, base86, Nat.shiftLeft_eq, pow_mul, mul_assoc]
  have hrow_lt : rowMask < base86 ^ stride := by
    rw [hrow]
    exact (poly_lt (by decide) (fun _ _ => by decide)).trans_le (Nat.pow_le_pow_right (by decide) hks)
  have hprod_poly : rowMask * colMask = poly (base86 ^ stride) aLen (fun _ => rowMask) := by
    rw [hcol, poly_eq_sum, poly_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Extract digit `j = q * stride + r` with `r < stride`
  set q := j / stride
  set r := j % stride
  have hj_eq : j = q * stride + r := by
    have := Nat.div_add_mod j stride; rw [mul_comm] at this; exact this.symm
  have hr_lt : r < stride := Nat.mod_lt j hs
  -- First compute `(rowMask * colMask) / base86^(q * stride) % base86^stride = if q < aLen then rowMask else 0`
  have hblock : digit (base86 ^ stride) (rowMask * colMask) q = if q < aLen then rowMask else 0 := by
    rw [hprod_poly, poly_digit (pow_pos (by decide) stride) (fun _ _ => hrow_lt)]
  have hdig_eq : digit base86 (rowMask * colMask) j =
      digit base86 (digit (base86 ^ stride) (rowMask * colMask) q) r := by
    unfold digit
    rw [hj_eq, pow_add, mul_comm q stride, pow_mul, ← Nat.div_div_eq_div_mul]
    set X := rowMask * colMask / (base86 ^ stride) ^ q
    have hdvd : base86 ^ r * base86 ∣ base86 ^ stride := by
      rw [← pow_succ]; exact pow_dvd_pow base86 (by omega)
    rw [← Nat.mod_mul_right_div_self X (base86 ^ r) base86,
      ← Nat.mod_mul_right_div_self (X % base86 ^ stride) (base86 ^ r) base86,
      Nat.mod_mod_of_dvd X hdvd]
  rw [hdig_eq, hblock]
  by_cases hq : q < aLen
  · by_cases hr : r < kLen
    · simp only [hq, hr, and_self, ↓reduceIte]
      rw [hrow, poly_digit (by decide) (fun _ _ => by decide)]
      simp [hr]
    · simp only [hq, hr, and_false, ↓reduceIte]
      rw [hrow, poly_digit (by decide) (fun _ _ => by decide)]
      simp [hr]
  · simp [hq, digit]

/-- Extract exact `mod (base86 - 1)` slice sum of `len` digits starting at `s0` from a base-`base86` `Nat`. -/
def sliceSum86 (row s0 len : ℕ) : ℕ :=
  ((row >>> (86 * s0)) &&& ((1 <<< (86 * len)) - 1)) % (base86 - 1)

lemma sliceSum86_eq {row s0 len : ℕ}
    (hsum : ∑ i ∈ Finset.range len, digit base86 row (s0 + i) < base86 - 1) :
    sliceSum86 row s0 len = ∑ i ∈ Finset.range len, digit base86 row (s0 + i) := by
  unfold sliceSum86
  set x := (row >>> (86 * s0)) &&& ((1 <<< (86 * len)) - 1)
  have hx_lt : x < base86 ^ len := by
    have h1 : x ≤ (1 <<< (86 * len)) - 1 := by
      dsimp only [x]
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
    have h2 : (1 <<< (86 * len)) = base86 ^ len := by
      rw [Nat.shiftLeft_eq, one_mul, base86, ← pow_mul]
    have h3 : 0 < base86 ^ len := by unfold base86; positivity
    omega
  have hdig : ∀ i < len, digit base86 x i = digit base86 row (s0 + i) := by
    intro i hi
    dsimp only [x]
    rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
    have hmask : digit (2 ^ 86) ((1 <<< (86 * len)) - 1) i = 2 ^ 86 - 1 := by
      have heq : (1 <<< (86 * len)) - 1 = poly (2 ^ 86) len (fun _ => 2 ^ 86 - 1) := by
        rw [poly_const (by decide), Nat.shiftLeft_eq, one_mul, pow_mul]
        exact (Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide : 2 ≤ 2 ^ 86) len)).symm
      rw [heq, poly_digit (by decide) (fun _ _ => by decide)]
      simp [hi]
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, digit_shiftRight_two_pow]
    unfold digit
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hsum_eq : (∑ i ∈ Finset.range len, digit base86 x i) =
      ∑ i ∈ Finset.range len, digit base86 row (s0 + i) :=
    Finset.sum_congr rfl fun i hi => hdig i (Finset.mem_range.mp hi)
  rw [← hsum_eq]
  exact (sum_digits_eq_mod (by decide) hx_lt (hsum_eq ▸ hsum)).symm

/-- 2D packed window storing `(a0 + da, k0 + dk)` at digit `da * stride + dk` in base `base86`. -/
structure Win2D where
  a0 : ℕ
  aLen : ℕ
  k0 : ℤ
  kLen : ℕ
  stride : ℕ
  val : ℕ
  deriving DecidableEq, Repr

/-- 2D packed upper-bound window with tracked `ℓ¹` dropped mass `edrop / unit40`. -/
structure Win2DU where
  w : Win2D
  edrop : ℕ
  deriving DecidableEq, Repr

/-- Divide-and-conquer repacking of `len` rows from stride `oldS` to stride `effS` (`O(len log len)` kernel memory). -/
def repack2DDC (oldS effS rowMask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, len, val => if len == 0 then 0 else val &&& rowMask
  | fuel + 1, len, val =>
    if len == 0 then 0
    else if len == 1 then val &&& rowMask
    else
      let mid := len / 2
      let loVal := val &&& ((1 <<< (86 * (mid * oldS))) - 1)
      let hiVal := val >>> (86 * (mid * oldS))
      let loRes := repack2DDC oldS effS rowMask fuel mid loVal
      let hiRes := repack2DDC oldS effS rowMask fuel (len - mid) hiVal
      loRes + (hiRes <<< (86 * (mid * effS)))

/-- Tail-recursive Horner loop fallback for `repack2D` when `aLen > 2^16`. -/
def repack2DGo (val oldStride newStride rowMask : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | da + 1, acc =>
    let row := (val >>> (86 * (da * oldStride))) &&& rowMask
    repack2DGo val oldStride newStride rowMask da ((acc <<< (86 * newStride)) + row)

lemma repack2DDC_eq_sumUp (oldS effS kLen : ℕ) (hks : kLen ≤ oldS) :
    ∀ (fuel len val : ℕ), len ≤ 2 ^ fuel →
      repack2DDC oldS effS ((1 <<< (86 * kLen)) - 1) fuel len val =
        sumUp (fun da => ((val >>> (86 * (da * oldS))) &&& ((1 <<< (86 * kLen)) - 1)) <<< (86 * (da * effS))) len
  | 0, len, val, hlen => by
    have hl : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases hl with rfl | rfl
    · simp [repack2DDC, sumUp]
    · simp [repack2DDC, sumUp]
  | fuel + 1, len, val, hlen => by
    unfold repack2DDC
    by_cases h0 : len = 0
    · subst h0; simp [sumUp]
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1; simp [sumUp]
      · simp only [h1, ↓reduceIte]
        set mid := len / 2
        have hmid_le : mid ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
          omega
        have hrem_le : len - mid ≤ 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
          omega
        rw [repack2DDC_eq_sumUp oldS effS kLen hks fuel mid _ hmid_le,
            repack2DDC_eq_sumUp oldS effS kLen hks fuel (len - mid) _ hrem_le]
        rw [sumUp_eq, sumUp_eq, sumUp_eq]
        have hsplit : len = mid + (len - mid) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun da hda => ?_
          have hda' : da < mid := Finset.mem_range.mp hda
          congr 1
          simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
              Nat.shiftRight_eq_div_pow]
          have hdvd : 2 ^ (86 * (da * oldS)) * 2 ^ (86 * kLen) ∣ 2 ^ (86 * (mid * oldS)) := by
            rw [← pow_add]
            apply pow_dvd_pow 2
            have hle : da * oldS + kLen ≤ mid * oldS := by
              have h1' : (da + 1) * oldS ≤ mid * oldS := Nat.mul_le_mul_right oldS (by omega)
              rw [Nat.add_mul, one_mul] at h1'; omega
            omega
          exact (Nat.mod_mul_right_div_self _ _ _).symm.trans
            ((congrArg (· / 2 ^ (86 * (da * oldS))) (Nat.mod_mod_of_dvd val hdvd)).trans
              (Nat.mod_mul_right_div_self _ _ _))
        · rw [Nat.shiftLeft_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun da _ => ?_
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          rw [mul_assoc, ← pow_add, Nat.div_div_eq_div_mul, ← pow_add]
          have he1 : 86 * (mid * oldS) + 86 * (da * oldS) = 86 * ((mid + da) * oldS) := by ring
          have he2 : 86 * (da * effS) + 86 * (mid * effS) = 86 * ((mid + da) * effS) := by ring
          rw [he1, he2]

lemma repack2DGo_eq (val oldStride newStride rowMask : ℕ) :
    ∀ (rem acc : ℕ),
      repack2DGo val oldStride newStride rowMask rem acc =
        (acc <<< (86 * (rem * newStride))) +
        sumUp (fun da => ((val >>> (86 * (da * oldStride))) &&& rowMask) <<< (86 * (da * newStride))) rem
  | 0, acc => by simp [repack2DGo, sumUp]
  | da + 1, acc => by
    rw [repack2DGo, repack2DGo_eq, sumUp]
    simp only [Nat.shiftLeft_eq]
    rw [add_mul, mul_assoc, ← pow_add]
    have h1 : 86 * newStride + 86 * (da * newStride) = 86 * ((da + 1) * newStride) := by ring
    rw [h1]; ring

/-- Repack a `Win2D` to a new row stride `newStride ≥ w.kLen` in `O(aLen log aLen)` divide-and-conquer memory. -/
def repack2D (w : Win2D) (newStride : ℕ) : Win2D :=
  let rowMask := (1 <<< (86 * w.kLen)) - 1
  let newVal :=
    if w.aLen ≤ 2 ^ 16 then repack2DDC w.stride newStride rowMask 16 w.aLen w.val
    else repack2DGo w.val w.stride newStride rowMask w.aLen 0
  { w with stride := newStride, val := newVal }

lemma repack2D_val_eq_sumUp {w : Win2D} (hw : w.kLen ≤ w.stride) (newStride : ℕ) :
    (repack2D w newStride).val =
      sumUp (fun da => ((w.val >>> (86 * (da * w.stride))) &&& ((1 <<< (86 * w.kLen)) - 1)) <<<
        (86 * (da * newStride))) w.aLen := by
  unfold repack2D
  dsimp only
  split_ifs with hle
  · exact repack2DDC_eq_sumUp w.stride newStride w.kLen hw 16 w.aLen w.val hle
  · rw [repack2DGo_eq, Nat.zero_shiftLeft, zero_add]

/-- Exact 2D slope shear `k'' = k' - ds * a` using divide-and-conquer `repack2DDC` (zero rounding, zero `edrop`). -/
def shear2D (w : Win2D) (ds : ℤ) (newStride : ℕ) : Win2D :=
  let d := ds.natAbs
  let kLenNew := w.kLen + d * (w.aLen - 1)
  let rowMask := (1 <<< (86 * w.kLen)) - 1
  if ds ≤ 0 then
    let effS := newStride + d
    let k0New := w.k0 - ds * (w.a0 : ℤ)
    let newVal :=
      if w.aLen ≤ 2 ^ 16 then repack2DDC w.stride effS rowMask 16 w.aLen w.val
      else repack2DGo w.val w.stride effS rowMask w.aLen 0
    ⟨w.a0, w.aLen, k0New, kLenNew, newStride, newVal⟩
  else if w.aLen ≤ 1 then
    let k0New := w.k0 - ds * (w.a0 : ℤ)
    let newVal := if w.aLen == 1 then w.val &&& rowMask else 0
    ⟨w.a0, w.aLen, k0New, kLenNew, newStride, newVal⟩
  else
    let effS := newStride - d
    let k0New := w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ)
    let raw :=
      if w.aLen ≤ 2 ^ 16 then repack2DDC w.stride effS rowMask 16 w.aLen w.val
      else repack2DGo w.val w.stride effS rowMask w.aLen 0
    let newVal := raw <<< (86 * ((w.aLen - 1) * d))
    ⟨w.a0, w.aLen, k0New, kLenNew, newStride, newVal⟩

/-- Exact 2D slope shear on `Win2DU` (preserves `edrop`). -/
def Win2DU.shear (u : Win2DU) (ds : ℤ) (newStride : ℕ) : Win2DU :=
  ⟨shear2D u.w ds newStride, u.edrop⟩

/-- Extract row `targetA` from a `Win2D` as a 1D base-`base86` packed `Nat`. -/
def extractRow2D (w : Win2D) (targetA : ℕ) : ℕ :=
  if targetA < w.a0 || w.a0 + w.aLen ≤ targetA then 0
  else
    let da := targetA - w.a0
    (w.val >>> (86 * (da * w.stride))) &&& ((1 <<< (86 * w.kLen)) - 1)

/-- 2D packed lower-bound multiplication (rounds down from `unit40^2` to `unit40`). -/
def mulLo2D (a b : Win2D) (aOff aLenNew kOff kLenNew : ℕ) : Win2D :=
  let s := a.stride
  let prod := a.val * b.val
  let mask := boxMask86 s aLenNew kLenNew * (unit46 - 1)
  let shifted := (prod >>> (86 * (aOff * s + kOff) + 40)) &&& mask
  ⟨a.a0 + b.a0 + aOff, aLenNew, a.k0 + b.k0 + (kOff : ℤ), kLenNew, s, shifted⟩

/-- 2D packed upper-bound multiplication with exact `mod (base86 - 1)` dropped mass
(avoids allocating 2×-size `fullMask` and `droppedProd` big-ints). -/
def mulHi2D (a b : Win2DU) (aOff aLenNew kOff kLenNew : ℕ) : Win2DU :=
  let s := a.w.stride
  let prod := a.w.val * b.w.val
  let box := boxMask86 s aLenNew kLenNew
  let keptShifted := (prod >>> (86 * (aOff * s + kOff))) &&& (box * (base86 - 1))
  let sumA := a.w.val % (base86 - 1)
  let sumB := b.w.val % (base86 - 1)
  let keptSum := keptShifted % (base86 - 1)
  let droppedSum := sumA * sumB - keptSum
  let edropBox := (droppedSum + unit40 - 1) / unit40
  let ceilBias := box * (unit40 - 1)
  let valNew := ((keptShifted + ceilBias) >>> 40) &&& (box * (unit46 - 1))
  let edropProp := a.edrop + (sumA * b.edrop + unit40 - 1) / unit40
  ⟨⟨a.w.a0 + b.w.a0 + aOff, aLenNew, a.w.k0 + b.w.k0 + (kOff : ℤ), kLenNew, s, valNew⟩,
    edropProp + edropBox⟩

/-! ### 2D Validity, Box Distributions, and Soundness of `repack2D`, `mulLo2D`, `mulHi2D` -/

/-- Structural validity of a 2D packed window `w`. -/
def Valid2D (w : Win2D) : Prop :=
  0 < w.stride ∧ w.kLen ≤ w.stride ∧
  w.val < base86 ^ (w.aLen * w.stride) ∧
  ∀ j, ¬(j / w.stride < w.aLen ∧ j % w.stride < w.kLen) → digit base86 w.val j = 0

/-- Stored digit at logical coordinate `(a, k)`, or `0` outside `w`'s box. -/
def cell2D (w : Win2D) (a : ℕ) (k : ℤ) : ℕ :=
  if w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧ w.k0 ≤ k ∧ k < w.k0 + (w.kLen : ℤ) then
    digit base86 w.val ((a - w.a0) * w.stride + (k - w.k0).toNat)
  else 0

/-- Finite 2D coordinate box `[0, A] × [-K, K]`. -/
def box2D (A K : ℕ) : Finset (ℕ × ℤ) :=
  Finset.range (A + 1) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Abstract 2D probability distribution supported on `box2D A K`. -/
structure Dist2D (P : ℕ → ℤ → ℝ) (A K : ℕ) : Prop where
  nonneg : ∀ a k, 0 ≤ P a k
  supp : ∀ a k, (a, k) ∉ box2D A K → P a k = 0
  sum_one : ∑ p ∈ box2D A K, P p.1 p.2 = 1

/-- 2D discrete convolution of two distributions supported on `box2D A₁ K₁` and `box2D A₂ K₂`. -/
def conv2D (P₁ P₂ : ℕ → ℤ → ℝ) (A₁ K₁ : ℕ) (a : ℕ) (k : ℤ) : ℝ :=
  ∑ p ∈ box2D A₁ K₁, if p.1 ≤ a then P₁ p.1 p.2 * P₂ (a - p.1) (k - p.2) else 0

lemma conv2D_dist {P₁ P₂ : ℕ → ℤ → ℝ} {A₁ K₁ A₂ K₂ : ℕ}
    (h1 : Dist2D P₁ A₁ K₁) (h2 : Dist2D P₂ A₂ K₂) :
    Dist2D (conv2D P₁ P₂ A₁ K₁) (A₁ + A₂) (K₁ + K₂) where
  nonneg a k := Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (h1.nonneg _ _) (h2.nonneg _ _)
    · exact le_rfl
  supp a k hnot := by
    unfold conv2D
    refine Finset.sum_eq_zero fun p hp => ?_
    split_ifs with hle
    · have hp1 : p.1 ≤ A₁ ∧ -(K₁ : ℤ) ≤ p.2 ∧ p.2 ≤ (K₁ : ℤ) := by
        simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
        omega
      have hnot2 : (a - p.1, k - p.2) ∉ box2D A₂ K₂ := by
        intro hmem
        simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem hnot
        apply hnot
        exact ⟨by omega, by omega, by omega⟩
      rw [h2.supp _ _ hnot2, mul_zero]
    · rfl
  sum_one := by
    unfold conv2D
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ box2D A₁ K₁,
        (∑ q ∈ box2D (A₁ + A₂) (K₁ + K₂),
          if p.1 ≤ q.1 then P₁ p.1 p.2 * P₂ (q.1 - p.1) (q.2 - p.2) else 0) = P₁ p.1 p.2 := by
      intro p hp
      have hp1 : p.1 ≤ A₁ ∧ -(K₁ : ℤ) ≤ p.2 ∧ p.2 ≤ (K₁ : ℤ) := by
        simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
        omega
      let f : ℕ × ℤ → ℕ × ℤ := fun r => (p.1 + r.1, p.2 + r.2)
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ h
        have h1 : p.1 + r₁.1 = p.1 + r₂.1 := congrArg Prod.fst h
        have h2 : p.2 + r₁.2 = p.2 + r₂.2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hsub : (box2D A₂ K₂).image f ⊆ box2D (A₁ + A₂) (K₁ + K₂) := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
        simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hr ⊢
        dsimp only [f]
        exact ⟨by omega, by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
        have hcongr : ∀ r ∈ box2D A₂ K₂,
            (if p.1 ≤ (f r).1 then P₁ p.1 p.2 * P₂ ((f r).1 - p.1) ((f r).2 - p.2) else 0) =
            P₁ p.1 p.2 * P₂ r.1 r.2 := by
          intro r _
          simp only [f, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, add_sub_cancel_left]
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, h2.sum_one, mul_one]
      · intro q _ hq_not
        split_ifs with hle
        · have hnot2 : (q.1 - p.1, q.2 - p.2) ∉ box2D A₂ K₂ := by
            intro hmem
            apply hq_not
            refine Finset.mem_image.mpr ⟨(q.1 - p.1, q.2 - p.2), hmem, ?_⟩
            dsimp only [f]
            exact Prod.ext (by omega) (by omega)
          rw [h2.supp _ _ hnot2, mul_zero]
        · rfl
    rw [Finset.sum_congr rfl hinner, h1.sum_one]

lemma mul_right_add_div {a s b : ℕ} (hb : b < s) : (a * s + b) / s = a := by
  rw [mul_comm a s, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero]

lemma mul_right_add_mod {a s b : ℕ} (hb : b < s) : (a * s + b) % s = b := by
  rw [mul_comm a s, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Sum of all base-`base86` digits in `w`'s packed range. -/
def sumDigits2D (w : Win2D) : ℕ :=
  ∑ j ∈ Finset.range (w.aLen * w.stride), digit base86 w.val j

lemma sumDigits2D_eq_box (w : Win2D) (hw : Valid2D w) :
    sumDigits2D w = ∑ da ∈ Finset.range w.aLen, ∑ dk ∈ Finset.range w.kLen,
      digit base86 w.val (da * w.stride + dk) := by
  unfold sumDigits2D
  have hpart : ∀ j ∈ Finset.range (w.aLen * w.stride),
      digit base86 w.val j =
      if j % w.stride < w.kLen then digit base86 w.val j else 0 := by
    intro j hj
    split_ifs with hlt
    · rfl
    · exact hw.2.2.2 j (fun h => hlt h.2)
  rw [Finset.sum_congr rfl hpart]
  -- Bijection `(da, dk) ↦ da * stride + dk` on `range aLen × range stride`
  have hbij : ∑ j ∈ Finset.range (w.aLen * w.stride),
      (if j % w.stride < w.kLen then digit base86 w.val j else 0) =
      ∑ p ∈ Finset.range w.aLen ×ˢ Finset.range w.stride,
        if p.2 < w.kLen then digit base86 w.val (p.1 * w.stride + p.2) else 0 := by
    refine Finset.sum_nbij' (fun j => (j / w.stride, j % w.stride))
      (fun p => p.1 * w.stride + p.2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_product, Finset.mem_range] at hj ⊢
      exact ⟨(Nat.div_lt_iff_lt_mul hw.1).mpr hj, Nat.mod_lt j hw.1⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      nlinarith
    · intro j _
      have := Nat.div_add_mod j w.stride; rw [mul_comm] at this; exact this
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      ext
      · exact mul_right_add_div hp.2
      · exact mul_right_add_mod hp.2
    · intro j _
      have heq : j / w.stride * w.stride + j % w.stride = j := by
        have := Nat.div_add_mod j w.stride; rw [mul_comm] at this; exact this
      rw [heq]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun da _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext dk
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h; exact lt_of_lt_of_le h hw.2.1

lemma sumDigits2D_eq_mod {w : Win2D} (hw : Valid2D w) (hsmall : sumDigits2D w < base86 - 1) :
    w.val % (base86 - 1) = sumDigits2D w :=
  (sum_digits_eq_mod (by decide) hw.2.2.1 hsmall).symm

/-- Helper: `digit base86 (boxMask86 s aLen kLen * c) j` for `c < base86`. -/
lemma digit_boxMask86_mul {s aLen kLen c : ℕ} (hs : 0 < s) (hks : kLen ≤ s) (hc : c < base86) (j : ℕ) :
    digit base86 (boxMask86 s aLen kLen * c) j =
      if j / s < aLen ∧ j % s < kLen then c else 0 := by
  have hnc : ∀ k, conv base86 (boxMask86 s aLen kLen) c k < base86 := by
    intro k
    unfold conv
    have h0 : ∀ i ∈ Finset.range (k + 1),
        digit base86 (boxMask86 s aLen kLen) i * digit base86 c (k - i) =
        if i = k then digit base86 (boxMask86 s aLen kLen) k * c else 0 := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp [digit, Nat.mod_eq_of_lt hc]
      · have hpos : 0 < k - i := by have := Finset.mem_range.mp hi; omega
        have hzero : digit base86 c (k - i) = 0 := by
          unfold digit
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow hpos.ne' base86)), Nat.zero_mod]
        simp [hik, hzero]
    rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
    simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
    rw [boxMask86_digit hs hks]
    split_ifs <;> omega
  rw [conv_digit (by decide) hnc]
  unfold conv
  have h0 : ∀ i ∈ Finset.range (j + 1),
      digit base86 (boxMask86 s aLen kLen) i * digit base86 c (j - i) =
      if i = j then digit base86 (boxMask86 s aLen kLen) j * c else 0 := by
    intro i hi
    by_cases hij : i = j
    · subst hij; simp [digit, Nat.mod_eq_of_lt hc]
    · have hpos : 0 < j - i := by have := Finset.mem_range.mp hi; omega
      have hzero : digit base86 c (j - i) = 0 := by
        unfold digit
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow hpos.ne' base86)), Nat.zero_mod]
      simp [hij, hzero]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
  simp only [Finset.mem_range, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
  rw [boxMask86_digit hs hks]
  split_ifs <;> simp

/-- Bit-level lemma for `((x >>> 40) &&& (boxMask86 s aLen kLen * (unit46 - 1)))`. -/
lemma digit_rshift40_mask46 {x s aLen kLen : ℕ} (hs : 0 < s) (hks : kLen ≤ s) (j : ℕ) :
    digit base86 ((x >>> 40) &&& (boxMask86 s aLen kLen * (unit46 - 1))) j =
      if j / s < aLen ∧ j % s < kLen then digit base86 x j / unit40 else 0 := by
  rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
  have hmask := @digit_boxMask86_mul s aLen kLen (unit46 - 1) hs hks (by decide) j
  rw [show base86 = 2 ^ 86 from rfl] at hmask
  rw [hmask]
  split_ifs with hbox
  · rw [show unit46 - 1 = 2 ^ 46 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold digit unit40
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add,
      show 40 + 86 * j = 86 * j + 40 by omega,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 46 ≤ 86))]
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    set y := x / 2 ^ (86 * j)
    have hsplit : y % 2 ^ 86 = y % 2 ^ 40 + 2 ^ 40 * ((y / 2 ^ 40) % 2 ^ 46) := by
      have h1 := (Nat.div_add_mod y (2 ^ 40)).symm
      have h2 := (Nat.div_add_mod (y / 2 ^ 40) (2 ^ 46)).symm
      have h3 : y = (2 ^ 86) * (y / 2 ^ 40 / 2 ^ 46) + (y % 2 ^ 40 + 2 ^ 40 * ((y / 2 ^ 40) % 2 ^ 46)) := by
        have hpow : (2 : ℕ) ^ 86 = 2 ^ 40 * 2 ^ 46 := by decide
        rw [hpow]; linarith
      have hlt : y % 2 ^ 40 + 2 ^ 40 * ((y / 2 ^ 40) % 2 ^ 46) < 2 ^ 86 := by
        have ha := Nat.mod_lt y (by positivity : 0 < 2 ^ 40)
        have hb := Nat.mod_lt (y / 2 ^ 40) (by positivity : 0 < 2 ^ 46)
        have hpow : (2 : ℕ) ^ 86 = 2 ^ 40 * 2 ^ 46 := by decide
        rw [hpow]; nlinarith
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hsplit, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 40),
      Nat.div_eq_of_lt (Nat.mod_lt y (by positivity : 0 < 2 ^ 40)), zero_add]
  · simp

/-- `repack2D` preserves `Valid2D`, `cell2D`, and `sumDigits2D`. -/
lemma repack2D_digit {w : Win2D} (_hw : Valid2D w) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen ≤ newStride) (j : ℕ) :
    digit base86 (repack2D w newStride).val j =
      if j / newStride < w.aLen ∧ j % newStride < w.kLen then
        digit base86 w.val ((j / newStride) * w.stride + j % newStride)
      else 0 := by
  rw [repack2D_val_eq_sumUp _hw.2.1, sumUp_eq]
  set rowMask := (1 <<< (86 * w.kLen)) - 1
  set rowFn : ℕ → ℕ := fun da => (w.val >>> (86 * (da * w.stride))) &&& rowMask
  have hrow_lt : ∀ da, rowFn da < base86 ^ newStride := by
    intro da
    have h1 : rowFn da ≤ rowMask := by
      dsimp only [rowFn, rowMask]
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
    have h2 : rowMask < base86 ^ w.kLen := by
      dsimp only [rowMask, base86]
      rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
      exact Nat.sub_lt (by positivity) Nat.zero_lt_one
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hks))
  have hpoly : (∑ da ∈ Finset.range w.aLen, rowFn da <<< (86 * (da * newStride))) =
      poly (base86 ^ newStride) w.aLen rowFn := by
    rw [poly_eq_sum]
    refine Finset.sum_congr rfl fun da _ => ?_
    simp only [Nat.shiftLeft_eq, base86, ← pow_mul]
    congr 1; ring
  rw [hpoly]
  set q := j / newStride
  set r := j % newStride
  have hj_eq : j = q * newStride + r := by
    have := Nat.div_add_mod j newStride; rw [mul_comm] at this; exact this.symm
  have hr_lt : r < newStride := Nat.mod_lt j hs
  have hdig_eq : digit base86 (poly (base86 ^ newStride) w.aLen rowFn) j =
      digit base86 (digit (base86 ^ newStride) (poly (base86 ^ newStride) w.aLen rowFn) q) r := by
    unfold digit
    rw [hj_eq, pow_add, mul_comm q newStride, pow_mul, ← Nat.div_div_eq_div_mul]
    set X := poly (base86 ^ newStride) w.aLen rowFn / (base86 ^ newStride) ^ q
    have hdvd : base86 ^ r * base86 ∣ base86 ^ newStride := by
      rw [← pow_succ]; exact pow_dvd_pow base86 (by omega)
    rw [← Nat.mod_mul_right_div_self X (base86 ^ r) base86,
      ← Nat.mod_mul_right_div_self (X % base86 ^ newStride) (base86 ^ r) base86,
      Nat.mod_mod_of_dvd X hdvd]
  rw [hdig_eq, poly_digit (pow_pos (by decide) newStride) (fun da _ => hrow_lt da)]
  by_cases hq : q < w.aLen
  · simp only [hq, ↓reduceIte, true_and]
    dsimp only [rowFn, rowMask]
    rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
    have hmask : digit (2 ^ 86) ((1 <<< (86 * w.kLen)) - 1) r =
        if r < w.kLen then 2 ^ 86 - 1 else 0 := by
      have heq : (1 <<< (86 * w.kLen)) - 1 = poly (2 ^ 86) w.kLen (fun _ => 2 ^ 86 - 1) := by
        rw [poly_const (by decide), Nat.shiftLeft_eq, one_mul, pow_mul]
        exact (Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide : 2 ≤ 2 ^ 86) w.kLen)).symm
      rw [heq, poly_digit (by decide) (fun _ _ => by decide)]
    rw [hmask]
    split_ifs with hr
    · rw [Nat.and_two_pow_sub_one_eq_mod, digit_shiftRight_two_pow]
      unfold digit
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    · simp
  · simp [hq, digit]

lemma repack2D_valid {w : Win2D} (hw : Valid2D w) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen ≤ newStride) :
    Valid2D (repack2D w newStride) := by
  refine ⟨hs, hks, ?_, ?_⟩
  · rw [repack2D_val_eq_sumUp hw.2.1, sumUp_eq]
    change _ < base86 ^ (w.aLen * newStride)
    set rowMask := (1 <<< (86 * w.kLen)) - 1
    set rowFn : ℕ → ℕ := fun da => (w.val >>> (86 * (da * w.stride))) &&& rowMask
    have hrow_lt : ∀ da, rowFn da < base86 ^ newStride := by
      intro da
      have h1 : rowFn da ≤ rowMask := by
        dsimp only [rowFn, rowMask]
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
      have h2 : rowMask < base86 ^ w.kLen := by
        dsimp only [rowMask, base86]
        rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
        exact Nat.sub_lt (by positivity) Nat.zero_lt_one
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hks))
    have hpoly : (∑ da ∈ Finset.range w.aLen, rowFn da <<< (86 * (da * newStride))) =
        poly (base86 ^ newStride) w.aLen rowFn := by
      rw [poly_eq_sum]
      refine Finset.sum_congr rfl fun da _ => ?_
      simp only [Nat.shiftLeft_eq, base86, ← pow_mul]; congr 1; ring
    rw [hpoly, mul_comm w.aLen newStride, pow_mul]
    exact poly_lt (pow_pos (by decide) newStride) (fun da _ => hrow_lt da)
  · intro j hnot
    dsimp only [repack2D] at hnot
    rw [repack2D_digit hw hs hks]
    simp [hnot]

lemma repack2D_cell {w : Win2D} (hw : Valid2D w) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen ≤ newStride) (a : ℕ) (k : ℤ) :
    cell2D (repack2D w newStride) a k = cell2D w a k := by
  unfold cell2D
  by_cases h : w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧ w.k0 ≤ k ∧ k < w.k0 + (w.kLen : ℤ)
  · have hda : a - w.a0 < w.aLen := by omega
    have hdk : (k - w.k0).toNat < w.kLen := by omega
    have hdk_s : (k - w.k0).toNat < newStride := lt_of_lt_of_le hdk hks
    have hre : (repack2D w newStride).a0 = w.a0 ∧ (repack2D w newStride).aLen = w.aLen ∧
        (repack2D w newStride).k0 = w.k0 ∧ (repack2D w newStride).kLen = w.kLen ∧
        (repack2D w newStride).stride = newStride := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hre.1, hre.2.1, hre.2.2.1, hre.2.2.2.1, hre.2.2.2.2]
    simp only [h]
    rw [repack2D_digit hw hs hks, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
    simp [hda, hdk]
  · have hre : (repack2D w newStride).a0 = w.a0 ∧ (repack2D w newStride).aLen = w.aLen ∧
        (repack2D w newStride).k0 = w.k0 ∧ (repack2D w newStride).kLen = w.kLen := ⟨rfl, rfl, rfl, rfl⟩
    rw [hre.1, hre.2.1, hre.2.2.1, hre.2.2.2]
    simp [h]

lemma repack2D_sumDigits {w : Win2D} (hw : Valid2D w) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen ≤ newStride) :
    sumDigits2D (repack2D w newStride) = sumDigits2D w := by
  rw [sumDigits2D_eq_box _ (repack2D_valid hw hs hks), sumDigits2D_eq_box _ hw]
  refine Finset.sum_congr rfl fun da hda => Finset.sum_congr rfl fun dk hdk => ?_
  have hda' := Finset.mem_range.mp hda
  have hdk' := Finset.mem_range.mp hdk
  have hdk_s : dk < newStride := lt_of_lt_of_le hdk' hks
  have hre_s : (repack2D w newStride).stride = newStride := rfl
  rw [hre_s, repack2D_digit hw hs hks, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
  simp [hda', hdk']

/-! ### Soundness of `shear2D` -/

lemma digit_shiftLeft_two_pow (b x k j : ℕ) :
    digit (2 ^ b) (x <<< (b * k)) j = if k ≤ j then digit (2 ^ b) x (j - k) else 0 := by
  unfold digit
  rw [Nat.shiftLeft_eq]
  split_ifs with hk
  · have hpow : (2 ^ b) ^ j = 2 ^ (b * k) * (2 ^ b) ^ (j - k) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hk]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · push Not at hk
    have hpow : 2 ^ (b * k) = (2 ^ b) ^ j * 2 ^ (b * (k - j)) := by
      rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hk.le]
    have h2 : 1 ≤ k - j := by omega
    rw [hpow, ← mul_assoc, mul_comm x, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    have hdvd : 2 ^ b ∣ 2 ^ (b * (k - j)) := pow_dvd_pow 2 (by nlinarith)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd x)

/-- Column offset of row `da` inside `shear2D w ds newStride`. -/
def shearColOff (aLen : ℕ) (ds : ℤ) (da : ℕ) : ℕ :=
  if ds ≤ 0 then da * ds.natAbs else (aLen - 1 - da) * ds.natAbs

lemma shear2D_meta (w : Win2D) (ds : ℤ) (newStride : ℕ) :
    (shear2D w ds newStride).a0 = w.a0 ∧
    (shear2D w ds newStride).aLen = w.aLen ∧
    (shear2D w ds newStride).kLen = w.kLen + ds.natAbs * (w.aLen - 1) ∧
    (shear2D w ds newStride).stride = newStride ∧
    (shear2D w ds newStride).k0 =
      if ds ≤ 0 ∨ w.aLen ≤ 1 then w.k0 - ds * (w.a0 : ℤ)
      else w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ) := by
  unfold shear2D
  by_cases h1 : ds ≤ 0
  · simp [h1]
  · by_cases h2 : w.aLen ≤ 1
    · simp [h1, h2]
    · simp [h1, h2]

lemma shear2D_val_eq_poly {w : Win2D} (hw : Valid2D w) (ds : ℤ) {newStride : ℕ}
    (_hs : 0 < newStride) (_hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) :
    (shear2D w ds newStride).val =
      poly (base86 ^ newStride) w.aLen (fun da =>
        ((w.val >>> (86 * (da * w.stride))) &&& ((1 <<< (86 * w.kLen)) - 1)) <<<
          (86 * shearColOff w.aLen ds da)) := by
  set d := ds.natAbs
  set rowMask := (1 <<< (86 * w.kLen)) - 1
  set rowFn : ℕ → ℕ := fun da => (w.val >>> (86 * (da * w.stride))) &&& rowMask
  have hrow_lt : ∀ da, rowFn da < base86 ^ w.kLen := by
    intro da
    have h1 : rowFn da ≤ rowMask := by
      dsimp only [rowFn, rowMask]
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
    have h2 : rowMask < base86 ^ w.kLen := by
      dsimp only [rowMask, base86]
      rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
      exact Nat.sub_lt (by positivity) Nat.zero_lt_one
    exact lt_of_le_of_lt h1 h2
  have hsum_dc : ∀ effS,
      (if w.aLen ≤ 2 ^ 16 then repack2DDC w.stride effS rowMask 16 w.aLen w.val
       else repack2DGo w.val w.stride effS rowMask w.aLen 0) =
      ∑ da ∈ Finset.range w.aLen, rowFn da <<< (86 * (da * effS)) := by
    intro effS
    split_ifs with hle
    · rw [repack2DDC_eq_sumUp w.stride effS w.kLen hw.2.1 16 w.aLen w.val hle, sumUp_eq]
    · rw [repack2DGo_eq, Nat.zero_shiftLeft, zero_add, sumUp_eq]
  unfold shear2D
  by_cases h1 : ds ≤ 0
  · simp only [h1, ↓reduceIte]
    rw [hsum_dc (newStride + d), poly_eq_sum]
    refine Finset.sum_congr rfl fun da _ => ?_
    simp only [shearColOff, h1, ↓reduceIte, Nat.shiftLeft_eq, base86, ← pow_mul, ← pow_add, mul_assoc]
    congr 2; ring
  · by_cases h2 : w.aLen ≤ 1
    · simp only [h1, h2, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with ha0 | ha1
      · simp [ha0, poly, sumUp]
      · simp only [ha1, beq_self_eq_true, ↓reduceIte, poly_eq_sum, Finset.range_one,
          Finset.sum_singleton, pow_zero, mul_one, Nat.zero_mul, Nat.shiftRight_zero,
          shearColOff, h1, Nat.sub_self, Nat.mul_zero, Nat.shiftLeft_zero]
        rfl
    · simp only [h1, h2, ↓reduceIte]
      have hds_pos : 0 < ds := by omega
      have ha2 : 2 ≤ w.aLen := by omega
      have hd_lt : d < newStride := hds hds_pos ha2
      rw [hsum_dc (newStride - d), poly_eq_sum]
      simp only [Nat.shiftLeft_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun da hda => ?_
      have hda' : da < w.aLen := Finset.mem_range.mp hda
      simp only [shearColOff, h1, ↓reduceIte, base86, ← pow_mul, ← pow_add, mul_assoc]
      congr 2
      have hsub1 : da * (newStride - d) + (w.aLen - 1) * d = da * newStride + (w.aLen - 1 - da) * d := by
        zify [Nat.le_of_lt hd_lt, show da ≤ w.aLen - 1 by omega, show 1 ≤ w.aLen by omega]
        ring
      have hmul : 86 * (da * (newStride - d)) + 86 * ((w.aLen - 1) * d) =
          86 * ((w.aLen - 1 - da) * d) + 86 * (newStride * da) := by
        have := congrArg (86 * ·) hsub1; linarith
      exact hmul

lemma shear2D_digit {w : Win2D} (hw : Valid2D w) (ds : ℤ) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) (j : ℕ) :
    digit base86 (shear2D w ds newStride).val j =
      if j / newStride < w.aLen ∧
         shearColOff w.aLen ds (j / newStride) ≤ j % newStride ∧
         j % newStride < shearColOff w.aLen ds (j / newStride) + w.kLen then
        digit base86 w.val ((j / newStride) * w.stride + (j % newStride - shearColOff w.aLen ds (j / newStride)))
      else 0 := by
  set rowMask := (1 <<< (86 * w.kLen)) - 1
  set rowFn : ℕ → ℕ := fun da =>
    ((w.val >>> (86 * (da * w.stride))) &&& rowMask) <<< (86 * shearColOff w.aLen ds da)
  have hrow_lt : ∀ da < w.aLen, rowFn da < base86 ^ newStride := by
    intro da hda
    have h1 : (w.val >>> (86 * (da * w.stride))) &&& rowMask < base86 ^ w.kLen := by
      have hm1 : (w.val >>> (86 * (da * w.stride))) &&& rowMask ≤ rowMask := by
        dsimp only [rowMask]
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
      have hm2 : rowMask < base86 ^ w.kLen := by
        dsimp only [rowMask, base86]
        rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
        exact Nat.sub_lt (by positivity) Nat.zero_lt_one
      exact lt_of_le_of_lt hm1 hm2
    have hoff_le : shearColOff w.aLen ds da ≤ ds.natAbs * (w.aLen - 1) := by
      unfold shearColOff
      split_ifs
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    dsimp only [rowFn]
    rw [Nat.shiftLeft_eq, show 2 ^ (86 * shearColOff w.aLen ds da) = base86 ^ shearColOff w.aLen ds da by
      simp [base86, pow_mul]]
    calc ((w.val >>> (86 * (da * w.stride))) &&& rowMask) * base86 ^ shearColOff w.aLen ds da
        < base86 ^ w.kLen * base86 ^ shearColOff w.aLen ds da :=
          Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
      _ = base86 ^ (w.kLen + shearColOff w.aLen ds da) := (pow_add _ _ _).symm
      _ ≤ base86 ^ newStride := Nat.pow_le_pow_right (by decide) (by omega)
  rw [shear2D_val_eq_poly hw ds hs hks hds]
  set q := j / newStride
  set r := j % newStride
  have hj_eq : j = q * newStride + r := (Nat.div_add_mod' j newStride).symm
  have hr_lt : r < newStride := Nat.mod_lt j hs
  have hdig_eq : digit base86 (poly (base86 ^ newStride) w.aLen rowFn) j =
      digit base86 (digit (base86 ^ newStride) (poly (base86 ^ newStride) w.aLen rowFn) q) r := by
    unfold digit
    rw [hj_eq, pow_add, mul_comm q newStride, pow_mul, ← Nat.div_div_eq_div_mul]
    set X := poly (base86 ^ newStride) w.aLen rowFn / (base86 ^ newStride) ^ q
    have hdvd : base86 ^ r * base86 ∣ base86 ^ newStride := by
      rw [← pow_succ]; exact pow_dvd_pow base86 (by omega)
    rw [← Nat.mod_mul_right_div_self X (base86 ^ r) base86,
      ← Nat.mod_mul_right_div_self (X % base86 ^ newStride) (base86 ^ r) base86,
      Nat.mod_mod_of_dvd X hdvd]
  rw [hdig_eq, poly_digit (pow_pos (by decide) newStride) hrow_lt]
  by_cases hq : q < w.aLen
  · simp only [hq, ↓reduceIte, true_and]
    dsimp only [rowFn, rowMask]
    rw [show base86 = 2 ^ 86 from rfl, digit_shiftLeft_two_pow]
    by_cases hlo : shearColOff w.aLen ds q ≤ r
    · simp only [hlo, ↓reduceIte, true_and]
      rw [digit_and_two_pow]
      have hmask : digit (2 ^ 86) ((1 <<< (86 * w.kLen)) - 1) (r - shearColOff w.aLen ds q) =
          if r - shearColOff w.aLen ds q < w.kLen then 2 ^ 86 - 1 else 0 := by
        have heq : (1 <<< (86 * w.kLen)) - 1 = poly (2 ^ 86) w.kLen (fun _ => 2 ^ 86 - 1) := by
          rw [poly_const (by decide), Nat.shiftLeft_eq, one_mul, pow_mul]
          exact (Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide : 2 ≤ 2 ^ 86) w.kLen)).symm
        rw [heq, poly_digit (by decide) (fun _ _ => by decide)]
      rw [hmask]
      have hiff : r - shearColOff w.aLen ds q < w.kLen ↔ r < shearColOff w.aLen ds q + w.kLen := by omega
      simp only [hiff]
      split_ifs with hhi
      · rw [Nat.and_two_pow_sub_one_eq_mod, digit_shiftRight_two_pow]
        unfold digit
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      · simp
    · simp [hlo]
  · simp [hq, digit]

lemma shear2D_valid {w : Win2D} (hw : Valid2D w) (ds : ℤ) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) :
    Valid2D (shear2D w ds newStride) := by
  obtain ⟨_, haLen, hkLen, hstr, _⟩ := shear2D_meta w ds newStride
  refine ⟨by rw [hstr]; exact hs, by rw [hkLen, hstr]; exact hks, ?_, ?_⟩
  · rw [haLen, hstr, shear2D_val_eq_poly hw ds hs hks hds, mul_comm w.aLen newStride, pow_mul]
    refine poly_lt (pow_pos (by decide) newStride) fun da hda => ?_
    set rowMask := (1 <<< (86 * w.kLen)) - 1
    have h1 : (w.val >>> (86 * (da * w.stride))) &&& rowMask < base86 ^ w.kLen := by
      have hm1 : (w.val >>> (86 * (da * w.stride))) &&& rowMask ≤ rowMask := by
        dsimp only [rowMask]
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.le_pred_of_lt (Nat.mod_lt _ (by positivity))
      have hm2 : rowMask < base86 ^ w.kLen := by
        dsimp only [rowMask, base86]
        rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
        exact Nat.sub_lt (by positivity) Nat.zero_lt_one
      exact lt_of_le_of_lt hm1 hm2
    have hoff_le : shearColOff w.aLen ds da ≤ ds.natAbs * (w.aLen - 1) := by
      unfold shearColOff
      split_ifs
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.shiftLeft_eq, show 2 ^ (86 * shearColOff w.aLen ds da) = base86 ^ shearColOff w.aLen ds da by
      simp [base86, pow_mul]]
    calc ((w.val >>> (86 * (da * w.stride))) &&& rowMask) * base86 ^ shearColOff w.aLen ds da
        < base86 ^ w.kLen * base86 ^ shearColOff w.aLen ds da :=
          Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
      _ = base86 ^ (w.kLen + shearColOff w.aLen ds da) := (pow_add _ _ _).symm
      _ ≤ base86 ^ newStride := Nat.pow_le_pow_right (by decide) (by omega)
  · intro j hnot
    rw [hstr, haLen, hkLen] at hnot
    rw [shear2D_digit hw ds hs hks hds]
    split_ifs with hc
    · exfalso; apply hnot
      have hq : j / newStride < w.aLen := hc.1
      have hoff_le : shearColOff w.aLen ds (j / newStride) ≤ ds.natAbs * (w.aLen - 1) := by
        unfold shearColOff
        split_ifs
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        · rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hrem : j % newStride < w.kLen + ds.natAbs * (w.aLen - 1) :=
        lt_of_lt_of_le hc.2.2 (by rw [add_comm]; exact Nat.add_le_add_left hoff_le w.kLen)
      exact ⟨hc.1, hrem⟩
    · rfl

lemma shear2D_cell {w : Win2D} (hw : Valid2D w) (ds : ℤ) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) (a : ℕ) (k : ℤ) :
    cell2D (shear2D w ds newStride) a k = cell2D w a (k + ds * (a : ℤ)) := by
  obtain ⟨ha0, haLen, hkLen, hstr, hk0⟩ := shear2D_meta w ds newStride
  unfold cell2D
  rw [ha0, haLen, hkLen, hstr, hk0]
  have hk0_off : ∀ da < w.aLen,
      (if ds ≤ 0 ∨ w.aLen ≤ 1 then w.k0 - ds * (w.a0 : ℤ)
       else w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ)) +
      (shearColOff w.aLen ds da : ℤ) = w.k0 - ds * ((w.a0 + da : ℕ) : ℤ) := by
    intro da hda
    unfold shearColOff
    by_cases h1 : ds ≤ 0
    · simp only [h1, true_or, ↓reduceIte]
      push_cast; rw [abs_of_nonpos h1]; ring
    · by_cases h2 : w.aLen ≤ 1
      · have hda0 : da = 0 := by omega
        subst hda0
        simp only [h1, h2, or_true, ↓reduceIte, Nat.sub_zero]
        have hlen1 : w.aLen = 1 := by omega
        simp [hlen1]
      · simp only [h1, h2, or_self, ↓reduceIte]
        have hsub : ((w.aLen - 1 - da : ℕ) : ℤ) = (w.aLen : ℤ) - 1 - (da : ℤ) := by omega
        have ha_sub : ((w.a0 + w.aLen - 1 : ℕ) : ℤ) = (w.a0 : ℤ) + (w.aLen : ℤ) - 1 := by omega
        push_cast; rw [abs_of_pos (by omega : 0 < ds), hsub, ha_sub]; ring
  by_cases ha : w.a0 ≤ a ∧ a < w.a0 + w.aLen
  · set da := a - w.a0
    have hda : da < w.aLen := by omega
    have ha_eq : w.a0 + da = a := by omega
    have hoff_eq := hk0_off da hda
    rw [ha_eq] at hoff_eq
    have hoff_le : shearColOff w.aLen ds da ≤ ds.natAbs * (w.aLen - 1) := by
      unfold shearColOff
      split_ifs
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    set k0New := if ds ≤ 0 ∨ w.aLen ≤ 1 then w.k0 - ds * (w.a0 : ℤ)
      else w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ)
    by_cases hk : k0New ≤ k ∧ k < k0New + ((w.kLen + ds.natAbs * (w.aLen - 1) : ℕ) : ℤ)
    · have hcond1 : w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧ k0New ≤ k ∧
          k < k0New + ((w.kLen + ds.natAbs * (w.aLen - 1) : ℕ) : ℤ) := ⟨ha.1, ha.2, hk.1, hk.2⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond1 hn)]
      set dk := (k - k0New).toNat
      have hdk_s : dk < newStride := by omega
      rw [shear2D_digit hw ds hs hks hds, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
      by_cases hk_in : w.k0 ≤ k + ds * (a : ℤ) ∧ k + ds * (a : ℤ) < w.k0 + (w.kLen : ℤ)
      · have hcond2 : w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧
            w.k0 ≤ k + ds * (a : ℤ) ∧ k + ds * (a : ℤ) < w.k0 + (w.kLen : ℤ) := ⟨ha.1, ha.2, hk_in.1, hk_in.2⟩
        have hcond3 : da < w.aLen ∧ shearColOff w.aLen ds da ≤ dk ∧
            dk < shearColOff w.aLen ds da + w.kLen := ⟨hda, by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond2 hn), ite_eq_left_iff.mpr (fun hn => absurd hcond3 hn)]
        congr 2; omega
      · have hcond2 : ¬(w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧
            w.k0 ≤ k + ds * (a : ℤ) ∧ k + ds * (a : ℤ) < w.k0 + (w.kLen : ℤ)) := fun h => hk_in ⟨h.2.2.1, h.2.2.2⟩
        have hcond3 : ¬(da < w.aLen ∧ shearColOff w.aLen ds da ≤ dk ∧
            dk < shearColOff w.aLen ds da + w.kLen) := by intro h; apply hk_in; omega
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond2), ite_eq_right_iff.mpr (fun hp => absurd hp hcond3)]
    · have hcond1 : ¬(w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧ k0New ≤ k ∧
          k < k0New + ((w.kLen + ds.natAbs * (w.aLen - 1) : ℕ) : ℤ)) := fun h => hk ⟨h.2.2.1, h.2.2.2⟩
      have hcond2 : ¬(w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧
          w.k0 ≤ k + ds * (a : ℤ) ∧ k + ds * (a : ℤ) < w.k0 + (w.kLen : ℤ)) := by
        intro h; apply hk; omega
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond1), ite_eq_right_iff.mpr (fun hp => absurd hp hcond2)]
  · have hcond1 : ¬(w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧
        (if ds ≤ 0 ∨ w.aLen ≤ 1 then w.k0 - ds * (w.a0 : ℤ)
         else w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ)) ≤ k ∧
        k < (if ds ≤ 0 ∨ w.aLen ≤ 1 then w.k0 - ds * (w.a0 : ℤ)
             else w.k0 - ds * ((w.a0 + w.aLen - 1 : ℕ) : ℤ)) +
            ((w.kLen + ds.natAbs * (w.aLen - 1) : ℕ) : ℤ)) := fun h => ha ⟨h.1, h.2.1⟩
    have hcond2 : ¬(w.a0 ≤ a ∧ a < w.a0 + w.aLen ∧
        w.k0 ≤ k + ds * (a : ℤ) ∧ k + ds * (a : ℤ) < w.k0 + (w.kLen : ℤ)) := fun h => ha ⟨h.1, h.2.1⟩
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond1), ite_eq_right_iff.mpr (fun hp => absurd hp hcond2)]

lemma shear2D_sumDigits {w : Win2D} (hw : Valid2D w) (ds : ℤ) {newStride : ℕ}
    (hs : 0 < newStride) (hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) :
    sumDigits2D (shear2D w ds newStride) = sumDigits2D w := by
  obtain ⟨_, haLen, hkLen, hstr, _⟩ := shear2D_meta w ds newStride
  rw [sumDigits2D_eq_box _ (shear2D_valid hw ds hs hks hds), sumDigits2D_eq_box _ hw, haLen, hkLen, hstr]
  refine Finset.sum_congr rfl fun da hda => ?_
  have hda' := Finset.mem_range.mp hda
  have hoff_le : shearColOff w.aLen ds da ≤ ds.natAbs * (w.aLen - 1) := by
    unfold shearColOff
    split_ifs
    · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    · rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  let f : ℕ → ℕ := fun dk => shearColOff w.aLen ds da + dk
  have hsub : (Finset.range w.kLen).image f ⊆ Finset.range (w.kLen + ds.natAbs * (w.aLen - 1)) := by
    intro dk hdk
    obtain ⟨dk', hdk', rfl⟩ := Finset.mem_image.mp hdk
    simp only [Finset.mem_range, f] at hdk' ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => by dsimp [f] at h; omega)]
    refine Finset.sum_congr rfl fun dk hdk => ?_
    have hdk' := Finset.mem_range.mp hdk
    have hdk_s : f dk < newStride := by dsimp [f]; omega
    rw [shear2D_digit hw ds hs hks hds, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
    have hc : da < w.aLen ∧ shearColOff w.aLen ds da ≤ f dk ∧
        f dk < shearColOff w.aLen ds da + w.kLen := ⟨hda', by dsimp [f]; omega, by dsimp [f]; omega⟩
    rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
    simp only [f, Nat.add_sub_cancel_left]
  · intro dk hdk hnot
    have hdk' := Finset.mem_range.mp hdk
    have hdk_s : dk < newStride := lt_of_lt_of_le hdk' hks
    rw [shear2D_digit hw ds hs hks hds, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
    have hnc : ¬(da < w.aLen ∧ shearColOff w.aLen ds da ≤ dk ∧
        dk < shearColOff w.aLen ds da + w.kLen) := by
      intro hc; apply hnot
      exact Finset.mem_image.mpr ⟨dk - shearColOff w.aLen ds da,
        Finset.mem_range.mpr (by omega), by dsimp [f]; omega⟩
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hnc)]

/-- `extractRow2D` matches `cell2D` on row `targetA`. -/
lemma extractRow2D_digit {w : Win2D} (_hw : Valid2D w) (targetA dk : ℕ) :
    digit base86 (extractRow2D w targetA) dk =
      if dk < w.kLen then cell2D w targetA (w.k0 + (dk : ℤ)) else 0 := by
  unfold extractRow2D cell2D
  by_cases ha : w.a0 ≤ targetA ∧ targetA < w.a0 + w.aLen
  · have hcond : (targetA < w.a0 || w.a0 + w.aLen ≤ targetA) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
    have hmask : digit (2 ^ 86) ((1 <<< (86 * w.kLen)) - 1) dk =
        if dk < w.kLen then 2 ^ 86 - 1 else 0 := by
      have heq : (1 <<< (86 * w.kLen)) - 1 = poly (2 ^ 86) w.kLen (fun _ => 2 ^ 86 - 1) := by
        rw [poly_const (by decide), Nat.shiftLeft_eq, one_mul, pow_mul]
        exact (Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide : 2 ≤ 2 ^ 86) w.kLen)).symm
      rw [heq, poly_digit (by decide) (fun _ _ => by decide)]
    rw [hmask]
    by_cases hdk : dk < w.kLen
    · have hcond2 : w.a0 ≤ targetA ∧ targetA < w.a0 + w.aLen ∧ w.k0 ≤ w.k0 + (dk : ℤ) ∧
          w.k0 + (dk : ℤ) < w.k0 + (w.kLen : ℤ) := ⟨ha.1, ha.2, by omega, by omega⟩
      simp only [hdk, hcond2, ↓reduceIte, add_sub_cancel_left, Int.toNat_natCast]
      rw [Nat.and_two_pow_sub_one_eq_mod, digit_shiftRight_two_pow]
      unfold digit
      simp only [true_and, ↓reduceIte]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
    · simp [hdk]
  · have hcond : (targetA < w.a0 || w.a0 + w.aLen ≤ targetA) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [hcond, ↓reduceIte, digit, Nat.zero_div, Nat.zero_mod]
    split_ifs with hdk h2
    · exact absurd ⟨h2.1, h2.2.1⟩ ha
    · rfl
    · rfl

/-- Exact 2D convolution digit identity when `a.stride = b.stride = s` and `a.kLen + b.kLen ≤ s + 1`. -/
lemma conv2D_digit_eq {a b : Win2D} (ha : Valid2D a) (hb : Valid2D b)
    (hs_eq : a.stride = b.stride) (hnowrap : a.kLen + b.kLen ≤ a.stride + 1)
    (hnc : ∀ j, conv base86 a.val b.val j < base86) (da dk : ℕ) (hdk : dk < a.stride) :
    digit base86 (a.val * b.val) (da * a.stride + dk) =
      ∑ da₁ ∈ Finset.range (da + 1), ∑ dk₁ ∈ Finset.range (dk + 1),
        (if da₁ < a.aLen ∧ dk₁ < a.kLen then digit base86 a.val (da₁ * a.stride + dk₁) else 0) *
        (if da - da₁ < b.aLen ∧ dk - dk₁ < b.kLen then
          digit base86 b.val ((da - da₁) * b.stride + (dk - dk₁)) else 0) := by
  set s := a.stride
  have hs : 0 < s := ha.1
  rw [conv_digit (by decide) hnc]
  unfold conv
  -- Filter to `i` where both digits can be nonzero: `i / s ≤ da` and `i % s ≤ dk`
  let f : ℕ × ℕ → ℕ := fun p => p.1 * s + p.2
  have hf_inj : Set.InjOn f ↑(Finset.range (da + 1) ×ˢ Finset.range (dk + 1)) := by
    intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.2 < s := lt_of_le_of_lt (Nat.le_of_lt_succ hp₁.2) hdk
    have h2 : p₂.2 < s := lt_of_le_of_lt (Nat.le_of_lt_succ hp₂.2) hdk
    have hdiv : p₁.1 = p₂.1 := by
      have := congrArg (· / s) h
      simpa [f, mul_right_add_div h1, mul_right_add_div h2] using this
    have hmod : p₁.2 = p₂.2 := by
      have := congrArg (· % s) h
      simpa [f, mul_right_add_mod h1, mul_right_add_mod h2] using this
    exact Prod.ext hdiv hmod
  have hsub : (Finset.range (da + 1) ×ˢ Finset.range (dk + 1)).image f ⊆
      Finset.range (da * s + dk + 1) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    dsimp only [f]
    nlinarith
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hf_inj, Finset.sum_product]
    refine Finset.sum_congr rfl fun da₁ hda₁ => Finset.sum_congr rfl fun dk₁ hdk₁ => ?_
    have hda₁' : da₁ ≤ da := Nat.le_of_lt_succ (Finset.mem_range.mp hda₁)
    have hdk₁' : dk₁ ≤ dk := Nat.le_of_lt_succ (Finset.mem_range.mp hdk₁)
    have hsub_eq : da * s + dk - (da₁ * s + dk₁) = (da - da₁) * s + (dk - dk₁) := by
      have h1 : da₁ * s ≤ da * s := Nat.mul_le_mul_right s hda₁'
      rw [Nat.sub_mul]
      omega
    dsimp only [f]
    rw [hsub_eq, ← hs_eq]
    have hdk₁_s : dk₁ < s := lt_of_le_of_lt hdk₁' hdk
    have hdk₂_s : dk - dk₁ < s := lt_of_le_of_lt (Nat.sub_le dk dk₁) hdk
    split_ifs with h1 h2 h2
    · rfl
    · have hb0 : digit base86 b.val ((da - da₁) * s + (dk - dk₁)) = 0 := by
        apply hb.2.2.2
        rw [← hs_eq, mul_right_add_div hdk₂_s, mul_right_add_mod hdk₂_s]
        exact h2
      rw [hb0, mul_zero]
    · have ha0 : digit base86 a.val (da₁ * s + dk₁) = 0 := by
        apply ha.2.2.2
        rw [mul_right_add_div hdk₁_s, mul_right_add_mod hdk₁_s]
        exact h1
      simp [ha0]
    · have ha0 : digit base86 a.val (da₁ * s + dk₁) = 0 := by
        apply ha.2.2.2
        rw [mul_right_add_div hdk₁_s, mul_right_add_mod hdk₁_s]
        exact h1
      simp [ha0]
  · intro i hi hnot
    have hi_le : i ≤ da * s + dk := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h1 : i / s < a.aLen ∧ i % s < a.kLen
    · -- Since `i` is not in the image, either `i / s > da` or `i % s > dk`.
      have hmod_gt : dk < i % s := by
        by_contra hle
        push Not at hle
        have hdiv_le : i / s ≤ da := by
          by_contra hgt
          have h1' : da + 1 ≤ i / s := by omega
          have h2' : (i / s) * s + i % s = i := by
            have := Nat.div_add_mod i s; rw [mul_comm] at this; exact this
          have h3' : (da + 1) * s ≤ (i / s) * s := Nat.mul_le_mul_right s h1'
          rw [Nat.add_mul, one_mul] at h3'
          omega
        apply hnot
        refine Finset.mem_image.mpr ⟨(i / s, i % s), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]; omega
        · dsimp only [f]; have := Nat.div_add_mod i s; rw [mul_comm] at this; exact this
      -- Then `(da * s + dk - i) % s = s + dk - i % s ≥ b.kLen`, so `digit b = 0`!
      have hb0 : digit base86 b.val (da * s + dk - i) = 0 := by
        apply hb.2.2.2
        rw [← hs_eq]
        intro h2
        have hi_eq : i = (i / s) * s + i % s := by
          have := Nat.div_add_mod i s; rw [mul_comm] at this; exact this.symm
        have hdiv_lt : i / s < da := by nlinarith
        have hrem : (da * s + dk - i) % s = s + dk - i % s := by
          have hsub : da * s + dk - i = (da - i / s - 1) * s + (s + dk - i % s) := by
            have h1' : i / s + 1 ≤ da := hdiv_lt
            have h2' : i % s < s := Nat.mod_lt i hs
            have hmul : (da - i / s - 1) * s + s + (i / s) * s = da * s := by
              calc (da - i / s - 1) * s + s + (i / s) * s
                  = (da - i / s - 1 + 1 + i / s) * s := by ring
                _ = da * s := by congr 1; omega
            omega
          rw [hsub, mul_right_add_mod (by omega)]
        rw [hrem] at h2
        omega
      rw [hb0, mul_zero]
    · rw [ha.2.2.2 i h1, zero_mul]

/-- Lower-bound invariant for a 2D packed window `w` against distribution `P`. -/
def Lower2D (P : ℕ → ℤ → ℝ) (w : Win2D) : Prop :=
  Valid2D w ∧ ∀ a k, (cell2D w a k : ℝ) ≤ (unit40 : ℝ) * P a k

lemma Lower2D.sumDigits_le {P : ℕ → ℤ → ℝ} {A K : ℕ} (hP : Dist2D P A K)
    {w : Win2D} (hw : Lower2D P w) :
    sumDigits2D w ≤ unit40 := by
  have hreal : (sumDigits2D w : ℝ) ≤ (unit40 : ℝ) := by
    rw [sumDigits2D_eq_box w hw.1]
    push_cast
    calc ∑ da ∈ Finset.range w.aLen, (∑ dk ∈ Finset.range w.kLen, (digit base86 w.val (da * w.stride + dk) : ℝ))
        = ∑ p ∈ Finset.range w.aLen ×ˢ Finset.range w.kLen,
            (cell2D w (w.a0 + p.1) (w.k0 + (p.2 : ℤ)) : ℝ) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun da hda => Finset.sum_congr rfl fun dk hdk => ?_
          have hda' := Finset.mem_range.mp hda
          have hdk' := Finset.mem_range.mp hdk
          unfold cell2D
          have hc : w.a0 ≤ w.a0 + da ∧ w.a0 + da < w.a0 + w.aLen ∧
              w.k0 ≤ w.k0 + (dk : ℤ) ∧ w.k0 + (dk : ℤ) < w.k0 + (w.kLen : ℤ) := by omega
          simp only [hc, Nat.add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast]
          rfl
      _ ≤ ∑ p ∈ Finset.range w.aLen ×ˢ Finset.range w.kLen,
            (unit40 : ℝ) * P (w.a0 + p.1) (w.k0 + (p.2 : ℤ)) :=
          Finset.sum_le_sum fun p _ => hw.2 _ _
      _ = (unit40 : ℝ) * ∑ p ∈ Finset.range w.aLen ×ˢ Finset.range w.kLen,
            P (w.a0 + p.1) (w.k0 + (p.2 : ℤ)) := by rw [← Finset.mul_sum]
      _ ≤ (unit40 : ℝ) * 1 := by
          gcongr
          let g : ℕ × ℕ → ℕ × ℤ := fun p => (w.a0 + p.1, w.k0 + (p.2 : ℤ))
          have hg_inj : Function.Injective g := by
            intro p₁ p₂ h
            have h1 : w.a0 + p₁.1 = w.a0 + p₂.1 := congrArg Prod.fst h
            have h2 : w.k0 + (p₁.2 : ℤ) = w.k0 + (p₂.2 : ℤ) := congrArg Prod.snd h
            exact Prod.ext (by omega) (by omega)
          rw [← Finset.sum_image (f := fun q : ℕ × ℤ => P q.1 q.2) (fun x _ y _ h => hg_inj h)]
          rw [← hP.sum_one]
          have hsub : ((Finset.range w.aLen ×ˢ Finset.range w.kLen).image g) ∩ box2D A K ⊆ box2D A K :=
            Finset.inter_subset_right
          calc ∑ q ∈ (Finset.range w.aLen ×ˢ Finset.range w.kLen).image g, P q.1 q.2
              = ∑ q ∈ ((Finset.range w.aLen ×ˢ Finset.range w.kLen).image g) ∩ box2D A K, P q.1 q.2 := by
                symm
                refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
                have hnotB : q ∉ box2D A K := fun hB => hnot (Finset.mem_inter.mpr ⟨hq, hB⟩)
                exact hP.supp q.1 q.2 hnotB
            _ ≤ ∑ q ∈ box2D A K, P q.1 q.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hP.nonneg q.1 q.2
      _ = (unit40 : ℝ) := mul_one _
  exact_mod_cast hreal

lemma Lower2D.repack {P : ℕ → ℤ → ℝ} {w : Win2D} (hw : Lower2D P w)
    {newStride : ℕ} (hs : 0 < newStride) (hks : w.kLen ≤ newStride) :
    Lower2D P (repack2D w newStride) :=
  ⟨repack2D_valid hw.1 hs hks, fun a k => by rw [repack2D_cell hw.1 hs hks]; exact hw.2 a k⟩

lemma Lower2D.shear {P : ℕ → ℤ → ℝ} {w : Win2D} (hw : Lower2D P w)
    (ds : ℤ) {newStride : ℕ} (hs : 0 < newStride)
    (hks : w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ w.aLen → ds.natAbs < newStride) :
    Lower2D (fun a k => P a (k + ds * (a : ℤ))) (shear2D w ds newStride) :=
  ⟨shear2D_valid hw.1 ds hs hks hds, fun a k => by
    rw [shear2D_cell hw.1 ds hs hks hds]; exact hw.2 a (k + ds * (a : ℤ))⟩

lemma conv_le_sumDigits_mul {a b : Win2D} (ha : Valid2D a) (hb : Valid2D b) (j : ℕ) :
    conv base86 a.val b.val j ≤ sumDigits2D a * sumDigits2D b := by
  unfold conv sumDigits2D
  rw [Finset.sum_mul_sum]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      digit base86 a.val i * digit base86 b.val (j - i) =
      if i < a.aLen * a.stride ∧ j - i < b.aLen * b.stride then
        digit base86 a.val i * digit base86 b.val (j - i)
      else 0 := by
    intro i _
    split_ifs with h
    · rfl
    · by_cases hi : i < a.aLen * a.stride
      · have hj : ¬(j - i < b.aLen * b.stride) := fun h2 => h ⟨hi, h2⟩
        have hb0 : digit base86 b.val (j - i) = 0 := by
          unfold digit
          have hlt : b.val < base86 ^ (j - i) :=
            lt_of_lt_of_le hb.2.2.1 (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
        rw [hb0, mul_zero]
      · have ha0 : digit base86 a.val i = 0 := by
          unfold digit
          have hlt : a.val < base86 ^ i :=
            lt_of_lt_of_le ha.2.2.1 (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
        rw [ha0, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  let f : ℕ → ℕ × ℕ := fun i => (i, j - i)
  have hsub : ((Finset.range (j + 1)).filter (fun i => i < a.aLen * a.stride ∧ j - i < b.aLen * b.stride)).image f ⊆
      Finset.range (a.aLen * a.stride) ×ˢ Finset.range (b.aLen * b.stride) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi ⊢
    exact hi.2
  have himg : ∑ p ∈ ((Finset.range (j + 1)).filter (fun i => i < a.aLen * a.stride ∧ j - i < b.aLen * b.stride)).image f,
      digit base86 a.val p.1 * digit base86 b.val p.2 =
      ∑ i ∈ (Finset.range (j + 1)).filter (fun i => i < a.aLen * a.stride ∧ j - i < b.aLen * b.stride),
        digit base86 a.val i * digit base86 b.val (j - i) :=
    Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)
  rw [← himg, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset hsub

theorem Lower2D.mulLo {P₁ P₂ : ℕ → ℤ → ℝ} {A₁ K₁ A₂ K₂ : ℕ}
    (hP₁ : Dist2D P₁ A₁ K₁) (hP₂ : Dist2D P₂ A₂ K₂)
    {a b : Win2D} (ha : Lower2D P₁ a) (hb : Lower2D P₂ b)
    (hs_eq : a.stride = b.stride) (hnowrap : a.kLen + b.kLen ≤ a.stride + 1)
    {aOff aLenNew kOff kLenNew : ℕ} (hkfit : kOff + kLenNew ≤ a.stride) :
    Lower2D (conv2D P₁ P₂ A₁ K₁) (mulLo2D a b aOff aLenNew kOff kLenNew) := by
  set s := a.stride
  have hs : 0 < s := ha.1.1
  have hks : kLenNew ≤ s := by omega
  have hnc : ∀ j, conv base86 a.val b.val j < base86 := fun j => by
    have h1 := conv_le_sumDigits_mul ha.1 hb.1 j
    have h2 := Nat.mul_le_mul (ha.sumDigits_le hP₁) (hb.sumDigits_le hP₂)
    exact lt_of_le_of_lt (h1.trans h2) (by decide : unit40 * unit40 < base86)
  refine ⟨?_, ?_⟩
  · -- `Valid2D (mulLo2D ...)`
    refine ⟨hs, hks, ?_, ?_⟩
    · unfold mulLo2D; dsimp only
      have hmask_lt : boxMask86 s aLenNew kLenNew * (unit46 - 1) < base86 ^ (aLenNew * s) := by
        have hbox_lt : boxMask86 s aLenNew kLenNew ≤ (base86 ^ (aLenNew * s) - 1) / (base86 - 1) := by
          -- Every digit of `boxMask86` is `≤ 1` and vanishes for `j ≥ aLenNew * s`
          by_cases h0 : aLenNew = 0 ∨ kLenNew = 0
          · rcases h0 with rfl | rfl <;> simp [boxMask86]
          · push Not at h0
            have hcond : (s == 0 || aLenNew == 0 || kLenNew == 0) = false := by
              simp [hs.ne', h0.1, h0.2]
            unfold boxMask86; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hrow : ((1 <<< (86 * kLenNew)) - 1) / (base86 - 1) ≤ ((1 <<< (86 * s)) - 1) / (base86 - 1) := by
              exact Nat.div_le_div_right (Nat.sub_le_sub_right (by
                simp only [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)) 1)
            have hmul : ((1 <<< (86 * s)) - 1) / (base86 - 1) *
                (((1 <<< (86 * s * aLenNew)) - 1) / ((1 <<< (86 * s)) - 1)) =
                (base86 ^ (aLenNew * s) - 1) / (base86 - 1) := by
              have h1 : (1 <<< (86 * s)) - 1 = base86 ^ s - 1 := by
                simp [Nat.shiftLeft_eq, base86, pow_mul]
              have h2 : (1 <<< (86 * s * aLenNew)) - 1 = (base86 ^ s) ^ aLenNew - 1 := by
                simp [Nat.shiftLeft_eq, base86, pow_mul]
              have h3 : base86 ^ (aLenNew * s) = (base86 ^ s) ^ aLenNew := by
                rw [mul_comm, pow_mul]
              rw [h1, h2, h3]
              have hd1 : base86 - 1 ∣ base86 ^ s - 1 := sub_one_dvd_pow_sub_one (by decide) s
              have hd2 : base86 ^ s - 1 ∣ (base86 ^ s) ^ aLenNew - 1 :=
                sub_one_dvd_pow_sub_one (by
                  have : 2 ≤ base86 := by decide
                  exact this.trans (Nat.le_self_pow hs.ne' base86)) aLenNew
              have hpos : 0 < base86 - 1 := by decide
              apply Nat.eq_of_mul_eq_mul_left hpos
              calc (base86 - 1) * ((base86 ^ s - 1) / (base86 - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)))
                  = ((base86 - 1) * ((base86 ^ s - 1) / (base86 - 1))) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)) := by ring
                _ = (base86 ^ s - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)) := by
                    rw [Nat.mul_div_cancel' hd1]
                _ = (base86 ^ s) ^ aLenNew - 1 := Nat.mul_div_cancel' hd2
                _ = (base86 - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 - 1)) :=
                    (Nat.mul_div_cancel' (hd1.trans hd2)).symm
            exact (Nat.mul_le_mul_right _ hrow).trans_eq hmul
        have hlt1 : (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (unit46 - 1) < base86 ^ (aLenNew * s) := by
          have h1 : (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (unit46 - 1) ≤
              (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (base86 - 1) :=
            Nat.mul_le_mul_left _ (by decide)
          rw [Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide) (aLenNew * s))] at h1
          exact lt_of_le_of_lt h1 (Nat.sub_lt (pow_pos (by decide) _) Nat.zero_lt_one)
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hbox_lt) hlt1
      exact lt_of_le_of_lt Nat.and_le_right hmask_lt
    · intro j hnot
      dsimp only [mulLo2D] at hnot
      change ¬(j / s < aLenNew ∧ j % s < kLenNew) at hnot
      unfold mulLo2D; dsimp only
      have hshift : (a.val * b.val) >>> (86 * (aOff * s + kOff) + 40) =
          ((a.val * b.val) >>> (86 * (aOff * s + kOff))) >>> 40 := by
        rw [Nat.shiftRight_add]
      rw [hshift, digit_rshift40_mask46 hs hks]
      simp [hnot]
  · -- Pointwise lower bound
    intro a' k'
    unfold cell2D
    by_cases h : a.a0 + b.a0 + aOff ≤ a' ∧ a' < a.a0 + b.a0 + aOff + aLenNew ∧
        a.k0 + b.k0 + (kOff : ℤ) ≤ k' ∧ k' < a.k0 + b.k0 + (kOff : ℤ) + (kLenNew : ℤ)
    · have hm : (mulLo2D a b aOff aLenNew kOff kLenNew).a0 = a.a0 + b.a0 + aOff ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).aLen = aLenNew ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).k0 = a.k0 + b.k0 + (kOff : ℤ) ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).kLen = kLenNew ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).stride = s := ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
      simp only [h]
      dsimp only [mulLo2D]
      set da := a' - (a.a0 + b.a0 + aOff)
      set dk := (k' - (a.k0 + b.k0 + (kOff : ℤ))).toNat
      have hda : da < aLenNew := by omega
      have hdk : dk < kLenNew := by omega
      have hdk_s : dk < s := lt_of_lt_of_le hdk hks
      have hshift : (a.val * b.val) >>> (86 * (aOff * s + kOff) + 40) =
          ((a.val * b.val) >>> (86 * (aOff * s + kOff))) >>> 40 := by
        rw [Nat.shiftRight_add]
      rw [hshift, digit_rshift40_mask46 hs hks, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
      simp only [hda, hdk, and_self, ↓reduceIte]
      rw [show base86 = 2 ^ 86 from rfl, digit_shiftRight_two_pow, ← show base86 = 2 ^ 86 from rfl]
      have hidx : aOff * s + kOff + (da * s + dk) = (aOff + da) * s + (kOff + dk) := by ring
      rw [hidx]
      have hdk_tot : kOff + dk < s := by omega
      rw [conv2D_digit_eq ha.1 hb.1 hs_eq hnowrap hnc (aOff + da) (kOff + dk) hdk_tot]
      have hdiv_le : (((∑ da₁ ∈ Finset.range (aOff + da + 1), ∑ dk₁ ∈ Finset.range (kOff + dk + 1),
          (if da₁ < a.aLen ∧ dk₁ < a.kLen then digit base86 a.val (da₁ * s + dk₁) else 0) *
          (if aOff + da - da₁ < b.aLen ∧ kOff + dk - dk₁ < b.kLen then
            digit base86 b.val ((aOff + da - da₁) * b.stride + (kOff + dk - dk₁)) else 0)) / unit40 : ℕ) : ℝ) *
          (unit40 : ℝ) ≤
          ((∑ da₁ ∈ Finset.range (aOff + da + 1), ∑ dk₁ ∈ Finset.range (kOff + dk + 1),
          (if da₁ < a.aLen ∧ dk₁ < a.kLen then digit base86 a.val (da₁ * s + dk₁) else 0) *
          (if aOff + da - da₁ < b.aLen ∧ kOff + dk - dk₁ < b.kLen then
            digit base86 b.val ((aOff + da - da₁) * b.stride + (kOff + dk - dk₁)) else 0)) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self _ unit40
      have hsum_le : ((∑ da₁ ∈ Finset.range (aOff + da + 1), ∑ dk₁ ∈ Finset.range (kOff + dk + 1),
          (if da₁ < a.aLen ∧ dk₁ < a.kLen then digit base86 a.val (da₁ * s + dk₁) else 0) *
          (if aOff + da - da₁ < b.aLen ∧ kOff + dk - dk₁ < b.kLen then
            digit base86 b.val ((aOff + da - da₁) * b.stride + (kOff + dk - dk₁)) else 0)) : ℝ) ≤
          (unit40 : ℝ) ^ 2 * conv2D P₁ P₂ A₁ K₁ a' k' := by
        push_cast
        have hterm : ∀ da₁ ∈ Finset.range (aOff + da + 1), ∀ dk₁ ∈ Finset.range (kOff + dk + 1),
            ((if da₁ < a.aLen ∧ dk₁ < a.kLen then (digit base86 a.val (da₁ * s + dk₁) : ℝ) else 0) *
            (if aOff + da - da₁ < b.aLen ∧ kOff + dk - dk₁ < b.kLen then
              (digit base86 b.val ((aOff + da - da₁) * b.stride + (kOff + dk - dk₁)) : ℝ) else 0)) ≤
            (unit40 : ℝ) ^ 2 * (P₁ (a.a0 + da₁) (a.k0 + (dk₁ : ℤ)) *
              P₂ (a' - (a.a0 + da₁)) (k' - (a.k0 + (dk₁ : ℤ)))) := by
          intro da₁ hda₁ dk₁ hdk₁
          have hda₁' : da₁ ≤ aOff + da := Nat.le_of_lt_succ (Finset.mem_range.mp hda₁)
          have hdk₁' : dk₁ ≤ kOff + dk := Nat.le_of_lt_succ (Finset.mem_range.mp hdk₁)
          have ha_eq : a' - (a.a0 + da₁) = b.a0 + (aOff + da - da₁) := by omega
          have hk_eq : k' - (a.k0 + (dk₁ : ℤ)) = b.k0 + ((kOff + dk - dk₁ : ℕ) : ℤ) := by omega
          rw [ha_eq, hk_eq]
          split_ifs with h1 h2 h2
          · have hA := ha.2 (a.a0 + da₁) (a.k0 + (dk₁ : ℤ))
            have hB := hb.2 (b.a0 + (aOff + da - da₁)) (b.k0 + ((kOff + dk - dk₁ : ℕ) : ℤ))
            unfold cell2D at hA hB
            have hcA : a.a0 ≤ a.a0 + da₁ ∧ a.a0 + da₁ < a.a0 + a.aLen ∧
                a.k0 ≤ a.k0 + (dk₁ : ℤ) ∧ a.k0 + (dk₁ : ℤ) < a.k0 + (a.kLen : ℤ) := by omega
            have hcB : b.a0 ≤ b.a0 + (aOff + da - da₁) ∧ b.a0 + (aOff + da - da₁) < b.a0 + b.aLen ∧
                b.k0 ≤ b.k0 + ((kOff + dk - dk₁ : ℕ) : ℤ) ∧
                b.k0 + ((kOff + dk - dk₁ : ℕ) : ℤ) < b.k0 + (b.kLen : ℤ) := by omega
            simp only [hcA, hcB, true_and, ↓reduceIte, Nat.add_sub_cancel_left, add_sub_cancel_left,
              Int.toNat_natCast] at hA hB
            nlinarith [mul_le_mul hA hB (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hP₁.nonneg _ _))]
          · simp only [mul_zero]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (hP₁.nonneg _ _) (hP₂.nonneg _ _))
          · simp only [zero_mul]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (hP₁.nonneg _ _) (hP₂.nonneg _ _))
          · simp only [zero_mul]; exact mul_nonneg (sq_nonneg _) (mul_nonneg (hP₁.nonneg _ _) (hP₂.nonneg _ _))
        calc ∑ da₁ ∈ Finset.range (aOff + da + 1), ∑ dk₁ ∈ Finset.range (kOff + dk + 1),
              ((if da₁ < a.aLen ∧ dk₁ < a.kLen then (digit base86 a.val (da₁ * s + dk₁) : ℝ) else 0) *
              (if aOff + da - da₁ < b.aLen ∧ kOff + dk - dk₁ < b.kLen then
                (digit base86 b.val ((aOff + da - da₁) * b.stride + (kOff + dk - dk₁)) : ℝ) else 0))
            ≤ ∑ da₁ ∈ Finset.range (aOff + da + 1), ∑ dk₁ ∈ Finset.range (kOff + dk + 1),
              (unit40 : ℝ) ^ 2 * (P₁ (a.a0 + da₁) (a.k0 + (dk₁ : ℤ)) *
                P₂ (a' - (a.a0 + da₁)) (k' - (a.k0 + (dk₁ : ℤ)))) :=
              Finset.sum_le_sum fun da₁ hda₁ => Finset.sum_le_sum fun dk₁ hdk₁ => hterm da₁ hda₁ dk₁ hdk₁
          _ = (unit40 : ℝ) ^ 2 * ∑ p ∈ Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1),
                P₁ (a.a0 + p.1) (a.k0 + (p.2 : ℤ)) * P₂ (a' - (a.a0 + p.1)) (k' - (a.k0 + (p.2 : ℤ))) := by
              rw [Finset.sum_product, Finset.mul_sum]
              refine Finset.sum_congr rfl fun da₁ _ => ?_
              rw [Finset.mul_sum]
          _ ≤ (unit40 : ℝ) ^ 2 * conv2D P₁ P₂ A₁ K₁ a' k' := by
              gcongr
              unfold conv2D
              let g : ℕ × ℕ → ℕ × ℤ := fun p => (a.a0 + p.1, a.k0 + (p.2 : ℤ))
              have hg_inj : Function.Injective g := by
                intro p₁ p₂ h
                exact Prod.ext (by have := congrArg Prod.fst h; dsimp [g] at this; omega)
                  (by have := congrArg Prod.snd h; dsimp [g] at this; omega)
              have hle_a : ∀ p ∈ Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1),
                  (g p).1 ≤ a' := by
                intro p hp
                simp only [Finset.mem_product, Finset.mem_range] at hp
                dsimp only [g]; omega
              have hcongr : ∑ p ∈ Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1),
                  P₁ (a.a0 + p.1) (a.k0 + (p.2 : ℤ)) * P₂ (a' - (a.a0 + p.1)) (k' - (a.k0 + (p.2 : ℤ))) =
                  ∑ p ∈ Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1),
                    if (g p).1 ≤ a' then P₁ (g p).1 (g p).2 * P₂ (a' - (g p).1) (k' - (g p).2) else 0 :=
                Finset.sum_congr rfl fun p hp => by simp only [hle_a p hp, ↓reduceIte, g]
              rw [hcongr, ← Finset.sum_image (f := fun q : ℕ × ℤ =>
                if q.1 ≤ a' then P₁ q.1 q.2 * P₂ (a' - q.1) (k' - q.2) else 0)
                (fun x _ y _ h => hg_inj h)]
              have hsub : ((Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1)).image g) ∩ box2D A₁ K₁ ⊆
                  box2D A₁ K₁ := Finset.inter_subset_right
              calc ∑ q ∈ (Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1)).image g,
                    (if q.1 ≤ a' then P₁ q.1 q.2 * P₂ (a' - q.1) (k' - q.2) else 0)
                  = ∑ q ∈ ((Finset.range (aOff + da + 1) ×ˢ Finset.range (kOff + dk + 1)).image g) ∩ box2D A₁ K₁,
                      (if q.1 ≤ a' then P₁ q.1 q.2 * P₂ (a' - q.1) (k' - q.2) else 0) := by
                    symm
                    refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
                    have hnotB : q ∉ box2D A₁ K₁ := fun hB => hnot (Finset.mem_inter.mpr ⟨hq, hB⟩)
                    simp [hP₁.supp q.1 q.2 hnotB]
                _ ≤ ∑ q ∈ box2D A₁ K₁,
                      (if q.1 ≤ a' then P₁ q.1 q.2 * P₂ (a' - q.1) (k' - q.2) else 0) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by
                      split_ifs
                      · exact mul_nonneg (hP₁.nonneg _ _) (hP₂.nonneg _ _)
                      · exact le_rfl
      have hu_pos : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
      nlinarith
    · have hm : (mulLo2D a b aOff aLenNew kOff kLenNew).a0 = a.a0 + b.a0 + aOff ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).aLen = aLenNew ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).k0 = a.k0 + b.k0 + (kOff : ℤ) ∧
          (mulLo2D a b aOff aLenNew kOff kLenNew).kLen = kLenNew := ⟨rfl, rfl, rfl, rfl⟩
      rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ((conv2D_dist hP₁ hP₂).nonneg a' k')

/-! ### 2D Upper-Bound Invariant and Soundness of `mulHi2D` -/

/-- Upper-bound invariant for a 2D packed window `u : Win2DU` against distribution `P`. -/
def Upper2D (P : ℕ → ℤ → ℝ) (A K : ℕ) (u : Win2DU) : Prop :=
  Valid2D u.w ∧ sumDigits2D u.w ≤ 2 * unit40 ∧
  ∑ p ∈ box2D A K, max (P p.1 p.2 - (cell2D u.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 ≤
    (u.edrop : ℝ) / (unit40 : ℝ)

lemma Upper2D.repack {P : ℕ → ℤ → ℝ} {A K : ℕ} {u : Win2DU} (hu : Upper2D P A K u)
    {newStride : ℕ} (hs : 0 < newStride) (hks : u.w.kLen ≤ newStride) :
    Upper2D P A K ⟨repack2D u.w newStride, u.edrop⟩ := by
  refine ⟨repack2D_valid hu.1 hs hks, ?_, ?_⟩
  · rw [repack2D_sumDigits hu.1 hs hks]; exact hu.2.1
  · have hcongr : ∀ p ∈ box2D A K,
        max (P p.1 p.2 - (cell2D (repack2D u.w newStride) p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 =
        max (P p.1 p.2 - (cell2D u.w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 :=
      fun p _ => by rw [repack2D_cell hu.1 hs hks]
    rw [Finset.sum_congr rfl hcongr]
    exact hu.2.2

lemma Upper2D.shear {P : ℕ → ℤ → ℝ} {A K K' : ℕ} (hP : Dist2D P A K)
    {u : Win2DU} (hu : Upper2D P A K u) (ds : ℤ) {newStride : ℕ}
    (hs : 0 < newStride) (hks : u.w.kLen + ds.natAbs * (u.w.aLen - 1) ≤ newStride)
    (hds : 0 < ds → 2 ≤ u.w.aLen → ds.natAbs < newStride) :
    Upper2D (fun a k => P a (k + ds * (a : ℤ))) A K' (u.shear ds newStride) := by
  refine ⟨shear2D_valid hu.1 ds hs hks hds, ?_, ?_⟩
  · rw [show (u.shear ds newStride).w = shear2D u.w ds newStride from rfl,
        shear2D_sumDigits hu.1 ds hs hks hds]
    exact hu.2.1
  · let f : ℕ × ℤ → ℝ := fun q => max (P q.1 q.2 - (cell2D u.w q.1 q.2 : ℝ) / (unit40 : ℝ)) 0
    let g : ℕ × ℤ → ℕ × ℤ := fun p => (p.1, p.2 + ds * (p.1 : ℤ))
    have hg_inj : Function.Injective g := fun p₁ p₂ h =>
      Prod.ext (by simpa [g] using congrArg Prod.fst h)
        (by have h1 : p₁.1 = p₂.1 := by simpa [g] using congrArg Prod.fst h
            have h2 : p₁.2 + ds * (p₁.1 : ℤ) = p₂.2 + ds * (p₂.1 : ℤ) := by simpa [g] using congrArg Prod.snd h
            rw [h1] at h2; omega)
    have hcongr : ∀ p ∈ box2D A K',
        max (P p.1 (p.2 + ds * (p.1 : ℤ)) -
            (cell2D (u.shear ds newStride).w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 = f (g p) := fun p _ => by
      dsimp only [f, g, Win2DU.shear]
      rw [shear2D_cell hu.1 ds hs hks hds]
    rw [Finset.sum_congr rfl hcongr]
    have hfilt : ∑ p ∈ box2D A K', f (g p) =
        ∑ p ∈ (box2D A K').filter (fun p => g p ∈ box2D A K), f (g p) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hnotB : g p ∉ box2D A K := fun hB => hnot (Finset.mem_filter.mpr ⟨hp, hB⟩)
      dsimp only [f]
      rw [hP.supp _ _ hnotB]
      exact max_eq_right (by linarith [div_nonneg (Nat.cast_nonneg (cell2D u.w (g p).1 (g p).2) : (0 : ℝ) ≤ _) (Nat.cast_nonneg unit40)])
    rw [hfilt, ← Finset.sum_image (f := f) (fun x _ y _ h => hg_inj h)]
    have hsub : ((box2D A K').filter (fun p => g p ∈ box2D A K)).image g ⊆ box2D A K := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => le_max_right _ 0).trans hu.2.2

/-- Digitwise addition with no carries when every digit sum is `< B`. -/
lemma digit_add_no_carry {B x y : ℕ} (hB : 0 < B)
    (hnc : ∀ j, digit B x j + digit B y j < B) (j : ℕ) :
    digit B (x + y) j = digit B x j + digit B y j := by
  by_cases hB1 : B = 1
  · subst hB1; simp [digit, Nat.mod_one]
  have hB2 : 2 ≤ B := by omega
  obtain ⟨N, hx, hy⟩ : ∃ N, x < B ^ N ∧ y < B ^ N := by
    refine ⟨max (x + 1) (y + 1), ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self x)
        ((Nat.lt_pow_self hB2).le.trans (Nat.pow_le_pow_right hB (le_max_left _ _)))
    · exact lt_of_lt_of_le (Nat.lt_succ_self y)
        ((Nat.lt_pow_self hB2).le.trans (Nat.pow_le_pow_right hB (le_max_right _ _)))
  let hM := max N (j + 1)
  have hxM : x < B ^ hM := lt_of_lt_of_le hx (Nat.pow_le_pow_right hB (le_max_left _ _))
  have hyM : y < B ^ hM := lt_of_lt_of_le hy (Nat.pow_le_pow_right hB (le_max_left _ _))
  have hsum : x + y = poly B hM (fun i => digit B x i + digit B y i) := by
    rw [poly_eq_sum]
    simp_rw [add_mul, Finset.sum_add_distrib, ← poly_eq_sum,
      poly_digits B x hM, poly_digits B y hM, Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM]
  rw [hsum, poly_digit hB (fun i _ => hnc i)]
  have hj : j < hM := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  simp [hj]

/-- Digit of `x - (x &&& m)` when every digit of `m` is `0` or `2^86 - 1`. -/
lemma digit_sub_mask86 {x m : ℕ}
    (hm : ∀ j, digit base86 m j = 0 ∨ digit base86 m j = base86 - 1) (j : ℕ) :
    digit base86 (x - (x &&& m)) j =
      if digit base86 m j = 0 then digit base86 x j else 0 := by
  have hle : x &&& m ≤ x := Nat.and_le_left
  have hadd : (x - (x &&& m)) + (x &&& m) = x := Nat.sub_add_cancel hle
  obtain ⟨N, hx⟩ : ∃ N, x < base86 ^ N := ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x)
    (Nat.lt_pow_self (by decide : 1 < base86)).le⟩
  let M := max N (j + 1)
  have hxM : x < base86 ^ M := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  let y := poly base86 M (fun i => if digit base86 m i = 0 then digit base86 x i else 0)
  have hy_add : y + (x &&& m) = x := by
    have ham : x &&& m < base86 ^ M := lt_of_le_of_lt hle hxM
    have hx_eq : x = poly base86 M (digit base86 x) := by
      rw [poly_digits base86 x M, Nat.mod_eq_of_lt hxM]
    have ham_eq : x &&& m = poly base86 M (digit base86 (x &&& m)) := by
      rw [poly_digits base86 (x &&& m) M, Nat.mod_eq_of_lt ham]
    rw [ham_eq]
    conv_rhs => rw [hx_eq]
    dsimp only [y]
    rw [poly_eq_sum, poly_eq_sum, poly_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    congr 1
    rcases hm i with h0 | h1
    · rw [h0]; simp only [↓reduceIte, add_eq_left]
      rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
      rw [show base86 = 2 ^ 86 from rfl] at h0
      rw [h0]; simp
    · have hne : digit base86 m i ≠ 0 := by rw [h1]; decide
      simp only [hne, ↓reduceIte, zero_add]
      rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
      rw [show base86 = 2 ^ 86 from rfl] at h1
      rw [h1, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
  have hy_eq : x - (x &&& m) = y := by omega
  rw [hy_eq]
  dsimp only [y]
  rw [poly_digit (by decide) (fun i _ => by split_ifs; exact Nat.mod_lt _ (by decide); decide)]
  have hj : j < M := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  simp [hj]

/-- Sum of all base-`base86` digits of `a.val * b.val` equals `sumDigits2D a * sumDigits2D b`
when there are no carries. -/
lemma sumDigits_mul_eq {a b : Win2D} (ha : Valid2D a) (hb : Valid2D b)
    (hs_eq : a.stride = b.stride) (hnc : ∀ j, conv base86 a.val b.val j < base86) :
    ∑ j ∈ Finset.range ((a.aLen + b.aLen) * a.stride), digit base86 (a.val * b.val) j =
      sumDigits2D a * sumDigits2D b := by
    have hlt : a.val * b.val < base86 ^ ((a.aLen + b.aLen) * a.stride) := by
      have h1 := Nat.mul_lt_mul'' ha.2.2.1 hb.2.2.1
      rw [← hs_eq, ← pow_add, ← Nat.add_mul] at h1
      exact h1
    have hsum_le : ∑ j ∈ Finset.range ((a.aLen + b.aLen) * a.stride),
        digit base86 (a.val * b.val) j =
        ∑ j ∈ Finset.range ((a.aLen + b.aLen) * a.stride), conv base86 a.val b.val j :=
      Finset.sum_congr rfl fun j _ => conv_digit (by decide) hnc j
    rw [hsum_le]
    unfold conv sumDigits2D
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    -- Bijection `(i, k) ↦ (i + k, i)`
    have hzero : ∀ j, (a.aLen + b.aLen) * a.stride ≤ j → conv base86 a.val b.val j = 0 := by
      intro j hj
      rw [← conv_digit (by decide) hnc j]
      unfold digit
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hj)), Nat.zero_mod]
    have hbij : ∑ p ∈ Finset.range (a.aLen * a.stride) ×ˢ Finset.range (b.aLen * b.stride),
        digit base86 a.val p.1 * digit base86 b.val p.2 =
        ∑ j ∈ Finset.range ((a.aLen + b.aLen) * a.stride),
          ∑ i ∈ Finset.range (j + 1), digit base86 a.val i * digit base86 b.val (j - i) := by
      -- Both sides equal `∑ i < M_a, ∑ k < M_b, d_a(i) * d_b(k)`
      rw [Finset.sum_product]
      symm
      calc ∑ j ∈ Finset.range ((a.aLen + b.aLen) * a.stride),
            ∑ i ∈ Finset.range (j + 1), digit base86 a.val i * digit base86 b.val (j - i)
          = ∑ p ∈ (Finset.range ((a.aLen + b.aLen) * a.stride)).sigma (fun j => Finset.range (j + 1)),
              digit base86 a.val p.2 * digit base86 b.val (p.1 - p.2) := by
            rw [Finset.sum_sigma]
        _ = ∑ i ∈ Finset.range (a.aLen * a.stride), ∑ k ∈ Finset.range (b.aLen * b.stride),
              digit base86 a.val i * digit base86 b.val k := by
            rw [← Finset.sum_product']
            symm
            let f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1 + p.2, p.1⟩
            have hf_inj : Function.Injective f := by
              intro p₁ p₂ h
              have h1 : p₁.1 = p₂.1 := by simpa [f] using congrArg Sigma.snd h
              have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by simpa [f] using congrArg Sigma.fst h
              exact Prod.ext h1 (by omega)
            have hsub : (Finset.range (a.aLen * a.stride) ×ˢ Finset.range (b.aLen * b.stride)).image f ⊆
                (Finset.range ((a.aLen + b.aLen) * a.stride)).sigma (fun j => Finset.range (j + 1)) := by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              simp only [Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
              dsimp only [f]
              rw [← hs_eq] at hp
              exact ⟨by nlinarith, by omega⟩
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
              refine Finset.sum_congr rfl fun p _ => by simp [f]
            · intro q hq hnot
              simp only [Finset.mem_sigma, Finset.mem_range] at hq
              by_cases ha_i : q.2 < a.aLen * a.stride
              · have hb_k : ¬(q.1 - q.2 < b.aLen * b.stride) := by
                  intro hk
                  apply hnot
                  refine Finset.mem_image.mpr ⟨(q.2, q.1 - q.2), ?_, ?_⟩
                  · simp only [Finset.mem_product, Finset.mem_range]; exact ⟨ha_i, hk⟩
                  · dsimp only [f]
                    have hle : q.2 ≤ q.1 := by omega
                    have hadd : q.2 + (q.1 - q.2) = q.1 := Nat.add_sub_of_le hle
                    cases q; simp only [hadd]
                have hb0 : digit base86 b.val (q.1 - q.2) = 0 := by
                  unfold digit
                  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb.2.2.1
                    (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]
                rw [hb0, mul_zero]
              · have ha0 : digit base86 a.val q.2 = 0 := by
                  unfold digit
                  rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha.2.2.1
                    (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]
                rw [ha0, zero_mul]
    rw [hbij]

lemma boxMask86_mul_unit46_lt {s aLenNew kLenNew : ℕ} (hs : 0 < s) (hks : kLenNew ≤ s) :
    boxMask86 s aLenNew kLenNew * (unit46 - 1) < base86 ^ (aLenNew * s) := by
  have hbox_lt : boxMask86 s aLenNew kLenNew ≤ (base86 ^ (aLenNew * s) - 1) / (base86 - 1) := by
    by_cases h0 : aLenNew = 0 ∨ kLenNew = 0
    · rcases h0 with rfl | rfl <;> simp [boxMask86]
    · push Not at h0
      have hcond : (s == 0 || aLenNew == 0 || kLenNew == 0) = false := by
        simp [hs.ne', h0.1, h0.2]
      unfold boxMask86; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hrow : ((1 <<< (86 * kLenNew)) - 1) / (base86 - 1) ≤ ((1 <<< (86 * s)) - 1) / (base86 - 1) :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (by
          simp only [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)) 1)
      have hmul : ((1 <<< (86 * s)) - 1) / (base86 - 1) *
          (((1 <<< (86 * s * aLenNew)) - 1) / ((1 <<< (86 * s)) - 1)) =
          (base86 ^ (aLenNew * s) - 1) / (base86 - 1) := by
        have h1 : (1 <<< (86 * s)) - 1 = base86 ^ s - 1 := by simp [Nat.shiftLeft_eq, base86, pow_mul]
        have h2 : (1 <<< (86 * s * aLenNew)) - 1 = (base86 ^ s) ^ aLenNew - 1 := by
          simp [Nat.shiftLeft_eq, base86, pow_mul]
        have h3 : base86 ^ (aLenNew * s) = (base86 ^ s) ^ aLenNew := by rw [mul_comm, pow_mul]
        rw [h1, h2, h3]
        have hd1 : base86 - 1 ∣ base86 ^ s - 1 := sub_one_dvd_pow_sub_one (by decide) s
        have hd2 : base86 ^ s - 1 ∣ (base86 ^ s) ^ aLenNew - 1 :=
          sub_one_dvd_pow_sub_one ((by decide : 2 ≤ base86).trans (Nat.le_self_pow hs.ne' base86)) aLenNew
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < base86 - 1)
        calc (base86 - 1) * ((base86 ^ s - 1) / (base86 - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)))
            = ((base86 - 1) * ((base86 ^ s - 1) / (base86 - 1))) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)) := by ring
          _ = (base86 ^ s - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 ^ s - 1)) := by rw [Nat.mul_div_cancel' hd1]
          _ = (base86 ^ s) ^ aLenNew - 1 := Nat.mul_div_cancel' hd2
          _ = (base86 - 1) * (((base86 ^ s) ^ aLenNew - 1) / (base86 - 1)) :=
              (Nat.mul_div_cancel' (hd1.trans hd2)).symm
      exact (Nat.mul_le_mul_right _ hrow).trans_eq hmul
  have hlt1 : (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (unit46 - 1) < base86 ^ (aLenNew * s) := by
    have h1 : (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (unit46 - 1) ≤
        (base86 ^ (aLenNew * s) - 1) / (base86 - 1) * (base86 - 1) :=
      Nat.mul_le_mul_left _ (by decide)
    rw [Nat.div_mul_cancel (sub_one_dvd_pow_sub_one (by decide) (aLenNew * s))] at h1
    exact lt_of_le_of_lt h1 (Nat.sub_lt (pow_pos (by decide) _) Nat.zero_lt_one)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hbox_lt) hlt1

lemma mulHi2D_fullMask_digit {s aLenNew kLenNew sh : ℕ} (hs : 0 < s) (hks : kLenNew ≤ s) (j : ℕ) :
    digit base86 ((boxMask86 s aLenNew kLenNew * (base86 - 1)) <<< (86 * sh)) j =
      if sh ≤ j ∧ (j - sh) / s < aLenNew ∧ (j - sh) % s < kLenNew then base86 - 1 else 0 := by
  rw [show base86 = 2 ^ 86 from rfl, digit_shiftLeft_two_pow]
  by_cases hj : sh ≤ j
  · simp only [hj, ↓reduceIte, true_and]
    have hbm := @digit_boxMask86_mul s aLenNew kLenNew (base86 - 1) hs hks (by decide) (j - sh)
    rw [show base86 = 2 ^ 86 from rfl] at hbm
    rw [hbm]
  · simp [hj]

lemma mulHi2D_valNew_digit {a b : Win2DU} (ha : Valid2D a.w) (hb : Valid2D b.w)
    (hsa : sumDigits2D a.w ≤ 2 * unit40) (hsb : sumDigits2D b.w ≤ 2 * unit40)
    {aOff aLenNew kOff kLenNew : ℕ} (hkfit : kOff + kLenNew ≤ a.w.stride) (j : ℕ) :
    digit base86 (mulHi2D a b aOff aLenNew kOff kLenNew).w.val j =
      if j / a.w.stride < aLenNew ∧ j % a.w.stride < kLenNew then
        (digit base86 (a.w.val * b.w.val) ((aOff * a.w.stride + kOff) + j) + unit40 - 1) / unit40
      else 0 := by
  set s := a.w.stride
  have hs : 0 < s := ha.1
  have hks : kLenNew ≤ s := by omega
  set sh := aOff * s + kOff
  set keptShifted := ((a.w.val * b.w.val) >>> (86 * sh)) &&& (boxMask86 s aLenNew kLenNew * (base86 - 1))
  have hnc : ∀ i, conv base86 a.w.val b.w.val i < base86 := fun i => by
    have h1 := conv_le_sumDigits_mul ha hb i
    have h2 := Nat.mul_le_mul hsa hsb
    exact lt_of_le_of_lt (h1.trans h2) (by decide : 2 * unit40 * (2 * unit40) < base86)
  have hprod_dig_le : ∀ i, digit base86 (a.w.val * b.w.val) i ≤ 4 * unit40 ^ 2 := fun i => by
    rw [conv_digit (by decide) hnc]
    have h1 := conv_le_sumDigits_mul ha hb i
    have h2 := Nat.mul_le_mul hsa hsb
    calc conv base86 a.w.val b.w.val i ≤ 2 * unit40 * (2 * unit40) := h1.trans h2
      _ = 4 * unit40 ^ 2 := by ring
  have hkeptShifted_dig : ∀ i, digit base86 keptShifted i =
      if i / s < aLenNew ∧ i % s < kLenNew then digit base86 (a.w.val * b.w.val) (sh + i) else 0 := by
    intro i
    dsimp only [keptShifted]
    rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow, digit_shiftRight_two_pow]
    have hbm := @digit_boxMask86_mul s aLenNew kLenNew (base86 - 1) hs hks (by decide) i
    rw [show base86 = 2 ^ 86 from rfl] at hbm
    rw [hbm]
    split_ifs with hbox
    · rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    · simp
  change digit base86 (((keptShifted + boxMask86 s aLenNew kLenNew * (unit40 - 1)) >>> 40) &&&
    (boxMask86 s aLenNew kLenNew * (unit46 - 1))) j = _
  rw [digit_rshift40_mask46 hs hks]
  split_ifs with hbox
  · have hnc_add : ∀ i, digit base86 keptShifted i + digit base86 (boxMask86 s aLenNew kLenNew * (unit40 - 1)) i < base86 := by
      intro i
      have hbm := @digit_boxMask86_mul s aLenNew kLenNew (unit40 - 1) hs hks (by decide) i
      rw [hkeptShifted_dig, hbm]
      have := hprod_dig_le (sh + i)
      have hlt_b : 4 * unit40 ^ 2 + (unit40 - 1) < base86 := by decide
      split_ifs <;> omega
    have hbm := @digit_boxMask86_mul s aLenNew kLenNew (unit40 - 1) hs hks (by decide) j
    rw [digit_add_no_carry (by decide) hnc_add, hkeptShifted_dig, hbm]
    simp only [hbox, and_self, ↓reduceIte]
    rw [Nat.add_sub_assoc (by decide : 1 ≤ unit40)]
  · rfl

lemma mulHi2D_valid_and_sum {a b : Win2DU} (ha : Valid2D a.w) (hb : Valid2D b.w)
    (hsa : sumDigits2D a.w ≤ 2 * unit40) (hsb : sumDigits2D b.w ≤ 2 * unit40)
    (hs_eq : a.w.stride = b.w.stride)
    {aOff aLenNew kOff kLenNew : ℕ} (hkfit : kOff + kLenNew ≤ a.w.stride)
    (hcells : aLenNew * kLenNew < 4 * unit40)
    (hsumNew : (mulHi2D a b aOff aLenNew kOff kLenNew).w.val % (base86 - 1) ≤ 2 * unit40) :
    Valid2D (mulHi2D a b aOff aLenNew kOff kLenNew).w ∧
    sumDigits2D (mulHi2D a b aOff aLenNew kOff kLenNew).w ≤ 2 * unit40 := by
  set s := a.w.stride
  have hs : 0 < s := ha.1
  have hks : kLenNew ≤ s := by omega
  set sh := aOff * s + kOff
  have hnc : ∀ i, conv base86 a.w.val b.w.val i < base86 := fun i =>
    lt_of_le_of_lt ((conv_le_sumDigits_mul ha hb i).trans (Nat.mul_le_mul hsa hsb)) (by decide)
  have hprod_lt : a.w.val * b.w.val < base86 ^ ((a.w.aLen + b.w.aLen) * s) := by
    have h1 := Nat.mul_lt_mul'' ha.2.2.1 hb.2.2.1
    rw [← hs_eq, ← pow_add, ← Nat.add_mul] at h1; exact h1
  have hprod_sum : ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 (a.w.val * b.w.val) j ≤
      4 * unit40 ^ 2 := by
    rw [sumDigits_mul_eq ha hb hs_eq hnc]
    calc sumDigits2D a.w * sumDigits2D b.w ≤ 2 * unit40 * (2 * unit40) := Nat.mul_le_mul hsa hsb
      _ = 4 * unit40 ^ 2 := by ring
  have hvalidNew : Valid2D (mulHi2D a b aOff aLenNew kOff kLenNew).w := by
    refine ⟨hs, hks, ?_, ?_⟩
    · dsimp only [mulHi2D]
      exact lt_of_le_of_lt Nat.and_le_right (boxMask86_mul_unit46_lt hs hks)
    · intro j hnot
      change ¬(j / a.w.stride < aLenNew ∧ j % a.w.stride < kLenNew) at hnot
      rw [mulHi2D_valNew_digit ha hb hsa hsb hkfit]; simp [hnot]
  have hsum_lt : sumDigits2D (mulHi2D a b aOff aLenNew kOff kLenNew).w < base86 - 1 := by
    rw [sumDigits2D_eq_box _ hvalidNew]
    have hterm : ∀ da ∈ Finset.range aLenNew, ∀ dk ∈ Finset.range kLenNew,
        digit base86 (mulHi2D a b aOff aLenNew kOff kLenNew).w.val (da * s + dk) ≤
          digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40 + 1 := by
      intro da hda dk hdk
      have hda' := Finset.mem_range.mp hda
      have hdk' := Finset.mem_range.mp hdk
      have hdk_s : dk < s := lt_of_lt_of_le hdk' hks
      rw [mulHi2D_valNew_digit ha hb hsa hsb hkfit, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
      simp only [hda', hdk', and_self, ↓reduceIte]
      have hu : 0 < unit40 := by decide
      have h1 : (digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) + unit40 - 1) / unit40 ≤
          (digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) + unit40) / unit40 :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hu] at h1; exact h1
    have hmul_le : (∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
        digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40) * unit40 ≤ 4 * unit40 ^ 2 := by
      rw [Finset.sum_mul]
      calc ∑ da ∈ Finset.range aLenNew,
            (∑ dk ∈ Finset.range kLenNew, digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40) * unit40
          = ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
              (digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40) * unit40 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
        _ ≤ ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
              digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
        _ ≤ ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 (a.w.val * b.w.val) j := by
            rw [← Finset.sum_product']
            let g : ℕ × ℕ → ℕ := fun p => sh + (p.1 * s + p.2)
            have hg_inj : Set.InjOn g ↑(Finset.range aLenNew ×ˢ Finset.range kLenNew) := by
              intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              have h1 : p₁.1 * s + p₁.2 = p₂.1 * s + p₂.2 := by dsimp [g] at h; omega
              have h1_s := lt_of_lt_of_le hp₁.2 hks
              have h2_s := lt_of_lt_of_le hp₂.2 hks
              exact Prod.ext
                (by have := congrArg (· / s) h1; simpa [mul_right_add_div h1_s, mul_right_add_div h2_s] using this)
                (by have := congrArg (· % s) h1; simpa [mul_right_add_mod h1_s, mul_right_add_mod h2_s] using this)
            rw [← Finset.sum_image (f := fun j => digit base86 (a.w.val * b.w.val) j) hg_inj]
            have hsub : ((Finset.range aLenNew ×ˢ Finset.range kLenNew).image g) ∩
                Finset.range ((a.w.aLen + b.w.aLen) * s) ⊆ Finset.range ((a.w.aLen + b.w.aLen) * s) :=
              Finset.inter_subset_right
            calc ∑ j ∈ (Finset.range aLenNew ×ˢ Finset.range kLenNew).image g, digit base86 (a.w.val * b.w.val) j
                = ∑ j ∈ ((Finset.range aLenNew ×ˢ Finset.range kLenNew).image g) ∩
                    Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 (a.w.val * b.w.val) j := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
                  have hge : (a.w.aLen + b.w.aLen) * s ≤ j := by
                    by_contra hlt; push Not at hlt
                    exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr hlt⟩)
                  unfold digit
                  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by decide) hge)), Nat.zero_mod]
              _ ≤ ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 (a.w.val * b.w.val) j :=
                  Finset.sum_le_sum_of_subset hsub
        _ ≤ 4 * unit40 ^ 2 := hprod_sum
    have hq_le : ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
        digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40 ≤ 4 * unit40 :=
      Nat.le_of_mul_le_mul_right (hmul_le.trans_eq (by ring)) (by decide : 0 < unit40)
    have hbound : ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
        digit base86 (mulHi2D a b aOff aLenNew kOff kLenNew).w.val (da * s + dk) ≤
        4 * unit40 + aLenNew * kLenNew := by
      calc ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
            digit base86 (mulHi2D a b aOff aLenNew kOff kLenNew).w.val (da * s + dk)
          ≤ ∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
              (digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40 + 1) :=
            Finset.sum_le_sum fun da hda => Finset.sum_le_sum fun dk hdk => hterm da hda dk hdk
        _ = (∑ da ∈ Finset.range aLenNew, ∑ dk ∈ Finset.range kLenNew,
              digit base86 (a.w.val * b.w.val) (sh + (da * s + dk)) / unit40) + aLenNew * kLenNew := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        _ ≤ 4 * unit40 + aLenNew * kLenNew := Nat.add_le_add_right hq_le _
    have h8 : 8 * unit40 < base86 - 1 := by decide
    exact lt_of_le_of_lt hbound (by omega)
  exact ⟨hvalidNew, by rw [← sumDigits2D_eq_mod hvalidNew hsum_lt]; exact hsumNew⟩

lemma mulHi2D_term2_bound {P₁ P₂ : ℕ → ℤ → ℝ} {A₁ K₁ A₂ K₂ : ℕ}
    (hP₂ : Dist2D P₂ A₂ K₂) {a : Win2DU} (ha : Upper2D P₁ A₁ K₁ a) :
    ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
      conv2D (fun a' k' => max (P₁ a' k' - (cell2D a.w a' k' : ℝ) / (unit40 : ℝ)) 0) P₂ A₁ K₁ p.1 p.2 ≤
    (a.edrop : ℝ) / (unit40 : ℝ) := by
  let E₁ : ℕ → ℤ → ℝ := fun a' k' => max (P₁ a' k' - (cell2D a.w a' k' : ℝ) / (unit40 : ℝ)) 0
  unfold conv2D
  rw [Finset.sum_comm]
  have hinner : ∀ q ∈ box2D A₁ K₁,
      (∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
        if q.1 ≤ p.1 then E₁ q.1 q.2 * P₂ (p.1 - q.1) (p.2 - q.2) else 0) = E₁ q.1 q.2 := by
    intro q hq
    have hq1 : q.1 ≤ A₁ ∧ -(K₁ : ℤ) ≤ q.2 ∧ q.2 ≤ (K₁ : ℤ) := by
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq; omega
    let f : ℕ × ℤ → ℕ × ℤ := fun r => (q.1 + r.1, q.2 + r.2)
    have hf_inj : Function.Injective f := fun r₁ r₂ h =>
      Prod.ext (by have := congrArg Prod.fst h; dsimp [f] at this; omega)
        (by have := congrArg Prod.snd h; dsimp [f] at this; omega)
    have hsub : (box2D A₂ K₂).image f ⊆ box2D (A₁ + A₂) (K₁ + K₂) := by
      intro p hp; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hr ⊢
      dsimp only [f]; exact ⟨by omega, by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
      have hc : ∀ r ∈ box2D A₂ K₂,
          (if q.1 ≤ (f r).1 then E₁ q.1 q.2 * P₂ ((f r).1 - q.1) ((f r).2 - q.2) else 0) =
          E₁ q.1 q.2 * P₂ r.1 r.2 := fun r _ => by
        simp only [f, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, add_sub_cancel_left]
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hP₂.sum_one, mul_one]
    · intro p _ hp_not
      split_ifs with hle
      · have hnot2 : (p.1 - q.1, p.2 - q.2) ∉ box2D A₂ K₂ := fun hmem =>
          hp_not (Finset.mem_image.mpr ⟨(p.1 - q.1, p.2 - q.2), hmem, by dsimp [f]; exact Prod.ext (by omega) (by omega)⟩)
        rw [hP₂.supp _ _ hnot2, mul_zero]
      · rfl
  rw [Finset.sum_congr rfl hinner]
  exact ha.2.2

lemma mulHi2D_term3_bound {P₁ P₂ : ℕ → ℤ → ℝ} {A₁ K₁ A₂ K₂ : ℕ}
    (hP₂ : Dist2D P₂ A₂ K₂) {a b : Win2DU} (ha : Upper2D P₁ A₁ K₁ a) (hb : Upper2D P₂ A₂ K₂ b) :
    ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
      conv2D (fun a' k' => if (a', k') ∈ box2D A₁ K₁ then (cell2D a.w a' k' : ℝ) / (unit40 : ℝ) else 0)
        (fun a' k' => max (P₂ a' k' - (cell2D b.w a' k' : ℝ) / (unit40 : ℝ)) 0) A₁ K₁ p.1 p.2 ≤
    (((a.w.val % (base86 - 1) * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) := by
  let A_hat' : ℕ → ℤ → ℝ := fun a' k' => if (a', k') ∈ box2D A₁ K₁ then (cell2D a.w a' k' : ℝ) / (unit40 : ℝ) else 0
  let E₂ : ℕ → ℤ → ℝ := fun a' k' => max (P₂ a' k' - (cell2D b.w a' k' : ℝ) / (unit40 : ℝ)) 0
  have hA'_nn : ∀ a' k', 0 ≤ A_hat' a' k' := fun a' k' => by
    dsimp only [A_hat']; split_ifs; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); exact le_rfl
  have hsumA_eq : a.w.val % (base86 - 1) = sumDigits2D a.w :=
    sumDigits2D_eq_mod ha.1 (lt_of_le_of_lt ha.2.1 (by decide : 2 * unit40 < base86 - 1))
  unfold conv2D
  rw [Finset.sum_comm]
  have hinner : ∀ q ∈ box2D A₁ K₁,
      (∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
        if q.1 ≤ p.1 then A_hat' q.1 q.2 * E₂ (p.1 - q.1) (p.2 - q.2) else 0) ≤
      A_hat' q.1 q.2 * ((b.edrop : ℝ) / (unit40 : ℝ)) := by
    intro q hq
    have hq1 : q.1 ≤ A₁ ∧ -(K₁ : ℤ) ≤ q.2 ∧ q.2 ≤ (K₁ : ℤ) := by
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hq; omega
    let f : ℕ × ℤ → ℕ × ℤ := fun r => (q.1 + r.1, q.2 + r.2)
    have hf_inj : Function.Injective f := fun r₁ r₂ h =>
      Prod.ext (by have := congrArg Prod.fst h; dsimp [f] at this; omega)
        (by have := congrArg Prod.snd h; dsimp [f] at this; omega)
    have hsub : (box2D A₂ K₂).image f ⊆ box2D (A₁ + A₂) (K₁ + K₂) := by
      intro p hp; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hr ⊢
      dsimp only [f]; exact ⟨by omega, by omega, by omega⟩
    have hsub_eq : ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
        (if q.1 ≤ p.1 then A_hat' q.1 q.2 * E₂ (p.1 - q.1) (p.2 - q.2) else 0) =
        ∑ p ∈ (box2D A₂ K₂).image f,
          if q.1 ≤ p.1 then A_hat' q.1 q.2 * E₂ (p.1 - q.1) (p.2 - q.2) else 0 := by
      symm
      refine Finset.sum_subset hsub fun p _ hp_not => ?_
      split_ifs with hle
      · have hnot2 : (p.1 - q.1, p.2 - q.2) ∉ box2D A₂ K₂ := fun hmem =>
          hp_not (Finset.mem_image.mpr ⟨(p.1 - q.1, p.2 - q.2), hmem, by dsimp [f]; exact Prod.ext (by omega) (by omega)⟩)
        have hE0 : E₂ (p.1 - q.1) (p.2 - q.2) = 0 := by
          dsimp only [E₂]; rw [hP₂.supp _ _ hnot2]
          exact max_eq_right (by linarith [div_nonneg (Nat.cast_nonneg (cell2D b.w (p.1 - q.1) (p.2 - q.2)) : (0 : ℝ) ≤ _) (Nat.cast_nonneg unit40)])
        rw [hE0, mul_zero]
      · rfl
    rw [hsub_eq, Finset.sum_image (fun x _ y _ h => hf_inj h)]
    have hc : ∀ r ∈ box2D A₂ K₂,
        (if q.1 ≤ (f r).1 then A_hat' q.1 q.2 * E₂ ((f r).1 - q.1) ((f r).2 - q.2) else 0) =
        A_hat' q.1 q.2 * E₂ r.1 r.2 := fun r _ => by
      simp only [f, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, add_sub_cancel_left]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb.2.2 (hA'_nn q.1 q.2)
  have hsumA' : ∑ q ∈ box2D A₁ K₁, A_hat' q.1 q.2 ≤ (sumDigits2D a.w : ℝ) / (unit40 : ℝ) := by
    have hc : ∀ q ∈ box2D A₁ K₁, A_hat' q.1 q.2 = (cell2D a.w q.1 q.2 : ℝ) / (unit40 : ℝ) :=
      fun q hq => by dsimp only [A_hat']; simp [hq]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div]
    gcongr
    rw [sumDigits2D_eq_box a.w ha.1]; push_cast; rw [← Finset.sum_product']
    let g : ℕ × ℕ → ℕ × ℤ := fun p => (a.w.a0 + p.1, a.w.k0 + (p.2 : ℤ))
    have hg_inj : Function.Injective g := fun p₁ p₂ h =>
      Prod.ext (by have := congrArg Prod.fst h; dsimp [g] at this; omega)
        (by have := congrArg Prod.snd h; dsimp [g] at this; omega)
    have hsub : box2D A₁ K₁ ∩ (Finset.range a.w.aLen ×ˢ Finset.range a.w.kLen).image g ⊆
        (Finset.range a.w.aLen ×ˢ Finset.range a.w.kLen).image g := Finset.inter_subset_right
    calc ∑ q ∈ box2D A₁ K₁, (cell2D a.w q.1 q.2 : ℝ)
        = ∑ q ∈ box2D A₁ K₁ ∩ (Finset.range a.w.aLen ×ˢ Finset.range a.w.kLen).image g,
            (cell2D a.w q.1 q.2 : ℝ) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
          unfold cell2D; split_ifs with hbox
          · exfalso; apply hnot
            refine Finset.mem_inter.mpr ⟨hq, Finset.mem_image.mpr ⟨(q.1 - a.w.a0, (q.2 - a.w.k0).toNat), ?_, ?_⟩⟩
            · simp only [Finset.mem_product, Finset.mem_range]; omega
            · dsimp only [g]; exact Prod.ext (by omega) (by omega)
          · simp
      _ ≤ ∑ q ∈ (Finset.range a.w.aLen ×ˢ Finset.range a.w.kLen).image g, (cell2D a.w q.1 q.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ p ∈ Finset.range a.w.aLen ×ˢ Finset.range a.w.kLen,
            (digit base86 a.w.val (p.1 * a.w.stride + p.2) : ℝ) := by
          rw [Finset.sum_image (fun x _ y _ h => hg_inj h)]
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_product, Finset.mem_range] at hp
          dsimp only [g]; unfold cell2D
          have hc' : a.w.a0 ≤ a.w.a0 + p.1 ∧ a.w.a0 + p.1 < a.w.a0 + a.w.aLen ∧
              a.w.k0 ≤ a.w.k0 + (p.2 : ℤ) ∧ a.w.k0 + (p.2 : ℤ) < a.w.k0 + (a.w.kLen : ℤ) := by omega
          simp only [hc', Nat.add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast]; rfl
  calc ∑ q ∈ box2D A₁ K₁, ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
        (if q.1 ≤ p.1 then A_hat' q.1 q.2 * E₂ (p.1 - q.1) (p.2 - q.2) else 0)
      ≤ ∑ q ∈ box2D A₁ K₁, A_hat' q.1 q.2 * ((b.edrop : ℝ) / (unit40 : ℝ)) := Finset.sum_le_sum hinner
    _ = (∑ q ∈ box2D A₁ K₁, A_hat' q.1 q.2) * ((b.edrop : ℝ) / (unit40 : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ ((sumDigits2D a.w : ℝ) / (unit40 : ℝ)) * ((b.edrop : ℝ) / (unit40 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsumA' (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ (((a.w.val % (base86 - 1) * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) := by
        rw [hsumA_eq]
        have hu_pos : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
        have hceil : (sumDigits2D a.w * b.edrop : ℕ) ≤
            ((sumDigits2D a.w * b.edrop + unit40 - 1) / unit40) * unit40 := by
          have := Nat.lt_div_mul_add (by decide : 0 < unit40) (a := sumDigits2D a.w * b.edrop + unit40 - 1)
          omega
        have hceilR : (sumDigits2D a.w : ℝ) * (b.edrop : ℝ) ≤
            (((sumDigits2D a.w * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ) := by exact_mod_cast hceil
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hu_pos]
        calc (sumDigits2D a.w : ℝ) * (b.edrop : ℝ) * (unit40 : ℝ)
            ≤ ((((sumDigits2D a.w * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ)) * (unit40 : ℝ) :=
              mul_le_mul_of_nonneg_right hceilR hu_pos.le
          _ = (((sumDigits2D a.w * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) * ((unit40 : ℝ) * (unit40 : ℝ)) := by ring

lemma mulHi2D_term1_bound {A₁ K₁ A₂ K₂ : ℕ}
    {a b : Win2DU} (ha : Valid2D a.w) (hb : Valid2D b.w)
    (hsa : sumDigits2D a.w ≤ 2 * unit40) (hsb : sumDigits2D b.w ≤ 2 * unit40)
    (hs_eq : a.w.stride = b.w.stride) (hnowrap : a.w.kLen + b.w.kLen ≤ a.w.stride + 1)
    {aOff aLenNew kOff kLenNew : ℕ} (hkfit : kOff + kLenNew ≤ a.w.stride) :
    let prod := a.w.val * b.w.val
    let fullMask := (boxMask86 a.w.stride aLenNew kLenNew * (base86 - 1)) <<< (86 * (aOff * a.w.stride + kOff))
    let droppedProd := prod - (prod &&& fullMask)
    ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
      max (conv2D (fun a' k' => if (a', k') ∈ box2D A₁ K₁ then (cell2D a.w a' k' : ℝ) / (unit40 : ℝ) else 0)
            (fun a' k' => if (a', k') ∈ box2D A₂ K₂ then (cell2D b.w a' k' : ℝ) / (unit40 : ℝ) else 0) A₁ K₁ p.1 p.2 -
          (cell2D (mulHi2D a b aOff aLenNew kOff kLenNew).w p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 ≤
    (((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) := by
  intro prod fullMask droppedProd
  set s := a.w.stride
  have hs : 0 < s := ha.1
  have hks : kLenNew ≤ s := by omega
  set sh := aOff * s + kOff
  have hnc : ∀ j, conv base86 a.w.val b.w.val j < base86 := fun j =>
    lt_of_le_of_lt ((conv_le_sumDigits_mul ha hb j).trans (Nat.mul_le_mul hsa hsb)) (by decide)
  have hprod_lt : prod < base86 ^ ((a.w.aLen + b.w.aLen) * s) := by
    have h1 := Nat.mul_lt_mul'' ha.2.2.1 hb.2.2.1
    rw [← hs_eq, ← pow_add, ← Nat.add_mul] at h1; exact h1
  have hprod_sum : ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 prod j ≤ 4 * unit40 ^ 2 := by
    rw [sumDigits_mul_eq ha hb hs_eq hnc]
    calc sumDigits2D a.w * sumDigits2D b.w ≤ 2 * unit40 * (2 * unit40) := Nat.mul_le_mul hsa hsb
      _ = 4 * unit40 ^ 2 := by ring
  have hfullMask_01 : ∀ j, digit base86 fullMask j = 0 ∨ digit base86 fullMask j = base86 - 1 := by
    intro j; rw [mulHi2D_fullMask_digit (aLenNew := aLenNew) (sh := sh) hs hks]; split_ifs <;> simp
  have hdropped_lt : droppedProd < base86 ^ ((a.w.aLen + b.w.aLen) * s) :=
    lt_of_le_of_lt (Nat.sub_le prod _) hprod_lt
  have hdropped_sum_lt : ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 droppedProd j <
      base86 - 1 := by
    have hle : ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 droppedProd j ≤
        ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 prod j :=
      Finset.sum_le_sum fun j _ => by rw [digit_sub_mask86 hfullMask_01]; split_ifs <;> omega
    exact lt_of_le_of_lt (hle.trans hprod_sum) (by decide)
  have hdropped_mod : droppedProd % (base86 - 1) =
      ∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), digit base86 droppedProd j :=
    (sum_digits_eq_mod (by decide) hdropped_lt hdropped_sum_lt).symm
  let A_hat : ℕ → ℤ → ℝ := fun a' k' => (cell2D a.w a' k' : ℝ) / (unit40 : ℝ)
  let B_hat : ℕ → ℤ → ℝ := fun a' k' => (cell2D b.w a' k' : ℝ) / (unit40 : ℝ)
  let A_hat' : ℕ → ℤ → ℝ := fun a' k' => if (a', k') ∈ box2D A₁ K₁ then A_hat a' k' else 0
  let B_hat' : ℕ → ℤ → ℝ := fun a' k' => if (a', k') ∈ box2D A₂ K₂ then B_hat a' k' else 0
  let C_hat : ℕ → ℤ → ℝ := fun a' k' =>
    (cell2D (mulHi2D a b aOff aLenNew kOff kLenNew).w a' k' : ℝ) / (unit40 : ℝ)
  have hA_nn : ∀ a' k', 0 ≤ A_hat a' k' := fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB_nn : ∀ a' k', 0 ≤ B_hat a' k' := fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB'_nn : ∀ a' k', 0 ≤ B_hat' a' k' := fun a' k' => by dsimp only [B_hat']; split_ifs; exact hB_nn _ _; exact le_rfl
  have hcell_bound : ∀ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
      max (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0 ≤
      if a.w.a0 + b.w.a0 ≤ p.1 ∧ p.1 < a.w.a0 + b.w.a0 + (a.w.aLen + b.w.aLen) ∧
         a.w.k0 + b.w.k0 ≤ p.2 ∧ p.2 < a.w.k0 + b.w.k0 + (s : ℤ) then
        (digit base86 droppedProd ((p.1 - (a.w.a0 + b.w.a0)) * s + (p.2 - (a.w.k0 + b.w.k0)).toNat) : ℝ) /
          ((unit40 : ℝ) ^ 2)
      else 0 := by
    intro p _
    by_cases hp_in : a.w.a0 + b.w.a0 ≤ p.1 ∧ p.1 < a.w.a0 + b.w.a0 + (a.w.aLen + b.w.aLen) ∧
        a.w.k0 + b.w.k0 ≤ p.2 ∧ p.2 < a.w.k0 + b.w.k0 + (s : ℤ)
    · simp only [hp_in]
      set da := p.1 - (a.w.a0 + b.w.a0)
      set dk := (p.2 - (a.w.k0 + b.w.k0)).toNat
      have hdk_s : dk < s := by omega
      have hconv_le_dig : conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 ≤
          (digit base86 prod (da * s + dk) : ℝ) / ((unit40 : ℝ) ^ 2) := by
        rw [conv2D_digit_eq ha hb hs_eq hnowrap hnc da dk hdk_s]
        unfold conv2D
        have hle_sum : ∑ q ∈ box2D A₁ K₁,
            (if q.1 ≤ p.1 then A_hat' q.1 q.2 * B_hat' (p.1 - q.1) (p.2 - q.2) else 0) ≤
            (∑ da₁ ∈ Finset.range (da + 1), ∑ dk₁ ∈ Finset.range (dk + 1),
              ((if da₁ < a.w.aLen ∧ dk₁ < a.w.kLen then (digit base86 a.w.val (da₁ * s + dk₁) : ℝ) else 0) *
              (if da - da₁ < b.w.aLen ∧ dk - dk₁ < b.w.kLen then
                (digit base86 b.w.val ((da - da₁) * b.w.stride + (dk - dk₁)) : ℝ) else 0))) /
              ((unit40 : ℝ) ^ 2) := by
          rw [← Finset.sum_product']
          let g : ℕ × ℕ → ℕ × ℤ := fun r => (a.w.a0 + r.1, a.w.k0 + (r.2 : ℤ))
          have hg_inj : Function.Injective g := fun r₁ r₂ h =>
            Prod.ext (by have := congrArg Prod.fst h; dsimp [g] at this; omega)
              (by have := congrArg Prod.snd h; dsimp [g] at this; omega)
          have hsub : box2D A₁ K₁ ∩ (Finset.range (da + 1) ×ˢ Finset.range (dk + 1)).image g ⊆
              (Finset.range (da + 1) ×ˢ Finset.range (dk + 1)).image g := Finset.inter_subset_right
          calc ∑ q ∈ box2D A₁ K₁,
                (if q.1 ≤ p.1 then A_hat' q.1 q.2 * B_hat' (p.1 - q.1) (p.2 - q.2) else 0)
              = ∑ q ∈ box2D A₁ K₁ ∩ (Finset.range (da + 1) ×ˢ Finset.range (dk + 1)).image g,
                  (if q.1 ≤ p.1 then A_hat' q.1 q.2 * B_hat' (p.1 - q.1) (p.2 - q.2) else 0) := by
                symm
                refine Finset.sum_subset Finset.inter_subset_left fun q hq hnot => ?_
                split_ifs with hle
                · by_cases hA0 : a.w.a0 ≤ q.1 ∧ q.1 < a.w.a0 + a.w.aLen ∧
                      a.w.k0 ≤ q.2 ∧ q.2 < a.w.k0 + (a.w.kLen : ℤ)
                  · by_cases hB0 : b.w.a0 ≤ p.1 - q.1 ∧ p.1 - q.1 < b.w.a0 + b.w.aLen ∧
                        b.w.k0 ≤ p.2 - q.2 ∧ p.2 - q.2 < b.w.k0 + (b.w.kLen : ℤ)
                    · exfalso; apply hnot
                      refine Finset.mem_inter.mpr ⟨hq, Finset.mem_image.mpr ⟨(q.1 - a.w.a0, (q.2 - a.w.k0).toNat), ?_, ?_⟩⟩
                      · simp only [Finset.mem_product, Finset.mem_range]; omega
                      · dsimp only [g]; exact Prod.ext (by omega) (by omega)
                    · have : B_hat' (p.1 - q.1) (p.2 - q.2) = 0 := by
                        dsimp only [B_hat', B_hat]; split_ifs <;> simp [cell2D, hB0]
                      rw [this, mul_zero]
                  · have : A_hat' q.1 q.2 = 0 := by
                      dsimp only [A_hat', A_hat]; split_ifs <;> simp [cell2D, hA0]
                    rw [this, zero_mul]
                · rfl
            _ ≤ ∑ q ∈ (Finset.range (da + 1) ×ˢ Finset.range (dk + 1)).image g,
                  (if q.1 ≤ p.1 then A_hat q.1 q.2 * B_hat (p.1 - q.1) (p.2 - q.2) else 0) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by
                  split_ifs; exact mul_nonneg (hA_nn _ _) (hB_nn _ _); exact le_rfl).trans' ?_
                refine Finset.sum_le_sum fun q _ => ?_
                split_ifs
                · refine mul_le_mul ?_ ?_ (hB'_nn _ _) (hA_nn _ _)
                  · dsimp only [A_hat']; split_ifs; exact le_rfl; exact hA_nn _ _
                  · dsimp only [B_hat']; split_ifs; exact le_rfl; exact hB_nn _ _
                · exact le_rfl
            _ = (∑ r ∈ Finset.range (da + 1) ×ˢ Finset.range (dk + 1),
                  ((if r.1 < a.w.aLen ∧ r.2 < a.w.kLen then (digit base86 a.w.val (r.1 * s + r.2) : ℝ) else 0) *
                  (if da - r.1 < b.w.aLen ∧ dk - r.2 < b.w.kLen then
                    (digit base86 b.w.val ((da - r.1) * b.w.stride + (dk - r.2)) : ℝ) else 0))) /
                  ((unit40 : ℝ) ^ 2) := by
                rw [Finset.sum_image (fun x _ y _ h => hg_inj h), Finset.sum_div]
                refine Finset.sum_congr rfl fun r hr => ?_
                simp only [Finset.mem_product, Finset.mem_range] at hr
                dsimp only [g, A_hat, B_hat]
                have hle_p : a.w.a0 + r.1 ≤ p.1 := by omega
                simp only [hle_p, ↓reduceIte, div_mul_div_comm, ← sq]
                congr 1
                have ha_eq : p.1 - (a.w.a0 + r.1) = b.w.a0 + (da - r.1) := by omega
                have hk_eq : p.2 - (a.w.k0 + (r.2 : ℤ)) = b.w.k0 + ((dk - r.2 : ℕ) : ℤ) := by omega
                rw [ha_eq, hk_eq]; unfold cell2D
                have h1 : (a.w.a0 ≤ a.w.a0 + r.1 ∧ a.w.a0 + r.1 < a.w.a0 + a.w.aLen ∧
                    a.w.k0 ≤ a.w.k0 + (r.2 : ℤ) ∧ a.w.k0 + (r.2 : ℤ) < a.w.k0 + (a.w.kLen : ℤ)) ↔
                    (r.1 < a.w.aLen ∧ r.2 < a.w.kLen) := by omega
                have h2 : (b.w.a0 ≤ b.w.a0 + (da - r.1) ∧ b.w.a0 + (da - r.1) < b.w.a0 + b.w.aLen ∧
                    b.w.k0 ≤ b.w.k0 + ((dk - r.2 : ℕ) : ℤ) ∧
                    b.w.k0 + ((dk - r.2 : ℕ) : ℤ) < b.w.k0 + (b.w.kLen : ℤ)) ↔
                    (da - r.1 < b.w.aLen ∧ dk - r.2 < b.w.kLen) := by omega
                simp only [h1, h2, Nat.add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast]
                split_ifs <;> simp [s]
        exact hle_sum.trans_eq (by
          congr 1; rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; rfl)
      by_cases hkept : aOff ≤ da ∧ da < aOff + aLenNew ∧ kOff ≤ dk ∧ dk < kOff + kLenNew
      · have hC_ge : (digit base86 prod (da * s + dk) : ℝ) / ((unit40 : ℝ) ^ 2) ≤ C_hat p.1 p.2 := by
          dsimp only [C_hat]; unfold cell2D
          have hm : (mulHi2D a b aOff aLenNew kOff kLenNew).w.a0 = a.w.a0 + b.w.a0 + aOff ∧
              (mulHi2D a b aOff aLenNew kOff kLenNew).w.aLen = aLenNew ∧
              (mulHi2D a b aOff aLenNew kOff kLenNew).w.k0 = a.w.k0 + b.w.k0 + (kOff : ℤ) ∧
              (mulHi2D a b aOff aLenNew kOff kLenNew).w.kLen = kLenNew ∧
              (mulHi2D a b aOff aLenNew kOff kLenNew).w.stride = s := ⟨rfl, rfl, rfl, rfl, rfl⟩
          have hc : a.w.a0 + b.w.a0 + aOff ≤ p.1 ∧ p.1 < a.w.a0 + b.w.a0 + aOff + aLenNew ∧
              a.w.k0 + b.w.k0 + (kOff : ℤ) ≤ p.2 ∧
              p.2 < a.w.k0 + b.w.k0 + (kOff : ℤ) + (kLenNew : ℤ) := by omega
          rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
          simp only [hc]
          have hda' : p.1 - (a.w.a0 + b.w.a0 + aOff) = da - aOff := by omega
          have hdk' : (p.2 - (a.w.k0 + b.w.k0 + (kOff : ℤ))).toNat = dk - kOff := by omega
          rw [hda', hdk', mulHi2D_valNew_digit ha hb hsa hsb hkfit,
            mul_right_add_div (by omega : dk - kOff < s), mul_right_add_mod (by omega : dk - kOff < s)]
          have hbox' : da - aOff < aLenNew ∧ dk - kOff < kLenNew := by omega
          simp only [hbox', and_self, ↓reduceIte]
          have hsh_eq : (aOff * s + kOff) + ((da - aOff) * s + (dk - kOff)) = da * s + dk := by
            have h1 : aOff * s + (da - aOff) * s = da * s := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hkept.1]
            omega
          rw [hsh_eq]
          have hu_pos : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
          have hceil : digit base86 prod (da * s + dk) ≤
              ((digit base86 prod (da * s + dk) + unit40 - 1) / unit40) * unit40 := by
            have := Nat.lt_div_mul_add (by decide : 0 < unit40) (a := digit base86 prod (da * s + dk) + unit40 - 1)
            omega
          have hceilR : (digit base86 prod (da * s + dk) : ℝ) ≤
              (((digit base86 prod (da * s + dk) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ) := by exact_mod_cast hceil
          rw [div_le_div_iff₀ (by positivity) hu_pos]
          calc (digit base86 prod (da * s + dk) : ℝ) * (unit40 : ℝ)
              ≤ ((((digit base86 prod (da * s + dk) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ)) * (unit40 : ℝ) :=
                mul_le_mul_of_nonneg_right hceilR hu_pos.le
            _ = (((digit base86 prod (da * s + dk) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ) ^ 2 := by ring
        rw [max_eq_right (by linarith)]
        exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · have hdrop_eq : digit base86 droppedProd (da * s + dk) = digit base86 prod (da * s + dk) := by
          rw [digit_sub_mask86 hfullMask_01, mulHi2D_fullMask_digit (aLenNew := aLenNew) (sh := sh) hs hks]
          have hnot_kept : ¬(sh ≤ da * s + dk ∧ (da * s + dk - sh) / s < aLenNew ∧
              (da * s + dk - sh) % s < kLenNew) := by
            rintro ⟨hle_sh, hdiv, hmod⟩
            apply hkept
            dsimp only [sh] at hle_sh hdiv hmod
            by_cases hk_ge : kOff ≤ dk
            · have ha_ge : aOff ≤ da := by
                by_contra hlt; push Not at hlt
                have : (da + 1) * s ≤ aOff * s := Nat.mul_le_mul_right s hlt
                rw [Nat.add_mul, one_mul] at this; omega
              have hsub : da * s + dk - (aOff * s + kOff) = (da - aOff) * s + (dk - kOff) := by
                have h1 : (da - aOff) * s + aOff * s = da * s := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel ha_ge]
                omega
              rw [hsub] at hdiv hmod
              rw [mul_right_add_div (by omega)] at hdiv
              rw [mul_right_add_mod (by omega)] at hmod
              omega
            · push Not at hk_ge
              have ha_gt : aOff < da := by
                by_contra hle; push Not at hle
                have : da * s ≤ aOff * s := Nat.mul_le_mul_right s hle
                omega
              have hsub : da * s + dk - (aOff * s + kOff) = (da - aOff - 1) * s + (s + dk - kOff) := by
                have hmul : (da - aOff - 1) * s + s + aOff * s = da * s := by
                  calc (da - aOff - 1) * s + s + aOff * s
                      = (da - aOff - 1 + 1 + aOff) * s := by ring
                    _ = da * s := by congr 1; omega
                omega
              rw [hsub, mul_right_add_mod (by omega)] at hmod; omega
          simp [hnot_kept]
        simp only [true_and, ↓reduceIte]
        rw [hdrop_eq]
        have hC_nn : 0 ≤ C_hat p.1 p.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact max_le (by linarith) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    · simp only [hp_in, ↓reduceIte]
      have hzero : conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 = 0 := by
        unfold conv2D
        refine Finset.sum_eq_zero fun q hq => ?_
        split_ifs with hle
        · by_cases hA0 : a.w.a0 ≤ q.1 ∧ q.1 < a.w.a0 + a.w.aLen ∧
              a.w.k0 ≤ q.2 ∧ q.2 < a.w.k0 + (a.w.kLen : ℤ)
          · have hB0 : ¬(b.w.a0 ≤ p.1 - q.1 ∧ p.1 - q.1 < b.w.a0 + b.w.aLen ∧
                b.w.k0 ≤ p.2 - q.2 ∧ p.2 - q.2 < b.w.k0 + (b.w.kLen : ℤ)) := by
              intro hB; apply hp_in
              have hk_sum : a.w.kLen + b.w.kLen ≤ s + 1 := hnowrap
              exact ⟨by omega, by omega, by omega, by omega⟩
            have : B_hat' (p.1 - q.1) (p.2 - q.2) = 0 := by
              dsimp only [B_hat', B_hat]; split_ifs <;> simp [cell2D, hB0]
            rw [this, mul_zero]
          · have : A_hat' q.1 q.2 = 0 := by
              dsimp only [A_hat', A_hat]; split_ifs <;> simp [cell2D, hA0]
            rw [this, zero_mul]
        · rfl
      rw [hzero]
      have hC_nn : 0 ≤ C_hat p.1 p.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact max_le (by linarith) le_rfl
  calc ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂), max (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0
      ≤ ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
        (if a.w.a0 + b.w.a0 ≤ p.1 ∧ p.1 < a.w.a0 + b.w.a0 + (a.w.aLen + b.w.aLen) ∧
            a.w.k0 + b.w.k0 ≤ p.2 ∧ p.2 < a.w.k0 + b.w.k0 + (s : ℤ) then
          (digit base86 droppedProd ((p.1 - (a.w.a0 + b.w.a0)) * s + (p.2 - (a.w.k0 + b.w.k0)).toNat) : ℝ) /
            ((unit40 : ℝ) ^ 2)
        else 0) := Finset.sum_le_sum hcell_bound
    _ ≤ (∑ j ∈ Finset.range ((a.w.aLen + b.w.aLen) * s), (digit base86 droppedProd j : ℝ)) /
          ((unit40 : ℝ) ^ 2) := by
        rw [← Finset.sum_filter, ← Finset.sum_div]
        gcongr
        let idx : ℕ × ℤ → ℕ := fun p => (p.1 - (a.w.a0 + b.w.a0)) * s + (p.2 - (a.w.k0 + b.w.k0)).toNat
        set Sfilt := (box2D (A₁ + A₂) (K₁ + K₂)).filter (fun p =>
          a.w.a0 + b.w.a0 ≤ p.1 ∧ p.1 < a.w.a0 + b.w.a0 + (a.w.aLen + b.w.aLen) ∧
          a.w.k0 + b.w.k0 ≤ p.2 ∧ p.2 < a.w.k0 + b.w.k0 + (s : ℤ))
        have hidx_inj : Set.InjOn idx ↑Sfilt := by
          intro p₁ hp₁ p₂ hp₂ h
          simp only [Sfilt, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          have h1_s : (p₁.2 - (a.w.k0 + b.w.k0)).toNat < s := by omega
          have h2_s : (p₂.2 - (a.w.k0 + b.w.k0)).toNat < s := by omega
          have hdiv : p₁.1 - (a.w.a0 + b.w.a0) = p₂.1 - (a.w.a0 + b.w.a0) := by
            have := congrArg (· / s) h
            simpa [idx, mul_right_add_div h1_s, mul_right_add_div h2_s] using this
          have hmod : (p₁.2 - (a.w.k0 + b.w.k0)).toNat = (p₂.2 - (a.w.k0 + b.w.k0)).toNat := by
            have := congrArg (· % s) h
            simpa [idx, mul_right_add_mod h1_s, mul_right_add_mod h2_s] using this
          exact Prod.ext (by omega) (by omega)
        have hsub : Sfilt.image idx ⊆ Finset.range ((a.w.aLen + b.w.aLen) * s) := by
          intro j hj
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
          simp only [Sfilt, Finset.mem_filter] at hp
          simp only [Finset.mem_range, idx]
          have hda : p.1 - (a.w.a0 + b.w.a0) < a.w.aLen + b.w.aLen := by omega
          have hdk : (p.2 - (a.w.k0 + b.w.k0)).toNat < s := by omega
          have hmul : (p.1 - (a.w.a0 + b.w.a0)) * s + s ≤ (a.w.aLen + b.w.aLen) * s := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s hda
          omega
        have himg : ∑ j ∈ Sfilt.image idx, (digit base86 droppedProd j : ℝ) =
            ∑ p ∈ Sfilt, (digit base86 droppedProd (idx p) : ℝ) :=
          Finset.sum_image hidx_inj
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ = ((droppedProd % (base86 - 1) : ℕ) : ℝ) / ((unit40 : ℝ) ^ 2) := by
        rw [← Nat.cast_sum, ← hdropped_mod]
    _ ≤ (((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) := by
        have hu_pos : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
        have hceil : droppedProd % (base86 - 1) ≤
            ((droppedProd % (base86 - 1) + unit40 - 1) / unit40) * unit40 := by
          have := Nat.lt_div_mul_add (by decide : 0 < unit40) (a := droppedProd % (base86 - 1) + unit40 - 1)
          omega
        have hceilR : ((droppedProd % (base86 - 1) : ℕ) : ℝ) ≤
            (((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ) := by
          exact_mod_cast hceil
        rw [div_le_div_iff₀ (by positivity) hu_pos]
        calc ((droppedProd % (base86 - 1) : ℕ) : ℝ) * (unit40 : ℝ)
            ≤ ((((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ)) * (unit40 : ℝ) :=
              mul_le_mul_of_nonneg_right hceilR hu_pos.le
          _ = (((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) * (unit40 : ℝ) ^ 2 := by ring

theorem Upper2D.mulHi {P₁ P₂ : ℕ → ℤ → ℝ} {A₁ K₁ A₂ K₂ : ℕ}
    (_hP₁ : Dist2D P₁ A₁ K₁) (hP₂ : Dist2D P₂ A₂ K₂)
    {a b : Win2DU} (ha : Upper2D P₁ A₁ K₁ a) (hb : Upper2D P₂ A₂ K₂ b)
    (hs_eq : a.w.stride = b.w.stride) (hnowrap : a.w.kLen + b.w.kLen ≤ a.w.stride + 1)
    {aOff aLenNew kOff kLenNew : ℕ} (hkfit : kOff + kLenNew ≤ a.w.stride)
    (hcells : aLenNew * kLenNew < 4 * unit40)
    (hsumNew : (mulHi2D a b aOff aLenNew kOff kLenNew).w.val % (base86 - 1) ≤ 2 * unit40) :
    Upper2D (conv2D P₁ P₂ A₁ K₁) (A₁ + A₂) (K₁ + K₂) (mulHi2D a b aOff aLenNew kOff kLenNew) := by
  have ⟨hvalidNew, hsumNew_le⟩ :=
    mulHi2D_valid_and_sum ha.1 hb.1 ha.2.1 hb.2.1 hs_eq hkfit hcells hsumNew
  refine ⟨hvalidNew, hsumNew_le, ?_⟩
  let A_hat' : ℕ → ℤ → ℝ := fun a' k' => if (a', k') ∈ box2D A₁ K₁ then (cell2D a.w a' k' : ℝ) / (unit40 : ℝ) else 0
  let B_hat' : ℕ → ℤ → ℝ := fun a' k' => if (a', k') ∈ box2D A₂ K₂ then (cell2D b.w a' k' : ℝ) / (unit40 : ℝ) else 0
  let E₁ : ℕ → ℤ → ℝ := fun a' k' => max (P₁ a' k' - (cell2D a.w a' k' : ℝ) / (unit40 : ℝ)) 0
  let E₂ : ℕ → ℤ → ℝ := fun a' k' => max (P₂ a' k' - (cell2D b.w a' k' : ℝ) / (unit40 : ℝ)) 0
  let C_hat : ℕ → ℤ → ℝ := fun a' k' =>
    (cell2D (mulHi2D a b aOff aLenNew kOff kLenNew).w a' k' : ℝ) / (unit40 : ℝ)
  have hA'_nn : ∀ a' k', 0 ≤ A_hat' a' k' := fun a' k' => by
    dsimp only [A_hat']; split_ifs; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); exact le_rfl
  have hB'_nn : ∀ a' k', 0 ≤ B_hat' a' k' := fun a' k' => by
    dsimp only [B_hat']; split_ifs; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); exact le_rfl
  have hpt : ∀ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
      max (conv2D P₁ P₂ A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0 ≤
      max (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0 +
      conv2D E₁ P₂ A₁ K₁ p.1 p.2 + conv2D A_hat' E₂ A₁ K₁ p.1 p.2 := by
    intro p _
    have hconv_le : conv2D P₁ P₂ A₁ K₁ p.1 p.2 ≤
        conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 + conv2D E₁ P₂ A₁ K₁ p.1 p.2 + conv2D A_hat' E₂ A₁ K₁ p.1 p.2 := by
      unfold conv2D
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q hq => ?_
      split_ifs with hle
      · have h1 : P₁ q.1 q.2 ≤ A_hat' q.1 q.2 + E₁ q.1 q.2 := by
          dsimp only [A_hat', E₁]; simp only [hq, ↓reduceIte]; linarith [le_max_left (P₁ q.1 q.2 - (cell2D a.w q.1 q.2 : ℝ) / (unit40 : ℝ)) 0]
        have h2 : P₂ (p.1 - q.1) (p.2 - q.2) ≤ B_hat' (p.1 - q.1) (p.2 - q.2) + E₂ (p.1 - q.1) (p.2 - q.2) := by
          by_cases hmem : (p.1 - q.1, p.2 - q.2) ∈ box2D A₂ K₂
          · dsimp only [B_hat', E₂]; simp only [hmem, ↓reduceIte]
            linarith [le_max_left (P₂ (p.1 - q.1) (p.2 - q.2) - (cell2D b.w (p.1 - q.1) (p.2 - q.2) : ℝ) / (unit40 : ℝ)) 0]
          · rw [hP₂.supp _ _ hmem]
            exact add_nonneg (hB'_nn _ _) (le_max_right _ _)
        nlinarith [hP₂.nonneg (p.1 - q.1) (p.2 - q.2), hA'_nn q.1 q.2]
      · simp
    have hnn1 : 0 ≤ conv2D E₁ P₂ A₁ K₁ p.1 p.2 :=
      Finset.sum_nonneg fun q _ => by split_ifs; exact mul_nonneg (le_max_right _ _) (hP₂.nonneg _ _); exact le_rfl
    have hnn2 : 0 ≤ conv2D A_hat' E₂ A₁ K₁ p.1 p.2 :=
      Finset.sum_nonneg fun q _ => by split_ifs; exact mul_nonneg (hA'_nn _ _) (le_max_right _ _); exact le_rfl
    exact max_le (by linarith [le_max_left (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0])
      (by linarith [le_max_right (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0])
  have hterm1 := mulHi2D_term1_bound (A₁ := A₁) (K₁ := K₁) (A₂ := A₂) (K₂ := K₂)
    (aOff := aOff) (aLenNew := aLenNew) ha.1 hb.1 ha.2.1 hb.2.1 hs_eq hnowrap hkfit
  have hterm2 := mulHi2D_term2_bound hP₂ ha
  have hterm3 := mulHi2D_term3_bound hP₂ ha hb
  set prod := a.w.val * b.w.val
  set fullMask := (boxMask86 a.w.stride aLenNew kLenNew * (base86 - 1)) <<< (86 * (aOff * a.w.stride + kOff))
  set droppedProd := prod - (prod &&& fullMask)
  set keptShifted := (prod >>> (86 * (aOff * a.w.stride + kOff))) &&& (boxMask86 a.w.stride aLenNew kLenNew * (base86 - 1))
  have hdropped_fast : droppedProd % (base86 - 1) =
      a.w.val % (base86 - 1) * (b.w.val % (base86 - 1)) - keptShifted % (base86 - 1) := by
    set s := a.w.stride
    have hs : 0 < s := ha.1.1
    have hks : kLenNew ≤ s := by omega
    set sh := aOff * s + kOff
    set N := (a.w.aLen + b.w.aLen) * s
    have hnc : ∀ j, conv base86 a.w.val b.w.val j < base86 := fun j =>
      lt_of_le_of_lt ((conv_le_sumDigits_mul ha.1 hb.1 j).trans (Nat.mul_le_mul ha.2.1 hb.2.1)) (by decide)
    have hprod_lt : prod < base86 ^ N := by
      have h1 := Nat.mul_lt_mul'' ha.1.2.2.1 hb.1.2.2.1
      rw [← hs_eq, ← pow_add, ← Nat.add_mul] at h1; exact h1
    have hprod_sum_eq : ∑ j ∈ Finset.range N, digit base86 prod j = sumDigits2D a.w * sumDigits2D b.w :=
      sumDigits_mul_eq ha.1 hb.1 hs_eq hnc
    have hprod_sum_lt : ∑ j ∈ Finset.range N, digit base86 prod j < base86 - 1 := by
      rw [hprod_sum_eq]
      exact lt_of_le_of_lt (Nat.mul_le_mul ha.2.1 hb.2.1) (by decide)
    have hsumA_eq : a.w.val % (base86 - 1) = sumDigits2D a.w :=
      sumDigits2D_eq_mod ha.1 (lt_of_le_of_lt ha.2.1 (by decide))
    have hsumB_eq : b.w.val % (base86 - 1) = sumDigits2D b.w :=
      sumDigits2D_eq_mod hb.1 (lt_of_le_of_lt hb.2.1 (by decide))
    have hfullMask_01 : ∀ j, digit base86 fullMask j = 0 ∨ digit base86 fullMask j = base86 - 1 := fun j => by
      rw [mulHi2D_fullMask_digit (aLenNew := aLenNew) (sh := sh) hs hks]; split_ifs <;> simp
    have hkeptProd_dig : ∀ j, digit base86 (prod &&& fullMask) j =
        if digit base86 fullMask j = 0 then 0 else digit base86 prod j := fun j => by
      rw [show base86 = 2 ^ 86 from rfl, digit_and_two_pow]
      rcases hfullMask_01 j with h0 | h1
      · rw [show (2 ^ 86 : ℕ) = base86 from rfl, h0]; simp
      · rw [show (2 ^ 86 : ℕ) = base86 from rfl, h1]
        simp only [show base86 = 2 ^ 86 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hdropped_lt : droppedProd < base86 ^ N := lt_of_le_of_lt (Nat.sub_le prod _) hprod_lt
    have hkeptProd_lt : prod &&& fullMask < base86 ^ N := lt_of_le_of_lt Nat.and_le_left hprod_lt
    have hkept_sum_le : ∑ j ∈ Finset.range N, digit base86 (prod &&& fullMask) j ≤
        ∑ j ∈ Finset.range N, digit base86 prod j :=
      Finset.sum_le_sum fun j _ => by rw [hkeptProd_dig]; split_ifs <;> omega
    have hdrop_sum_eq : ∑ j ∈ Finset.range N, digit base86 droppedProd j +
        ∑ j ∈ Finset.range N, digit base86 (prod &&& fullMask) j =
        ∑ j ∈ Finset.range N, digit base86 prod j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [digit_sub_mask86 hfullMask_01, hkeptProd_dig]; split_ifs <;> omega
    have hdrop_mod : droppedProd % (base86 - 1) = ∑ j ∈ Finset.range N, digit base86 droppedProd j :=
      (sum_digits_eq_mod (by decide) hdropped_lt (lt_of_le_of_lt (by omega) hprod_sum_lt)).symm
    have hkeptProd_mod : (prod &&& fullMask) % (base86 - 1) =
        ∑ j ∈ Finset.range N, digit base86 (prod &&& fullMask) j :=
      (sum_digits_eq_mod (by decide) hkeptProd_lt (lt_of_le_of_lt hkept_sum_le hprod_sum_lt)).symm
    have hkept_shift_eq : keptShifted = (prod &&& fullMask) >>> (86 * sh) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [keptShifted, fullMask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
        ge_iff_le, sh, s]
      have hge : 86 * (aOff * a.w.stride + kOff) ≤ 86 * (aOff * a.w.stride + kOff) + k := by omega
      have hsub : 86 * (aOff * a.w.stride + kOff) + k - 86 * (aOff * a.w.stride + kOff) = k := by omega
      simp [hge, hsub]
    have hkept_mul_eq : prod &&& fullMask = keptShifted * base86 ^ sh := by
      have hdiv : ∀ j < 86 * sh, (prod &&& fullMask).testBit j = false := fun j hj => by
        simp only [fullMask, Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le]
        have hnot : ¬ (86 * (aOff * a.w.stride + kOff) ≤ j) := by dsimp [sh, s] at hj; omega
        simp [hnot]
      have hmod0 : (prod &&& fullMask) % 2 ^ (86 * sh) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hk : k < 86 * sh
        · simp [hk, hdiv k hk]
        · simp [hk]
      rw [hkept_shift_eq, Nat.shiftRight_eq_div_pow, base86, ← pow_mul]
      have := Nat.div_add_mod (prod &&& fullMask) (2 ^ (86 * sh))
      rw [hmod0, add_zero, mul_comm] at this; exact this.symm
    have hmod_kept : (prod &&& fullMask) % (base86 - 1) = keptShifted % (base86 - 1) := by
      rw [hkept_mul_eq]
      have hpow1 : base86 ^ sh ≡ 1 [MOD base86 - 1] := by
        have hb : base86 ≡ 1 [MOD base86 - 1] := by decide
        simpa using hb.pow sh
      have hmul : keptShifted * base86 ^ sh ≡ keptShifted * 1 [MOD base86 - 1] :=
        Nat.ModEq.mul_left keptShifted hpow1
      simpa [Nat.ModEq] using hmul
    rw [hdrop_mod, hsumA_eq, hsumB_eq, ← hmod_kept, hkeptProd_mod, ← hprod_sum_eq]
    omega
  calc ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂), max (conv2D P₁ P₂ A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0
      ≤ ∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂),
          (max (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0 +
          conv2D E₁ P₂ A₁ K₁ p.1 p.2 + conv2D A_hat' E₂ A₁ K₁ p.1 p.2) :=
        Finset.sum_le_sum hpt
    _ = (∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂), max (conv2D A_hat' B_hat' A₁ K₁ p.1 p.2 - C_hat p.1 p.2) 0) +
        (∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂), conv2D E₁ P₂ A₁ K₁ p.1 p.2) +
        (∑ p ∈ box2D (A₁ + A₂) (K₁ + K₂), conv2D A_hat' E₂ A₁ K₁ p.1 p.2) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (((droppedProd % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) +
        (a.edrop : ℝ) / (unit40 : ℝ) +
        (((a.w.val % (base86 - 1) * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((mulHi2D a b aOff aLenNew kOff kLenNew).edrop : ℝ) / (unit40 : ℝ) := by
        rw [hdropped_fast]
        change (((a.w.val % (base86 - 1) * (b.w.val % (base86 - 1)) - keptShifted % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) +
            (a.edrop : ℝ) / (unit40 : ℝ) +
            (((a.w.val % (base86 - 1) * b.edrop + unit40 - 1) / unit40 : ℕ) : ℝ) / (unit40 : ℝ) =
          (((a.edrop + (a.w.val % (base86 - 1) * b.edrop + unit40 - 1) / unit40 +
            (a.w.val % (base86 - 1) * (b.w.val % (base86 - 1)) - keptShifted % (base86 - 1) + unit40 - 1) / unit40 : ℕ) : ℝ)) / (unit40 : ℝ)
        push_cast; ring

/-! ### Dyadic-to-`unit40` Conversion and Direct Binomial Bin Leaves -/

/-- Exact floor `⌊d * 2^40⌋` as a `ℕ`. -/
def Dyad.toUnit40Lo (d : Dyad) : ℕ :=
  let e' := d.e + 40
  if 0 ≤ e' then d.m <<< e'.toNat else d.m >>> (-e').toNat

/-- Exact ceiling `⌈d * 2^40⌉` as a `ℕ`. -/
def Dyad.toUnit40Hi (d : Dyad) : ℕ :=
  let e' := d.e + 40
  if 0 ≤ e' then d.m <<< e'.toNat
  else
    let s := (-e').toNat
    (d.m + (1 <<< s) - 1) >>> s

lemma Dyad.toUnit40Lo_le (d : Dyad) : (d.toUnit40Lo : ℝ) ≤ (unit40 : ℝ) * d.val := by
  unfold Dyad.toUnit40Lo Dyad.val unit40
  dsimp only
  rw [Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with he
  · have heq : d.e + 40 = ((d.e + 40).toNat : ℤ) := (Int.toNat_of_nonneg he).symm
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (40 : ℕ) * ((d.m : ℝ) * (2 : ℝ) ^ d.e) = (d.m : ℝ) * (2 : ℝ) ^ (d.e + 40).toNat := by
      have h1 : (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ d.e = (2 : ℝ) ^ ((40 : ℤ) + d.e) := by
        rw [← zpow_natCast (2 : ℝ) 40, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      rw [mul_left_comm, h1, add_comm (40 : ℤ) d.e, heq, zpow_natCast, Int.toNat_natCast]
    rw [hpow]
  · push Not at he
    have heq : -((-(d.e + 40)).toNat : ℤ) = d.e + 40 := by omega
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : (2 : ℝ) ^ (40 : ℕ) * ((d.m : ℝ) * (2 : ℝ) ^ d.e) = (d.m : ℝ) / (2 : ℝ) ^ (-(d.e + 40)).toNat := by
      have h1 : (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ d.e = (2 : ℝ) ^ ((40 : ℤ) + d.e) := by
        rw [← zpow_natCast (2 : ℝ) 40, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      rw [mul_left_comm, h1, add_comm (40 : ℤ) d.e, ← heq, zpow_neg, zpow_natCast, div_eq_mul_inv, neg_neg, Int.toNat_natCast]
    rw [hpow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(d.e + 40)).toNat)]
    exact_mod_cast Nat.div_mul_le_self d.m (2 ^ (-(d.e + 40)).toNat)

lemma Dyad.le_toUnit40Hi (d : Dyad) : (unit40 : ℝ) * d.val ≤ (d.toUnit40Hi : ℝ) := by
  unfold Dyad.toUnit40Hi Dyad.val unit40
  dsimp only
  rw [Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with he
  · have heq : d.e + 40 = ((d.e + 40).toNat : ℤ) := (Int.toNat_of_nonneg he).symm
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (40 : ℕ) * ((d.m : ℝ) * (2 : ℝ) ^ d.e) = (d.m : ℝ) * (2 : ℝ) ^ (d.e + 40).toNat := by
      have h1 : (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ d.e = (2 : ℝ) ^ ((40 : ℤ) + d.e) := by
        rw [← zpow_natCast (2 : ℝ) 40, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      rw [mul_left_comm, h1, add_comm (40 : ℤ) d.e, heq, zpow_natCast, Int.toNat_natCast]
    rw [hpow]
  · push Not at he
    have heq : -((-(d.e + 40)).toNat : ℤ) = d.e + 40 := by omega
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hpow : (2 : ℝ) ^ (40 : ℕ) * ((d.m : ℝ) * (2 : ℝ) ^ d.e) = (d.m : ℝ) / (2 : ℝ) ^ (-(d.e + 40)).toNat := by
      have h1 : (2 : ℝ) ^ (40 : ℕ) * (2 : ℝ) ^ d.e = (2 : ℝ) ^ ((40 : ℤ) + d.e) := by
        rw [← zpow_natCast (2 : ℝ) 40, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      rw [mul_left_comm, h1, add_comm (40 : ℤ) d.e, ← heq, zpow_neg, zpow_natCast, div_eq_mul_inv, neg_neg, Int.toNat_natCast]
    rw [hpow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(d.e + 40)).toNat)]
    have hceil : d.m ≤ ((d.m + 2 ^ (-(d.e + 40)).toNat - 1) / 2 ^ (-(d.e + 40)).toNat) * 2 ^ (-(d.e + 40)).toNat := by
      have hpos : 0 < 2 ^ (-(d.e + 40)).toNat := by positivity
      have := Nat.lt_div_mul_add hpos (a := d.m + 2 ^ (-(d.e + 40)).toNat - 1)
      omega
    exact_mod_cast hceil

/-- Single-bin 2D binomial distribution `(W, W * d)` with `W ~ Binomial(c, q)`. -/
def binDist (q : ℝ) (d : ℤ) (c : ℕ) (a : ℕ) (k : ℤ) : ℝ :=
  if a ≤ c ∧ k = (a : ℤ) * d then (c.choose a : ℝ) * q ^ a * (1 - q) ^ (c - a) else 0

lemma binDist_dist {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℤ) (c : ℕ) :
    Dist2D (binDist q d c) c (c * d.natAbs) where
  nonneg a k := by
    unfold binDist; split_ifs
    · have : 0 ≤ 1 - q := by linarith
      positivity
    · exact le_rfl
  supp a k hnot := by
    unfold binDist; split_ifs with h
    · exfalso; apply hnot
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have habs : |(a : ℤ) * d| ≤ ((c * d.natAbs : ℕ) : ℤ) := by
        rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast h.1) (by rw [Int.natCast_natAbs])
          (abs_nonneg _) (Nat.cast_nonneg _)
      have h1 := abs_le.mp habs
      exact ⟨by omega, by rw [h.2]; exact h1.1, by rw [h.2]; exact h1.2⟩
    · rfl
  sum_one := by
    unfold binDist
    let f : ℕ → ℕ × ℤ := fun a => (a, (a : ℤ) * d)
    have hf_inj : Function.Injective f := fun a₁ a₂ h => congrArg Prod.fst h
    have hsub : (Finset.range (c + 1)).image f ⊆ box2D c (c * d.natAbs) := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      have ha' : a ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, f]
      have habs : |(a : ℤ) * d| ≤ ((c * d.natAbs : ℕ) : ℤ) := by
        rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast ha') (by rw [Int.natCast_natAbs])
          (abs_nonneg _) (Nat.cast_nonneg _)
      have h1 := abs_le.mp habs
      exact ⟨by omega, h1.1, h1.2⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
      have hc : ∀ a ∈ Finset.range (c + 1),
          (if (f a).1 ≤ c ∧ (f a).2 = ((f a).1 : ℤ) * d then
            (c.choose (f a).1 : ℝ) * q ^ (f a).1 * (1 - q) ^ (c - (f a).1) else 0) =
          q ^ a * (1 - q) ^ (c - a) * (c.choose a : ℝ) := fun a ha => by
        have ha' : a ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        simp only [f, ha', and_self, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hc, ← add_pow, add_sub_cancel, one_pow]
    · intro p _ hnot
      split_ifs with h
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext rfl h.2.symm
      · rfl

/-- Iterative `Nat.choose c a` step: avoids exponential recursion in `decide +kernel`. -/
def combIter (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => combIter c a * (c - a) / (a + 1)

lemma combIter_eq_choose (c a : ℕ) : combIter c a = Nat.choose c a := by
  induction a with
  | zero => simp [combIter]
  | succ a ih =>
    simp only [combIter, ih]
    have h := Nat.choose_succ_right_eq c a
    -- `c.choose a * (c - a) = c.choose (a + 1) * (a + 1)`
    rw [mul_comm (c.choose (a + 1)) (a + 1)] at h
    rw [← h, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]

/-- Build `[cur * q^(rem - 1), ..., cur * q, cur]` (rounded down) in `O(rem)` multiplications. -/
def powRevLo (p : ℕ) (q : Dyad) : ℕ → Dyad → List Dyad → List Dyad
  | 0, _, acc => acc
  | rem + 1, cur, acc => powRevLo p q rem (cur.mulLo p q) (cur :: acc)

/-- Build `[cur * q^(rem - 1), ..., cur * q, cur]` (rounded up) in `O(rem)` multiplications. -/
def powRevHi (p : ℕ) (q : Dyad) : ℕ → Dyad → List Dyad → List Dyad
  | 0, _, acc => acc
  | rem + 1, cur, acc => powRevHi p q rem (cur.mulHi p q) (cur :: acc)

lemma powRevLo_spec (p : ℕ) {q : Dyad} {r : ℝ} (hr : 0 ≤ r) (hq : q.val ≤ r) :
    ∀ (rem k : ℕ) (cur : Dyad) (acc : List Dyad),
      acc.length ≤ k →
      cur.val ≤ r ^ k →
      (∀ j < acc.length, (acc.getD j Dyad.zero).val ≤ r ^ (k - 1 - j)) →
      let res := powRevLo p q rem cur acc
      res.length = rem + acc.length ∧
      ∀ j < rem + acc.length, (res.getD j Dyad.zero).val ≤ r ^ (k + rem - 1 - j)
  | 0, k, cur, acc, _, _, hacc => ⟨by simp [powRevLo], fun j hj => by
      have hj' : j < acc.length := by simpa using hj
      simpa [powRevLo] using hacc j hj'⟩
  | rem + 1, k, cur, acc, hlen, hcur, hacc => by
    unfold powRevLo
    have hcur' : (cur.mulLo p q).val ≤ r ^ (k + 1) := by
      rw [pow_succ]
      exact (Dyad.val_mulLo_le p cur q).trans (mul_le_mul hcur hq q.val_nonneg (pow_nonneg hr k))
    have hacc' : ∀ j < (cur :: acc).length, ((cur :: acc).getD j Dyad.zero).val ≤ r ^ ((k + 1) - 1 - j) := by
      intro j hj
      cases j with
      | zero => simpa using hcur
      | succ j' =>
        have hj' : j' < acc.length := by simpa using hj
        rw [show k + 1 - 1 - (j' + 1) = k - 1 - j' by omega]
        simpa using hacc j' hj'
    obtain ⟨hl, hb⟩ := powRevLo_spec p hr hq rem (k + 1) (cur.mulLo p q) (cur :: acc) (by simpa using hlen) hcur' hacc'
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl, fun j hj => ?_⟩
    have hj' : j < rem + (cur :: acc).length := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
    have := hb j hj'
    rwa [show k + 1 + rem - 1 - j = k + (rem + 1) - 1 - j by omega] at this

lemma powRevHi_spec (p : ℕ) {q : Dyad} {r : ℝ} (hr : 0 ≤ r) (hq : r ≤ q.val) :
    ∀ (rem k : ℕ) (cur : Dyad) (acc : List Dyad),
      acc.length ≤ k →
      r ^ k ≤ cur.val →
      (∀ j < acc.length, r ^ (k - 1 - j) ≤ (acc.getD j Dyad.zero).val) →
      let res := powRevHi p q rem cur acc
      res.length = rem + acc.length ∧
      ∀ j < rem + acc.length, r ^ (k + rem - 1 - j) ≤ (res.getD j Dyad.zero).val
  | 0, k, cur, acc, _, _, hacc => ⟨by simp [powRevHi], fun j hj => by
      have hj' : j < acc.length := by simpa using hj
      simpa [powRevHi] using hacc j hj'⟩
  | rem + 1, k, cur, acc, hlen, hcur, hacc => by
    unfold powRevHi
    have hcur' : r ^ (k + 1) ≤ (cur.mulHi p q).val := by
      rw [pow_succ]
      exact (mul_le_mul hcur hq hr cur.val_nonneg).trans (Dyad.val_le_mulHi p cur q)
    have hacc' : ∀ j < (cur :: acc).length, r ^ ((k + 1) - 1 - j) ≤ ((cur :: acc).getD j Dyad.zero).val := by
      intro j hj
      cases j with
      | zero => simpa using hcur
      | succ j' =>
        have hj' : j' < acc.length := by simpa using hj
        rw [show k + 1 - 1 - (j' + 1) = k - 1 - j' by omega]
        simpa using hacc j' hj'
    obtain ⟨hl, hb⟩ := powRevHi_spec p hr hq rem (k + 1) (cur.mulHi p q) (cur :: acc) (by simpa using hlen) hcur' hacc'
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl, fun j hj => ?_⟩
    have hj' : j < rem + (cur :: acc).length := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
    have := hb j hj'
    rwa [show k + 1 + rem - 1 - j = k + (rem + 1) - 1 - j by omega] at this

/-- Incremental lower-bound binomial leaf loop (no redundant `Hi` work, `O(m)` Dyad ops). -/
def binLeafLoLoop (c : ℕ) (d k0 : ℤ) (s : ℕ) (qLo : Dyad) :
    ℕ → ℕ → Dyad → List Dyad → ℕ → ℕ
  | _, _, _, [], valLo => valLo
  | a, comb, qPowLo, ompLo :: rest, valLo =>
    let pLo := (((Dyad.ofNat comb).mulLo 56 qPowLo).mulLo 56 ompLo).toUnit40Lo
    let dk := ((a : ℤ) * d - k0).toNat
    let sh := 86 * (a * s + dk)
    binLeafLoLoop c d k0 s qLo (a + 1) (comb * (c - a) / (a + 1)) (qPowLo.mulLo 56 qLo) rest
      (valLo + (pLo <<< sh))

/-- Incremental upper-bound binomial leaf loop (`O(m)` Dyad ops). -/
def binLeafHiLoop (c : ℕ) (d k0 : ℤ) (s : ℕ) (qLo qHi : Dyad) :
    ℕ → ℕ → Dyad → Dyad → List Dyad → List Dyad → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ)
  | _, _, _, _, [], _, valHi, sumLo, sumHi => (valHi, sumLo, sumHi)
  | _, _, _, _, _, [], valHi, sumLo, sumHi => (valHi, sumLo, sumHi)
  | a, comb, qPowLo, qPowHi, ompLo :: restLo, ompHi :: restHi, valHi, sumLo, sumHi =>
    let combD := Dyad.ofNat comb
    let pLo := ((combD.mulLo 56 qPowLo).mulLo 56 ompLo).toUnit40Lo
    let pHi := ((combD.mulHi 56 qPowHi).mulHi 56 ompHi).toUnit40Hi
    let dk := ((a : ℤ) * d - k0).toNat
    let sh := 86 * (a * s + dk)
    binLeafHiLoop c d k0 s qLo qHi (a + 1) (comb * (c - a) / (a + 1))
      (qPowLo.mulLo 56 qLo) (qPowHi.mulHi 56 qHi) restLo restHi
      (valHi + (pHi <<< sh)) (sumLo + pLo) (sumHi + pHi)

/-- Direct binomial leaf (lower bound) for bin with shift `d = v - slope` and multiplicity `c`. -/
def binLeafLo2D (d : ℤ) (c wMax : ℕ) (qLo _qHi ompLo _ompHi : Dyad) : Win2D :=
  let m := min c wMax
  let aLen := m + 1
  let k0 : ℤ := if 0 ≤ d then 0 else (m : ℤ) * d
  let kLen := m * d.natAbs + 1
  let ompLoList := powRevLo 56 ompLo aLen (Dyad.powLoAux 56 16 ompLo (c - m)) []
  let valLo := binLeafLoLoop c d k0 kLen qLo 0 1 Dyad.one ompLoList 0
  ⟨0, aLen, k0, kLen, kLen, valLo⟩

/-- Direct binomial leaf (upper bound) for bin with shift `d = v - slope` and multiplicity `c`. -/
def binLeafHi2D (d : ℤ) (c wMax : ℕ) (qLo qHi ompLo ompHi : Dyad) : Option Win2DU :=
  let m := min c wMax
  let aLen := m + 1
  let k0 : ℤ := if 0 ≤ d then 0 else (m : ℤ) * d
  let kLen := m * d.natAbs + 1
  let ompLoList := powRevLo 56 ompLo aLen (Dyad.powLoAux 56 16 ompLo (c - m)) []
  let ompHiList := powRevHi 56 ompHi aLen (Dyad.powHiAux 56 16 ompHi (c - m)) []
  let (valHi, sumLo, sumHi) :=
    binLeafHiLoop c d k0 kLen qLo qHi 0 1 Dyad.one Dyad.one ompLoList ompHiList 0 0 0
  if sumHi ≤ 2 * unit40 then
    some ⟨⟨0, aLen, k0, kLen, kLen, valHi⟩, unit40 - min unit40 sumLo⟩
  else none

lemma binLeafLoLoop_spec {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {qLo : Dyad} (hqLo : qLo.val ≤ q)
    (c : ℕ) (d k0 : ℤ) (s : ℕ) :
    ∀ (ompLoList : List Dyad) (a comb : ℕ) (qPowLo : Dyad) (valLo : ℕ),
      comb = Nat.choose c a →
      qPowLo.val ≤ q ^ a →
      (∀ i < ompLoList.length, (ompLoList.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (a + i))) →
      ∃ termLo : ℕ → ℕ,
        (∀ i < ompLoList.length,
          (termLo i : ℝ) ≤ (unit40 : ℝ) * ((c.choose (a + i) : ℝ) * q ^ (a + i) * (1 - q) ^ (c - (a + i)))) ∧
        binLeafLoLoop c d k0 s qLo a comb qPowLo ompLoList valLo =
          valLo + ∑ i ∈ Finset.range ompLoList.length,
            termLo i <<< (86 * ((a + i) * s + (((a + i : ℕ) : ℤ) * d - k0).toNat))
  | [], a, comb, qPowLo, valLo, _, _, _ => ⟨fun _ => 0, fun _ hi => by simp at hi, by simp [binLeafLoLoop]⟩
  | ompLo :: rest, a, comb, qPowLo, valLo, hcomb, hqPow, homp => by
    unfold binLeafLoLoop
    set pLo := (((Dyad.ofNat comb).mulLo 56 qPowLo).mulLo 56 ompLo).toUnit40Lo
    have hnext : comb * (c - a) / (a + 1) = Nat.choose c (a + 1) := by
      rw [hcomb]
      have h := Nat.choose_succ_right_eq c a
      rw [mul_comm (c.choose (a + 1)) (a + 1)] at h
      rw [← h, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
    have hqPow' : (qPowLo.mulLo 56 qLo).val ≤ q ^ (a + 1) := by
      rw [pow_succ]
      exact (Dyad.val_mulLo_le 56 qPowLo qLo).trans (mul_le_mul hqPow hqLo qLo.val_nonneg (pow_nonneg hq0 a))
    have homp' : ∀ i < rest.length, (rest.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (a + 1 + i)) := fun i hi => by
      have := homp (i + 1) (by simpa using hi)
      simpa [show a + (i + 1) = a + 1 + i by omega] using this
    obtain ⟨tRest, htRest, hval⟩ := binLeafLoLoop_spec hq0 hq1 hqLo c d k0 s rest (a + 1)
      (comb * (c - a) / (a + 1)) (qPowLo.mulLo 56 qLo)
      (valLo + (pLo <<< (86 * (a * s + ((a : ℤ) * d - k0).toNat)))) hnext hqPow' homp'
    refine ⟨fun i => match i with | 0 => pLo | i' + 1 => tRest i', ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := Dyad.toUnit40Lo_le (((Dyad.ofNat comb).mulLo 56 qPowLo).mulLo 56 ompLo)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have h2 := Dyad.val_mulLo_le 56 ((Dyad.ofNat comb).mulLo 56 qPowLo) ompLo
        have h3 := Dyad.val_mulLo_le 56 (Dyad.ofNat comb) qPowLo
        have hof : (Dyad.ofNat comb).val = (c.choose a : ℝ) := by simp [Dyad.ofNat, Dyad.val, hcomb]
        have h0 := homp 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero] at h0
        calc _ ≤ ((Dyad.ofNat comb).mulLo 56 qPowLo).val * ompLo.val := h2
          _ ≤ ((c.choose a : ℝ) * q ^ a) * (1 - q) ^ (c - a) :=
              mul_le_mul (h3.trans (by rw [hof]; exact mul_le_mul_of_nonneg_left hqPow (Nat.cast_nonneg _)))
                h0 ompLo.val_nonneg (by positivity)
      | succ i' =>
        have hi' : i' < rest.length := by simpa using hi
        simpa [show a + (i' + 1) = a + 1 + i' by omega] using htRest i' hi'
    · rw [hval, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have hc : ∑ x ∈ Finset.range rest.length,
          tRest x <<< (86 * ((a + (x + 1)) * s + (((a + (x + 1) : ℕ) : ℤ) * d - k0).toNat)) =
          ∑ x ∈ Finset.range rest.length,
          tRest x <<< (86 * ((a + 1 + x) * s + (((a + 1 + x : ℕ) : ℤ) * d - k0).toNat)) :=
        Finset.sum_congr rfl fun x _ => by rw [show a + (x + 1) = a + 1 + x by omega]
      dsimp only; rw [hc]; ac_rfl

lemma binLeafHiLoop_spec {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {qLo qHi : Dyad} (hqLo : qLo.val ≤ q) (hqHi : q ≤ qHi.val)
    (c : ℕ) (d k0 : ℤ) (s : ℕ) :
    ∀ (ompLoList ompHiList : List Dyad) (a comb : ℕ) (qPowLo qPowHi : Dyad) (valHi sumLo sumHi : ℕ),
      ompLoList.length = ompHiList.length →
      comb = Nat.choose c a →
      qPowLo.val ≤ q ^ a →
      q ^ a ≤ qPowHi.val →
      (∀ i < ompLoList.length, (ompLoList.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (a + i))) →
      (∀ i < ompHiList.length, (1 - q) ^ (c - (a + i)) ≤ (ompHiList.getD i Dyad.zero).val) →
      ∃ (termLo termHi : ℕ → ℕ),
        (∀ i < ompLoList.length,
          (termLo i : ℝ) ≤ (unit40 : ℝ) * ((c.choose (a + i) : ℝ) * q ^ (a + i) * (1 - q) ^ (c - (a + i)))) ∧
        (∀ i < ompLoList.length,
          (unit40 : ℝ) * ((c.choose (a + i) : ℝ) * q ^ (a + i) * (1 - q) ^ (c - (a + i))) ≤ (termHi i : ℝ)) ∧
        let res := binLeafHiLoop c d k0 s qLo qHi a comb qPowLo qPowHi ompLoList ompHiList valHi sumLo sumHi
        res.1 = valHi + ∑ i ∈ Finset.range ompLoList.length,
          termHi i <<< (86 * ((a + i) * s + (((a + i : ℕ) : ℤ) * d - k0).toNat)) ∧
        res.2.1 = sumLo + ∑ i ∈ Finset.range ompLoList.length, termLo i ∧
        res.2.2 = sumHi + ∑ i ∈ Finset.range ompLoList.length, termHi i
  | [], [], a, comb, qPowLo, qPowHi, valHi, sumLo, sumHi, _, _, _, _, _, _ =>
    ⟨fun _ => 0, fun _ => 0, fun _ hi => by simp at hi, fun _ hi => by simp at hi, by simp [binLeafHiLoop]⟩
  | [], _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | ompLo :: restLo, ompHi :: restHi, a, comb, qPowLo, qPowHi, valHi, sumLo, sumHi,
      hlen, hcomb, hqPowLo, hqPowHi, hompLo, hompHi => by
    unfold binLeafHiLoop
    set pLo := (((Dyad.ofNat comb).mulLo 56 qPowLo).mulLo 56 ompLo).toUnit40Lo
    set pHi := (((Dyad.ofNat comb).mulHi 56 qPowHi).mulHi 56 ompHi).toUnit40Hi
    have hnext : comb * (c - a) / (a + 1) = Nat.choose c (a + 1) := by
      rw [hcomb]
      have h := Nat.choose_succ_right_eq c a
      rw [mul_comm (c.choose (a + 1)) (a + 1)] at h
      rw [← h, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
    have hqPowLo' : (qPowLo.mulLo 56 qLo).val ≤ q ^ (a + 1) := by
      rw [pow_succ]
      exact (Dyad.val_mulLo_le 56 qPowLo qLo).trans (mul_le_mul hqPowLo hqLo qLo.val_nonneg (pow_nonneg hq0 a))
    have hqPowHi' : q ^ (a + 1) ≤ (qPowHi.mulHi 56 qHi).val := by
      rw [pow_succ]
      exact (mul_le_mul hqPowHi hqHi hq0 qPowHi.val_nonneg).trans (Dyad.val_le_mulHi 56 qPowHi qHi)
    have hompLo' : ∀ i < restLo.length, (restLo.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (a + 1 + i)) := fun i hi => by
      have := hompLo (i + 1) (by simpa using hi)
      simpa [show a + (i + 1) = a + 1 + i by omega] using this
    have hompHi' : ∀ i < restHi.length, (1 - q) ^ (c - (a + 1 + i)) ≤ (restHi.getD i Dyad.zero).val := fun i hi => by
      have := hompHi (i + 1) (by simpa using hi)
      simpa [show a + (i + 1) = a + 1 + i by omega] using this
    obtain ⟨tLoR, tHiR, htLoR, htHiR, h1, h2, h3⟩ :=
      binLeafHiLoop_spec hq0 hq1 hqLo hqHi c d k0 s restLo restHi (a + 1)
        (comb * (c - a) / (a + 1)) (qPowLo.mulLo 56 qLo) (qPowHi.mulHi 56 qHi)
        (valHi + (pHi <<< (86 * (a * s + ((a : ℤ) * d - k0).toNat))))
        (sumLo + pLo) (sumHi + pHi)
        (by simpa using hlen) hnext hqPowLo' hqPowHi' hompLo' hompHi'
    refine ⟨fun i => match i with | 0 => pLo | i' + 1 => tLoR i',
            fun i => match i with | 0 => pHi | i' + 1 => tHiR i', ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have h1' := Dyad.toUnit40Lo_le (((Dyad.ofNat comb).mulLo 56 qPowLo).mulLo 56 ompLo)
        refine h1'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have h2' := Dyad.val_mulLo_le 56 ((Dyad.ofNat comb).mulLo 56 qPowLo) ompLo
        have h3' := Dyad.val_mulLo_le 56 (Dyad.ofNat comb) qPowLo
        have hof : (Dyad.ofNat comb).val = (c.choose a : ℝ) := by simp [Dyad.ofNat, Dyad.val, hcomb]
        have h0 := hompLo 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero] at h0
        calc _ ≤ ((Dyad.ofNat comb).mulLo 56 qPowLo).val * ompLo.val := h2'
          _ ≤ ((c.choose a : ℝ) * q ^ a) * (1 - q) ^ (c - a) :=
              mul_le_mul (h3'.trans (by rw [hof]; exact mul_le_mul_of_nonneg_left hqPowLo (Nat.cast_nonneg _)))
                h0 ompLo.val_nonneg (by positivity)
      | succ i' =>
        have hi' : i' < restLo.length := by simpa using hi
        simpa [show a + (i' + 1) = a + 1 + i' by omega] using htLoR i' hi'
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (Dyad.le_toUnit40Hi _)
        have h2' := Dyad.val_le_mulHi 56 ((Dyad.ofNat comb).mulHi 56 qPowHi) ompHi
        have h3' := Dyad.val_le_mulHi 56 (Dyad.ofNat comb) qPowHi
        have hof : (Dyad.ofNat comb).val = (c.choose a : ℝ) := by simp [Dyad.ofNat, Dyad.val, hcomb]
        have h0 := hompHi 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero] at h0
        have h6 : (c.choose a : ℝ) * q ^ a ≤ ((Dyad.ofNat comb).mulHi 56 qPowHi).val := by
          rw [← hof]; exact (mul_le_mul_of_nonneg_left hqPowHi (Dyad.val_nonneg _)).trans h3'
        have homp0 : 0 ≤ 1 - q := by linarith
        exact (mul_le_mul h6 h0 (by positivity) (Dyad.val_nonneg _)).trans h2'
      | succ i' =>
        have hi' : i' < restLo.length := by simpa using hi
        simpa [show a + (i' + 1) = a + 1 + i' by omega] using htHiR i' hi'
    · rw [h1, List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      have hc : ∑ x ∈ Finset.range restLo.length,
          tHiR x <<< (86 * ((a + (x + 1)) * s + (((a + (x + 1) : ℕ) : ℤ) * d - k0).toNat)) =
          ∑ x ∈ Finset.range restLo.length,
          tHiR x <<< (86 * ((a + 1 + x) * s + (((a + 1 + x : ℕ) : ℤ) * d - k0).toNat)) :=
        Finset.sum_congr rfl fun x _ => by rw [show a + (x + 1) = a + 1 + x by omega]
      dsimp only; rw [hc]; ac_rfl
    · rw [h2, List.length_cons, Finset.sum_range_succ']; dsimp only; ac_rfl
    · rw [h3, List.length_cons, Finset.sum_range_succ']; dsimp only; ac_rfl

/-- Helper: diagonal base-`base86` packing `∑ a < aLen, f a <<< (86 * (a * s + dk a))`. -/
lemma diag_pack_digit {aLen s : ℕ} (hs : 0 < s) {dk f : ℕ → ℕ}
    (hdk : ∀ a < aLen, dk a < s) (hf : ∀ a < aLen, f a < base86) (j : ℕ) :
    digit base86 (∑ a ∈ Finset.range aLen, f a <<< (86 * (a * s + dk a))) j =
      if j / s < aLen ∧ j % s = dk (j / s) then f (j / s) else 0 := by
  have hpoly : (∑ a ∈ Finset.range aLen, f a <<< (86 * (a * s + dk a))) =
      poly (base86 ^ s) aLen (fun a => f a * base86 ^ dk a) := by
    rw [poly_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.shiftLeft_eq, base86, mul_assoc]
    simp only [← pow_mul, ← pow_add]
    congr 2; ring
  have hrow_lt : ∀ a < aLen, f a * base86 ^ dk a < base86 ^ s := fun a ha => by
    have h1 : f a * base86 ^ dk a < base86 * base86 ^ dk a :=
      Nat.mul_lt_mul_of_pos_right (hf a ha) (pow_pos (by decide) _)
    rw [← pow_succ'] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (hdk a ha))
  rw [hpoly]
  set q := j / s
  set r := j % s
  have hj_eq : j = q * s + r := by have := Nat.div_add_mod j s; rw [mul_comm] at this; exact this.symm
  have hr_lt : r < s := Nat.mod_lt j hs
  have hdig_eq : digit base86 (poly (base86 ^ s) aLen (fun a => f a * base86 ^ dk a)) j =
      digit base86 (digit (base86 ^ s) (poly (base86 ^ s) aLen (fun a => f a * base86 ^ dk a)) q) r := by
    unfold digit
    rw [hj_eq, pow_add, mul_comm q s, pow_mul, ← Nat.div_div_eq_div_mul]
    set X := poly (base86 ^ s) aLen (fun a => f a * base86 ^ dk a) / (base86 ^ s) ^ q
    have hdvd : base86 ^ r * base86 ∣ base86 ^ s := by rw [← pow_succ]; exact pow_dvd_pow base86 (by omega)
    rw [← Nat.mod_mul_right_div_self X (base86 ^ r) base86,
      ← Nat.mod_mul_right_div_self (X % base86 ^ s) (base86 ^ r) base86,
      Nat.mod_mod_of_dvd X hdvd]
  rw [hdig_eq, poly_digit (pow_pos (by decide) s) hrow_lt]
  by_cases hq : q < aLen
  · simp only [hq, ↓reduceIte, true_and]
    unfold digit
    by_cases hr : r = dk q
    · rw [hr, ite_eq_left_iff.mpr (fun h => absurd rfl h), Nat.mul_div_cancel _ (pow_pos (by decide : 0 < base86) _), Nat.mod_eq_of_lt (hf q hq)]
    · simp only [hr, ↓reduceIte]
      by_cases hlt : r < dk q
      · have hpow : base86 ^ dk q = base86 ^ r * base86 ^ (dk q - r) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hpow, ← mul_assoc, mul_comm (f q), mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
        have hdvd : base86 ∣ base86 ^ (dk q - r) := dvd_pow_self base86 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
      · push Not at hlt
        have hgt : dk q < r := lt_of_le_of_ne hlt (Ne.symm hr)
        have hlt_pow : f q * base86 ^ dk q < base86 ^ r := by
          have h1 : f q * base86 ^ dk q < base86 * base86 ^ dk q :=
            Nat.mul_lt_mul_of_pos_right (hf q hq) (pow_pos (by decide) _)
          rw [← pow_succ'] at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
        rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod]
  · simp [hq, digit]

lemma binTermLo_le {q : ℝ} {qLo ompLo : Dyad}
    (hqLo : qLo.val ≤ q) (hompLo : ompLo.val ≤ 1 - q)
    {c a : ℕ} (hc : c < 2 ^ 16) (ha : a ≤ c) :
    ((((Dyad.ofNat (c.choose a)).mulLo 56 (Dyad.powLoAux 56 16 qLo a)).mulLo 56
      (Dyad.powLoAux 56 16 ompLo (c - a))).toUnit40Lo : ℝ) ≤
    (unit40 : ℝ) * ((c.choose a : ℝ) * q ^ a * (1 - q) ^ (c - a)) := by
  have h1 := Dyad.toUnit40Lo_le (((Dyad.ofNat (c.choose a)).mulLo 56 (Dyad.powLoAux 56 16 qLo a)).mulLo 56
    (Dyad.powLoAux 56 16 ompLo (c - a)))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h2 := Dyad.val_mulLo_le 56 ((Dyad.ofNat (c.choose a)).mulLo 56 (Dyad.powLoAux 56 16 qLo a))
    (Dyad.powLoAux 56 16 ompLo (c - a))
  have h3 := Dyad.val_mulLo_le 56 (Dyad.ofNat (c.choose a)) (Dyad.powLoAux 56 16 qLo a)
  have h4 : (Dyad.powLoAux 56 16 qLo a).val ≤ q ^ a :=
    (Dyad.val_powLoAux_le 56 16 qLo a (by omega)).trans (pow_le_pow_left₀ qLo.val_nonneg hqLo a)
  have h5 : (Dyad.powLoAux 56 16 ompLo (c - a)).val ≤ (1 - q) ^ (c - a) :=
    (Dyad.val_powLoAux_le 56 16 ompLo (c - a) (by omega)).trans (pow_le_pow_left₀ ompLo.val_nonneg hompLo (c - a))
  have hof : (Dyad.ofNat (c.choose a)).val = (c.choose a : ℝ) := by simp [Dyad.ofNat, Dyad.val]
  have hq0 : 0 ≤ q := qLo.val_nonneg.trans hqLo
  have homp0 : 0 ≤ 1 - q := ompLo.val_nonneg.trans hompLo
  calc _ ≤ ((Dyad.ofNat (c.choose a)).mulLo 56 (Dyad.powLoAux 56 16 qLo a)).val *
            (Dyad.powLoAux 56 16 ompLo (c - a)).val := h2
    _ ≤ ((c.choose a : ℝ) * q ^ a) * (1 - q) ^ (c - a) :=
        mul_le_mul (h3.trans (by rw [hof]; exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)))
          h5 (Dyad.val_nonneg _) (by positivity)

lemma le_binTermHi {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {qHi ompHi : Dyad}
    (hqHi : q ≤ qHi.val) (hompHi : 1 - q ≤ ompHi.val)
    {c a : ℕ} (hc : c < 2 ^ 16) (ha : a ≤ c) :
    (unit40 : ℝ) * ((c.choose a : ℝ) * q ^ a * (1 - q) ^ (c - a)) ≤
    ((((Dyad.ofNat (c.choose a)).mulHi 56 (Dyad.powHiAux 56 16 qHi a)).mulHi 56
      (Dyad.powHiAux 56 16 ompHi (c - a))).toUnit40Hi : ℝ) := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans (Dyad.le_toUnit40Hi _)
  have h2 := Dyad.val_le_mulHi 56 ((Dyad.ofNat (c.choose a)).mulHi 56 (Dyad.powHiAux 56 16 qHi a))
    (Dyad.powHiAux 56 16 ompHi (c - a))
  have h3 := Dyad.val_le_mulHi 56 (Dyad.ofNat (c.choose a)) (Dyad.powHiAux 56 16 qHi a)
  have h4 : q ^ a ≤ (Dyad.powHiAux 56 16 qHi a).val :=
    (pow_le_pow_left₀ hq0 hqHi a).trans (Dyad.val_le_powHiAux 56 16 qHi a (by omega))
  have h5 : (1 - q) ^ (c - a) ≤ (Dyad.powHiAux 56 16 ompHi (c - a)).val :=
    (pow_le_pow_left₀ (by linarith) hompHi (c - a)).trans (Dyad.val_le_powHiAux 56 16 ompHi (c - a) (by omega))
  have hof : (Dyad.ofNat (c.choose a)).val = (c.choose a : ℝ) := by simp [Dyad.ofNat, Dyad.val]
  have h6 : (c.choose a : ℝ) * q ^ a ≤ ((Dyad.ofNat (c.choose a)).mulHi 56 (Dyad.powHiAux 56 16 qHi a)).val := by
    rw [← hof]; exact (mul_le_mul_of_nonneg_left h4 (Dyad.val_nonneg _)).trans h3
  exact (mul_le_mul h6 h5 (by positivity) (Dyad.val_nonneg _)).trans h2

lemma binLeafLo2D_sound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {qLo qHi ompLo ompHi : Dyad} (hqLo : qLo.val ≤ q) (hompLo : ompLo.val ≤ 1 - q)
    (d : ℤ) {c wMax : ℕ} (hc : c < 2 ^ 16) :
    Lower2D (binDist q d c) (binLeafLo2D d c wMax qLo qHi ompLo ompHi) := by
  unfold binLeafLo2D
  set m := min c wMax
  set aLen := m + 1
  set k0 : ℤ := if 0 ≤ d then 0 else (m : ℤ) * d
  set kLen := m * d.natAbs + 1
  have hm_le_c : m ≤ c := min_le_left c wMax
  have hcur_omp : (Dyad.powLoAux 56 16 ompLo (c - m)).val ≤ (1 - q) ^ (c - m) :=
    (Dyad.val_powLoAux_le 56 16 ompLo (c - m) (by omega)).trans
      (pow_le_pow_left₀ ompLo.val_nonneg hompLo (c - m))
  set ompLoList := powRevLo 56 ompLo aLen (Dyad.powLoAux 56 16 ompLo (c - m)) []
  obtain ⟨hlist_len, hlist_bd⟩ := powRevLo_spec 56 (r := 1 - q) (by linarith) hompLo
    aLen (c - m) (Dyad.powLoAux 56 16 ompLo (c - m)) [] (by simp) hcur_omp (fun _ hi => by simp at hi)
  simp only [List.length_nil, Nat.add_zero] at hlist_len hlist_bd
  have hlist_bd' : ∀ i < ompLoList.length, (ompLoList.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (0 + i)) := fun i hi => by
    rw [hlist_len] at hi
    have := hlist_bd i hi
    rwa [show c - m + aLen - 1 - i = c - (0 + i) by omega] at this
  obtain ⟨termLo, hterm_bd, hvalLo⟩ := binLeafLoLoop_spec hq0 hq1 hqLo c d k0 kLen ompLoList 0 1 Dyad.one 0
    (by simp) (by simp [Dyad.one, Dyad.val]) hlist_bd'
  rw [hlist_len, Nat.zero_add] at hvalLo
  simp only [Nat.zero_add] at hterm_bd hvalLo
  have hterm_bd' : ∀ i < aLen, (termLo i : ℝ) ≤ (unit40 : ℝ) * ((c.choose i : ℝ) * q ^ i * (1 - q) ^ (c - i)) := by
    intro i hi; exact hterm_bd i (by rwa [hlist_len])
  have hdk_lt : ∀ a < aLen, ((a : ℤ) * d - k0).toNat < kLen := fun a ha => by
    have ham : a ≤ m := Nat.le_of_lt_succ ha
    dsimp only [k0, kLen]
    split_ifs with hd
    · have : (a : ℤ) * d ≤ (m : ℤ) * (d.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ham) hd
      omega
    · push Not at hd
      have : (a : ℤ) * d - (m : ℤ) * d = ((m - a : ℕ) : ℤ) * (-d) := by
        rw [Nat.cast_sub ham]; ring
      have h2 : ((m - a : ℕ) : ℤ) * (-d) ≤ (m : ℤ) * (d.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg hd]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m a) (by omega)
      omega
  have hterm_le_u : ∀ a < aLen, termLo a ≤ unit40 := fun a ha => by
    have hac : a ≤ c := (Nat.le_of_lt_succ ha).trans (min_le_left c wMax)
    have h1 := hterm_bd' a ha
    have hprob : (c.choose a : ℝ) * q ^ a * (1 - q) ^ (c - a) ≤ 1 := by
      have hsub : binDist q d c a ((a : ℤ) * d) ≤ ∑ p ∈ box2D c (c * d.natAbs), binDist q d c p.1 p.2 := by
        have hmem : (a, (a : ℤ) * d) ∈ box2D c (c * d.natAbs) := by
          simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          have habs : |(a : ℤ) * d| ≤ ((c * d.natAbs : ℕ) : ℤ) := by
            rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
            exact mul_le_mul (by exact_mod_cast hac) (by rw [Int.natCast_natAbs]) (abs_nonneg _) (Nat.cast_nonneg _)
          have h1' : -((c * d.natAbs : ℕ) : ℤ) ≤ (a : ℤ) * d ∧ (a : ℤ) * d ≤ ((c * d.natAbs : ℕ) : ℤ) :=
            abs_le.mp habs
          exact ⟨by omega, h1'.1, h1'.2⟩
        exact Finset.single_le_sum (f := fun p : ℕ × ℤ => binDist q d c p.1 p.2)
          (fun p _ => (binDist_dist hq0 hq1 d c).nonneg p.1 p.2) hmem
      rw [(binDist_dist hq0 hq1 d c).sum_one] at hsub
      simpa [binDist, hac] using hsub
    have hR : (termLo a : ℝ) ≤ (unit40 : ℝ) := h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) unit40])
    exact_mod_cast hR
  have hterm_lt : ∀ a < aLen, termLo a < base86 := fun a ha =>
    lt_of_le_of_lt (hterm_le_u a ha) (by decide)
  have hdig : ∀ j, digit base86 (binLeafLoLoop c d k0 kLen qLo 0 1 Dyad.one ompLoList 0) j =
      if j / kLen < aLen ∧ j % kLen = (((j / kLen : ℕ) : ℤ) * d - k0).toNat then termLo (j / kLen) else 0 := by
    intro j; rw [hvalLo]; exact diag_pack_digit (Nat.succ_pos _) hdk_lt hterm_lt j
  refine ⟨⟨Nat.succ_pos _, le_rfl, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [hvalLo]
    have hpoly : (∑ a ∈ Finset.range aLen, termLo a <<< (86 * (a * kLen + ((a : ℤ) * d - k0).toNat))) =
        poly (base86 ^ kLen) aLen (fun a => termLo a * base86 ^ ((a : ℤ) * d - k0).toNat) := by
      rw [poly_eq_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.shiftLeft_eq, base86, mul_assoc]; simp only [← pow_mul, ← pow_add]; congr 2; ring
    rw [hpoly, mul_comm aLen kLen, pow_mul]
    exact poly_lt (pow_pos (by decide) _) fun a ha => by
      have h1 : termLo a * base86 ^ ((a : ℤ) * d - k0).toNat < base86 * base86 ^ ((a : ℤ) * d - k0).toNat :=
        Nat.mul_lt_mul_of_pos_right (hterm_lt a ha) (pow_pos (by decide) _)
      rw [← pow_succ'] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (hdk_lt a ha))
  · intro j hnot; dsimp only at hnot ⊢
    rw [hdig]; split_ifs with h
    · exfalso; apply hnot; exact ⟨h.1, h.2 ▸ hdk_lt _ h.1⟩
    · rfl
  · intro a k
    unfold cell2D; dsimp only
    by_cases h : 0 ≤ a ∧ a < 0 + aLen ∧ k0 ≤ k ∧ k < k0 + (kLen : ℤ)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Nat.sub_zero]
      have ha_lt : a < aLen := by omega
      have hdk_s : (k - k0).toNat < kLen := by omega
      rw [hdig, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
      by_cases heq : a < aLen ∧ (k - k0).toNat = ((a : ℤ) * d - k0).toNat
      · rw [ite_eq_left_iff.mpr (fun hn => absurd heq hn)]
        have hk_eq : k = (a : ℤ) * d := by
          have h1 : 0 ≤ (a : ℤ) * d - k0 := by
            dsimp only [k0]; split_ifs with hd
            · exact sub_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hd)
            · push Not at hd
              have ham : a ≤ m := Nat.le_of_lt_succ ha_lt
              have : (m : ℤ) * d ≤ (a : ℤ) * d := mul_le_mul_of_nonpos_right (by exact_mod_cast ham) hd.le
              linarith
          omega
        have hac : a ≤ c := (Nat.le_of_lt_succ ha_lt).trans (min_le_left c wMax)
        unfold binDist; simp only [hac, hk_eq, and_self, ↓reduceIte]
        exact hterm_bd' a ha_lt
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp heq), Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) ((binDist_dist hq0 hq1 d c).nonneg a k)
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ((binDist_dist hq0 hq1 d c).nonneg a k)

lemma binLeafHi2D_sound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {qLo qHi ompLo ompHi : Dyad}
    (hqLo : qLo.val ≤ q) (hqHi : q ≤ qHi.val) (hompLo : ompLo.val ≤ 1 - q) (hompHi : 1 - q ≤ ompHi.val)
    (d : ℤ) {c wMax : ℕ} (hc : c < 2 ^ 16)
    {u : Win2DU} (hu : binLeafHi2D d c wMax qLo qHi ompLo ompHi = some u) :
    Upper2D (binDist q d c) c (c * d.natAbs) u := by
  unfold binLeafHi2D at hu
  set m := min c wMax
  set aLen := m + 1
  set k0 : ℤ := if 0 ≤ d then 0 else (m : ℤ) * d
  set kLen := m * d.natAbs + 1
  have hm_le_c : m ≤ c := min_le_left c wMax
  have hcur_ompLo : (Dyad.powLoAux 56 16 ompLo (c - m)).val ≤ (1 - q) ^ (c - m) :=
    (Dyad.val_powLoAux_le 56 16 ompLo (c - m) (by omega)).trans
      (pow_le_pow_left₀ ompLo.val_nonneg hompLo (c - m))
  have hcur_ompHi : (1 - q) ^ (c - m) ≤ (Dyad.powHiAux 56 16 ompHi (c - m)).val :=
    (pow_le_pow_left₀ (by linarith) hompHi (c - m)).trans
      (Dyad.val_le_powHiAux 56 16 ompHi (c - m) (by omega))
  set ompLoList := powRevLo 56 ompLo aLen (Dyad.powLoAux 56 16 ompLo (c - m)) []
  set ompHiList := powRevHi 56 ompHi aLen (Dyad.powHiAux 56 16 ompHi (c - m)) []
  obtain ⟨hlo_len, hlo_bd⟩ := powRevLo_spec 56 (r := 1 - q) (by linarith) hompLo
    aLen (c - m) (Dyad.powLoAux 56 16 ompLo (c - m)) [] (by simp) hcur_ompLo (fun _ hi => by simp at hi)
  obtain ⟨hhi_len, hhi_bd⟩ := powRevHi_spec 56 (r := 1 - q) (by linarith) hompHi
    aLen (c - m) (Dyad.powHiAux 56 16 ompHi (c - m)) [] (by simp) hcur_ompHi (fun _ hi => by simp at hi)
  simp only [List.length_nil, Nat.add_zero] at hlo_len hlo_bd hhi_len hhi_bd
  have hlo_bd' : ∀ i < ompLoList.length, (ompLoList.getD i Dyad.zero).val ≤ (1 - q) ^ (c - (0 + i)) := fun i hi => by
    rw [hlo_len] at hi
    have := hlo_bd i hi
    rwa [show c - m + aLen - 1 - i = c - (0 + i) by omega] at this
  have hhi_bd' : ∀ i < ompHiList.length, (1 - q) ^ (c - (0 + i)) ≤ (ompHiList.getD i Dyad.zero).val := fun i hi => by
    rw [hhi_len] at hi
    have := hhi_bd i hi
    rwa [show c - m + aLen - 1 - i = c - (0 + i) by omega] at this
  obtain ⟨termLo, termHi, htermLo_bd, htermHi_bd, hvalHi, hsumLo, hsumHi⟩ :=
    binLeafHiLoop_spec hq0 hq1 hqLo hqHi c d k0 kLen ompLoList ompHiList 0 1 Dyad.one Dyad.one 0 0 0
      (by rw [hlo_len, hhi_len]) (by simp) (by simp [Dyad.one, Dyad.val]) (by simp [Dyad.one, Dyad.val])
      hlo_bd' hhi_bd'
  rw [hlo_len, Nat.zero_add] at hvalHi hsumLo hsumHi
  simp only [Nat.zero_add] at htermLo_bd htermHi_bd hvalHi hsumLo hsumHi
  have htermLo_bd' : ∀ i < aLen, (termLo i : ℝ) ≤ (unit40 : ℝ) * ((c.choose i : ℝ) * q ^ i * (1 - q) ^ (c - i)) :=
    fun i hi => htermLo_bd i (by rwa [hlo_len])
  have htermHi_bd' : ∀ i < aLen, (unit40 : ℝ) * ((c.choose i : ℝ) * q ^ i * (1 - q) ^ (c - i)) ≤ (termHi i : ℝ) :=
    fun i hi => htermHi_bd i (by rwa [hlo_len])
  set res := binLeafHiLoop c d k0 kLen qLo qHi 0 1 Dyad.one Dyad.one ompLoList ompHiList 0 0 0
  have hu' : (if res.2.2 ≤ 2 * unit40 then
      some ⟨⟨0, aLen, k0, kLen, kLen, res.1⟩, unit40 - min unit40 res.2.1⟩ else none) = some u := hu
  by_cases hsum_ok : res.2.2 ≤ 2 * unit40
  · simp only [hsum_ok, ↓reduceIte, Option.some.injEq] at hu'
    subst hu'
    have hdk_lt : ∀ a < aLen, ((a : ℤ) * d - k0).toNat < kLen := fun a ha => by
      have ham : a ≤ m := Nat.le_of_lt_succ ha
      dsimp only [k0, kLen]; split_ifs with hd
      · have : (a : ℤ) * d ≤ (m : ℤ) * (d.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ham) hd
        omega
      · push Not at hd
        have : (a : ℤ) * d - (m : ℤ) * d = ((m - a : ℕ) : ℤ) * (-d) := by rw [Nat.cast_sub ham]; ring
        have h2 : ((m - a : ℕ) : ℤ) * (-d) ≤ (m : ℤ) * (d.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_neg hd]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m a) (by omega)
        omega
    have hterm_lt : ∀ a < aLen, termHi a < base86 := fun a ha => by
      have h1 : termHi a ≤ ∑ i ∈ Finset.range aLen, termHi i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)
      rw [← hsumHi] at h1
      exact lt_of_le_of_lt (h1.trans hsum_ok) (by decide)
    have hdig : ∀ j, digit base86 res.1 j =
        if j / kLen < aLen ∧ j % kLen = (((j / kLen : ℕ) : ℤ) * d - k0).toNat then termHi (j / kLen) else 0 := by
      intro j; rw [hvalHi]; exact diag_pack_digit (Nat.succ_pos _) hdk_lt hterm_lt j
    have hvalid : Valid2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ := by
      refine ⟨Nat.succ_pos _, le_rfl, ?_, ?_⟩
      · dsimp only; rw [hvalHi]
        have hpoly : (∑ a ∈ Finset.range aLen, termHi a <<< (86 * (a * kLen + ((a : ℤ) * d - k0).toNat))) =
            poly (base86 ^ kLen) aLen (fun a => termHi a * base86 ^ ((a : ℤ) * d - k0).toNat) := by
          rw [poly_eq_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.shiftLeft_eq, base86, mul_assoc]; simp only [← pow_mul, ← pow_add]; congr 2; ring
        rw [hpoly, mul_comm aLen kLen, pow_mul]
        exact poly_lt (pow_pos (by decide) _) fun a ha => by
          have h1 : termHi a * base86 ^ ((a : ℤ) * d - k0).toNat < base86 * base86 ^ ((a : ℤ) * d - k0).toNat :=
            Nat.mul_lt_mul_of_pos_right (hterm_lt a ha) (pow_pos (by decide) _)
          rw [← pow_succ'] at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (hdk_lt a ha))
      · intro j hnot; dsimp only at hnot ⊢; rw [hdig]; split_ifs with h
        · exfalso; apply hnot; exact ⟨h.1, h.2 ▸ hdk_lt _ h.1⟩
        · rfl
    have hsum_dig : sumDigits2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ ≤ 2 * unit40 := by
      rw [sumDigits2D_eq_box _ hvalid]; dsimp only
      have hrow : ∀ da ∈ Finset.range aLen,
          ∑ dk ∈ Finset.range kLen, digit base86 res.1 (da * kLen + dk) = termHi da := by
        intro da hda
        have hda' := Finset.mem_range.mp hda
        have h1 : ∀ dk ∈ Finset.range kLen,
            digit base86 res.1 (da * kLen + dk) =
            if dk = ((da : ℤ) * d - k0).toNat then termHi da else 0 := fun dk hdk => by
          have hdk' := Finset.mem_range.mp hdk
          rw [hdig, mul_right_add_div hdk', mul_right_add_mod hdk']
          simp [hda']
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp [hdk_lt da hda']
      rw [Finset.sum_congr rfl hrow, ← hsumHi]
      exact hsum_ok
    refine ⟨hvalid, hsum_dig, ?_⟩
    -- For `a ≤ m`, `binDist ≤ cell2D / unit40` so `max = 0`; for `a > m`, sum is `1 - ∑_{a ≤ m} binDist ≤ (unit40 - min unit40 sumLo) / unit40`
    have hcell_ge : ∀ a < aLen, (binDist q d c a ((a : ℤ) * d)) ≤
        (cell2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ a ((a : ℤ) * d) : ℝ) / (unit40 : ℝ) := by
      intro a ha
      have hac : a ≤ c := (Nat.le_of_lt_succ ha).trans (min_le_left c wMax)
      have h0le : 0 ≤ (a : ℤ) * d - k0 := by
        dsimp only [k0]; split_ifs with hd
        · exact sub_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hd)
        · push Not at hd
          have ham : a ≤ m := Nat.le_of_lt_succ ha
          linarith [mul_le_mul_of_nonpos_right (by exact_mod_cast ham : (a : ℤ) ≤ (m : ℤ)) hd.le]
      have hdk_s := hdk_lt a ha
      have hbox : 0 ≤ a ∧ a < 0 + aLen ∧ k0 ≤ (a : ℤ) * d ∧ (a : ℤ) * d < k0 + (kLen : ℤ) := by omega
      unfold cell2D; rw [ite_eq_left_iff.mpr (fun hn => absurd hbox hn), Nat.sub_zero]
      rw [hdig, mul_right_add_div hdk_s, mul_right_add_mod hdk_s]
      simp only [ha, and_self, ↓reduceIte]
      rw [le_div_iff₀ (by unfold unit40; positivity : (0 : ℝ) < (unit40 : ℝ)), mul_comm]
      unfold binDist; simp only [hac, and_self, ↓reduceIte]
      exact htermHi_bd' a ha
    have hzero_le_m : ∀ p ∈ box2D c (c * d.natAbs),
        max (binDist q d c p.1 p.2 - (cell2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ p.1 p.2 : ℝ) / (unit40 : ℝ)) 0 ≤
        if p.1 < aLen then 0 else binDist q d c p.1 p.2 := by
      intro p _
      split_ifs with hp
      · by_cases hk : p.2 = (p.1 : ℤ) * d
        · rw [hk]; exact max_le (by linarith [hcell_ge p.1 hp]) le_rfl
        · have h0 : binDist q d c p.1 p.2 = 0 := by unfold binDist; simp [hk]
          rw [h0]; exact max_le (by linarith [div_nonneg (Nat.cast_nonneg (cell2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ p.1 p.2) : (0 : ℝ) ≤ _) (Nat.cast_nonneg unit40)]) le_rfl
      · exact max_le (by linarith [div_nonneg (Nat.cast_nonneg (cell2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ p.1 p.2) : (0 : ℝ) ≤ _) (Nat.cast_nonneg unit40)])
          ((binDist_dist hq0 hq1 d c).nonneg p.1 p.2)
    have htail : ∑ p ∈ box2D c (c * d.natAbs), (if p.1 < aLen then 0 else binDist q d c p.1 p.2) =
        1 - ∑ a ∈ Finset.range aLen, binDist q d c a ((a : ℤ) * d) := by
      have hsplit : ∑ p ∈ box2D c (c * d.natAbs), binDist q d c p.1 p.2 =
          (∑ p ∈ box2D c (c * d.natAbs), if p.1 < aLen then binDist q d c p.1 p.2 else 0) +
          (∑ p ∈ box2D c (c * d.natAbs), if p.1 < aLen then 0 else binDist q d c p.1 p.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [(binDist_dist hq0 hq1 d c).sum_one] at hsplit
      have hhead : (∑ p ∈ box2D c (c * d.natAbs), if p.1 < aLen then binDist q d c p.1 p.2 else 0) =
          ∑ a ∈ Finset.range aLen, binDist q d c a ((a : ℤ) * d) := by
        let f : ℕ → ℕ × ℤ := fun a => (a, (a : ℤ) * d)
        have hsub : (Finset.range aLen).image f ⊆ box2D c (c * d.natAbs) := by
          intro p hp; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
          have hac : a ≤ c := (Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans (min_le_left c wMax)
          simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, f]
          have habs : |(a : ℤ) * d| ≤ ((c * d.natAbs : ℕ) : ℤ) := by
            rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
            exact mul_le_mul (by exact_mod_cast hac) (by rw [Int.natCast_natAbs]) (abs_nonneg _) (Nat.cast_nonneg _)
          have h1' := abs_le.mp habs
          exact ⟨by omega, h1'.1, h1'.2⟩
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
          refine Finset.sum_congr rfl fun a ha => by simp [f, Finset.mem_range.mp ha]
        · intro p _ hnot
          split_ifs with hp
          · unfold binDist; split_ifs with h
            · exfalso; apply hnot
              exact Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr hp, Prod.ext rfl h.2.symm⟩
            · rfl
          · rfl
      linarith
    have hsumLo_le : (res.2.1 : ℝ) / (unit40 : ℝ) ≤ ∑ a ∈ Finset.range aLen, binDist q d c a ((a : ℤ) * d) := by
      rw [hsumLo, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      have hac : a ≤ c := (Nat.le_of_lt_succ ha').trans (min_le_left c wMax)
      rw [div_le_iff₀ (by unfold unit40; positivity : (0 : ℝ) < (unit40 : ℝ)), mul_comm]
      unfold binDist; simp only [hac, and_self, ↓reduceIte]
      exact htermLo_bd' a ha'
    calc ∑ p ∈ box2D c (c * d.natAbs),
          max (binDist q d c p.1 p.2 - (cell2D ⟨0, aLen, k0, kLen, kLen, res.1⟩ p.1 p.2 : ℝ) / (unit40 : ℝ)) 0
        ≤ ∑ p ∈ box2D c (c * d.natAbs), if p.1 < aLen then 0 else binDist q d c p.1 p.2 :=
          Finset.sum_le_sum hzero_le_m
      _ = 1 - ∑ a ∈ Finset.range aLen, binDist q d c a ((a : ℤ) * d) := htail
      _ ≤ ((unit40 - min unit40 res.2.1 : ℕ) : ℝ) / (unit40 : ℝ) := by
          have hu_pos : (0 : ℝ) < (unit40 : ℝ) := by unfold unit40; positivity
          rw [Nat.cast_sub (Nat.min_le_left _ _), sub_div, div_self hu_pos.ne']
          have hmin : ((min unit40 res.2.1 : ℕ) : ℝ) / (unit40 : ℝ) ≤ (res.2.1 : ℝ) / (unit40 : ℝ) := by
            gcongr; exact_mod_cast Nat.min_le_right unit40 res.2.1
          linarith
  · simp [hsum_ok] at hu'

/-! ### `MergePlan` and Bridge to `tiltedProb` -/

/-- Binary merge tree combining direct binomial bin leaves into the full 2D tilted distribution. -/
inductive MergePlan
  | bin (v : ℤ) (c wMax : ℕ)
  | repack (p : MergePlan) (newStride : ℕ)
  | shear (p : MergePlan) (ds : ℤ) (newStride : ℕ)
  | mul (a b : MergePlan) (aOff aLenNew kOff kLenNew : ℕ)
  deriving Repr

namespace MergePlan

def slope : MergePlan → ℤ
  | bin v _ _ => v
  | repack p _ => p.slope
  | shear p ds _ => p.slope + ds
  | mul a _ _ _ _ _ => a.slope

def maxA : MergePlan → ℕ
  | bin _ c _ => c
  | repack p _ => p.maxA
  | shear p _ _ => p.maxA
  | mul a b _ _ _ _ => a.maxA + b.maxA

def maxK (s : ℤ) : MergePlan → ℕ
  | bin v c _ => c * (v - s).natAbs
  | repack p _ => p.maxK s
  | shear p _ _ => p.maxK s
  | mul a b _ _ _ _ => a.maxK s + b.maxK s

def dist (q : ℤ → ℝ) (s : ℤ) : MergePlan → (ℕ → ℤ → ℝ)
  | bin v c _ => binDist (q v) (v - s) c
  | repack p _ => p.dist q s
  | shear p _ _ => p.dist q s
  | mul a b _ _ _ _ => conv2D (a.dist q s) (b.dist q s) a.maxA (a.maxK s)

lemma dist_isDist {q : ℤ → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (s : ℤ) (p : MergePlan) :
    Dist2D (p.dist q s) p.maxA (p.maxK s) := by
  induction p with
  | bin v c wMax => exact binDist_dist (hq0 v) (hq1 v) (v - s) c
  | repack p _ ih => exact ih
  | shear p _ _ ih => exact ih
  | mul a b _ _ _ _ iha ihb => exact conv2D_dist iha ihb

lemma dist_shift_slope {q : ℤ → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (s ds : ℤ) (p : MergePlan) (a : ℕ) (k : ℤ) :
    p.dist q (s + ds) a k = p.dist q s a (k + ds * (a : ℤ)) := by
  induction p generalizing a k with
  | bin v c _ =>
    unfold dist binDist
    have hiff : (a ≤ c ∧ k = (a : ℤ) * (v - (s + ds))) ↔
        (a ≤ c ∧ k + ds * (a : ℤ) = (a : ℤ) * (v - s)) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    simp only [hiff]
  | repack p _ ih => exact ih a k
  | shear p _ _ ih => exact ih a k
  | mul p1 p2 _ _ _ _ ih1 ih2 =>
    unfold dist conv2D
    have hD1s := p1.dist_isDist hq0 hq1 s
    have hD1t := p1.dist_isDist hq0 hq1 (s + ds)
    let g : ℕ × ℤ → ℕ × ℤ := fun x => (x.1, x.2 + ds * (x.1 : ℤ))
    have hg_inj : Function.Injective g := fun x₁ x₂ h =>
      Prod.ext (by simpa [g] using congrArg Prod.fst h)
        (by have h1 : x₁.1 = x₂.1 := by simpa [g] using congrArg Prod.fst h
            have h2 : x₁.2 + ds * (x₁.1 : ℤ) = x₂.2 + ds * (x₂.1 : ℤ) := by simpa [g] using congrArg Prod.snd h
            rw [h1] at h2; omega)
    let f : ℕ × ℤ → ℝ := fun q' =>
      if q'.1 ≤ a then p1.dist q s q'.1 q'.2 * p2.dist q s (a - q'.1) (k + ds * (a : ℤ) - q'.2) else 0
    have hterm : ∀ x ∈ box2D p1.maxA (p1.maxK (s + ds)),
        (if x.1 ≤ a then p1.dist q (s + ds) x.1 x.2 * p2.dist q (s + ds) (a - x.1) (k - x.2) else 0) =
        f (g x) := by
      intro x _
      dsimp only [f, g]
      split_ifs with hle
      · rw [ih1 x.1 x.2, ih2 (a - x.1) (k - x.2)]
        have hk_eq : k - x.2 + ds * ((a - x.1 : ℕ) : ℤ) = k + ds * (a : ℤ) - (x.2 + ds * (x.1 : ℤ)) := by
          rw [Nat.cast_sub hle]; ring
        rw [hk_eq]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    set S₁ := (box2D p1.maxA (p1.maxK (s + ds))).filter (fun x => g x ∈ box2D p1.maxA (p1.maxK s))
    have hL : ∑ x ∈ box2D p1.maxA (p1.maxK (s + ds)), f (g x) = ∑ x ∈ S₁, f (g x) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have hnotB : g x ∉ box2D p1.maxA (p1.maxK s) := fun hB => hnot (Finset.mem_filter.mpr ⟨hx, hB⟩)
      dsimp only [f]; split_ifs
      · rw [hD1s.supp _ _ hnotB, zero_mul]
      · rfl
    rw [hL, ← Finset.sum_image (f := f) (fun x _ y _ h => hg_inj h)]
    have hsub : S₁.image g ⊆ box2D p1.maxA (p1.maxK s) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    refine Finset.sum_subset hsub fun y hy hnot => ?_
    dsimp only [f]
    split_ifs with hle
    · have hx_not : (y.1, y.2 - ds * (y.1 : ℤ)) ∉ box2D p1.maxA (p1.maxK (s + ds)) := by
        intro hx
        apply hnot
        refine Finset.mem_image.mpr ⟨(y.1, y.2 - ds * (y.1 : ℤ)), Finset.mem_filter.mpr ⟨hx, ?_⟩, ?_⟩
        · dsimp only [g]; simpa [sub_add_cancel] using hy
        · dsimp only [g]; exact Prod.ext rfl (sub_add_cancel _ _)
      have h0 : p1.dist q s y.1 y.2 = 0 := by
        have := hD1t.supp y.1 (y.2 - ds * (y.1 : ℤ)) hx_not
        rw [ih1] at this
        simpa [sub_add_cancel] using this
      rw [h0, zero_mul]
    · rfl

def bins : MergePlan → List (ℤ × ℕ)
  | bin v c _ => [(v, c)]
  | repack p _ => p.bins
  | shear p _ _ => p.bins
  | mul a b _ _ _ _ => a.bins ++ b.bins

def evalLo (qTab : ℤ → Dyad × Dyad × Dyad × Dyad) : MergePlan → Option Win2D
  | bin v c wMax =>
    if c < 2 ^ 16 then
      let (qLo, qHi, ompLo, ompHi) := qTab v
      some (binLeafLo2D 0 c wMax qLo qHi ompLo ompHi)
    else none
  | repack p newStride =>
    match p.evalLo qTab with
    | some w => if 0 < newStride && w.kLen ≤ newStride then some (repack2D w newStride) else none
    | none => none
  | shear p ds newStride =>
    match p.evalLo qTab with
    | some w =>
      if 0 < newStride && w.kLen + ds.natAbs * (w.aLen - 1) ≤ newStride &&
         (if 0 < ds && 2 ≤ w.aLen then ds.natAbs < newStride else true) then
        some (shear2D w ds newStride)
      else none
    | none => none
  | mul a b aOff aLenNew kOff kLenNew =>
    match a.evalLo qTab, b.evalLo qTab with
    | some wa, some wb =>
      if a.slope == b.slope && wa.stride == wb.stride &&
         wa.kLen + wb.kLen ≤ wa.stride + 1 && kOff + kLenNew ≤ wa.stride then
        some (mulLo2D wa wb aOff aLenNew kOff kLenNew)
      else none
    | _, _ => none

def evalHi (qTab : ℤ → Dyad × Dyad × Dyad × Dyad) : MergePlan → Option Win2DU
  | bin v c wMax =>
    if c < 2 ^ 16 then
      let (qLo, qHi, ompLo, ompHi) := qTab v
      binLeafHi2D 0 c wMax qLo qHi ompLo ompHi
    else none
  | repack p newStride =>
    match p.evalHi qTab with
    | some u => if 0 < newStride && u.w.kLen ≤ newStride then some ⟨repack2D u.w newStride, u.edrop⟩ else none
    | none => none
  | shear p ds newStride =>
    match p.evalHi qTab with
    | some u =>
      if 0 < newStride && u.w.kLen + ds.natAbs * (u.w.aLen - 1) ≤ newStride &&
         (if 0 < ds && 2 ≤ u.w.aLen then ds.natAbs < newStride else true) then
        some (u.shear ds newStride)
      else none
    | none => none
  | mul a b aOff aLenNew kOff kLenNew =>
    match a.evalHi qTab, b.evalHi qTab with
    | some ua, some ub =>
      if a.slope == b.slope && ua.w.stride == ub.w.stride &&
         ua.w.kLen + ub.w.kLen ≤ ua.w.stride + 1 &&
         kOff + kLenNew ≤ ua.w.stride && aLenNew * kLenNew < 4 * unit40 then
        let u := mulHi2D ua ub aOff aLenNew kOff kLenNew
        if u.w.val % (base86 - 1) ≤ 2 * unit40 then some u else none
      else none
    | _, _ => none

theorem evalLo_sound {q : ℤ → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {qTab : ℤ → Dyad × Dyad × Dyad × Dyad}
    (hqTab : ∀ v, (qTab v).1.val ≤ q v ∧ (qTab v).2.2.1.val ≤ 1 - q v)
    (p : MergePlan) {w : Win2D} (hw : p.evalLo qTab = some w) :
    Lower2D (p.dist q p.slope) w := by
  induction p generalizing w with
  | bin v c wMax =>
    unfold evalLo at hw
    by_cases hc : c < 2 ^ 16
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)] at hw
      simp only [Option.some.injEq] at hw; subst hw
      simpa [dist, slope, sub_self] using binLeafLo2D_sound (hq0 v) (hq1 v) (hqTab v).1 (hqTab v).2 0 hc
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hc)] at hw; simp at hw
  | repack p newStride ih =>
    unfold evalLo at hw
    cases hp : p.evalLo qTab with
    | none => simp [hp] at hw
    | some wp =>
      simp only [hp] at hw
      by_cases hc : 0 < newStride ∧ wp.kLen ≤ newStride
      · have hb : (decide (0 < newStride) && decide (wp.kLen ≤ newStride)) = true := by simp [hc]
        simp only [hb, ↓reduceIte, Option.some.injEq] at hw; subst hw
        exact (ih hp).repack hc.1 hc.2
      · have hb : (decide (0 < newStride) && decide (wp.kLen ≤ newStride)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hb] at hw
  | shear p ds newStride ih =>
    unfold evalLo at hw
    cases hp : p.evalLo qTab with
    | none => simp [hp] at hw
    | some wp =>
      simp only [hp] at hw
      by_cases hc : 0 < newStride ∧ wp.kLen + ds.natAbs * (wp.aLen - 1) ≤ newStride ∧
          (0 < ds → 2 ≤ wp.aLen → ds.natAbs < newStride)
      · have hds_b : (if 0 < ds ∧ 2 ≤ wp.aLen then decide (ds.natAbs < newStride) else true) = true := by
          split_ifs with h; exact decide_eq_true (hc.2.2 h.1 h.2); rfl
        have hb : (decide (0 < newStride) && decide (wp.kLen + ds.natAbs * (wp.aLen - 1) ≤ newStride) &&
            if (decide (0 < ds) && decide (2 ≤ wp.aLen)) = true then decide (ds.natAbs < newStride) else true) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hds_b ⊢
          exact ⟨⟨hc.1, hc.2.1⟩, hds_b⟩
        simp only [hb, ↓reduceIte, Option.some.injEq] at hw; subst hw
        have hsh := (ih hp).shear ds hc.1 hc.2.1 hc.2.2
        refine ⟨hsh.1, fun a k => ?_⟩
        simp only [dist, slope]
        rw [p.dist_shift_slope hq0 hq1 p.slope ds a k]
        exact hsh.2 a k
      · simp at hw
        exact absurd ⟨hw.1.1.1, hw.1.1.2, fun h1 h2 => hw.1.2.resolve_left (by omega)⟩ hc
  | mul a b aOff aLenNew kOff kLenNew iha ihb =>
    unfold evalLo at hw
    cases ha : a.evalLo qTab with
    | none => simp [ha] at hw
    | some wa =>
      cases hb : b.evalLo qTab with
      | none => simp [ha, hb] at hw
      | some wb =>
        simp only [ha, hb] at hw
        by_cases hc : a.slope = b.slope ∧ wa.stride = wb.stride ∧
            wa.kLen + wb.kLen ≤ wa.stride + 1 ∧ kOff + kLenNew ≤ wa.stride
        · have hcond : ((a.slope == b.slope) && (wa.stride == wb.stride) &&
              decide (wa.kLen + wb.kLen ≤ wa.stride + 1) && decide (kOff + kLenNew ≤ wa.stride)) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2⟩
          simp only [hcond, ↓reduceIte, Option.some.injEq] at hw; subst hw
          have ihb' : Lower2D (b.dist q a.slope) wb := by rw [hc.1]; exact ihb hb
          exact (iha ha).mulLo (a.dist_isDist hq0 hq1 a.slope) (b.dist_isDist hq0 hq1 a.slope)
            ihb' hc.2.1 hc.2.2.1 hc.2.2.2
        · have hcond : ((a.slope == b.slope) && (wa.stride == wb.stride) &&
              decide (wa.kLen + wb.kLen ≤ wa.stride + 1) && decide (kOff + kLenNew ≤ wa.stride)) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; tauto
          simp [hcond] at hw

theorem evalHi_sound {q : ℤ → ℝ} (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {qTab : ℤ → Dyad × Dyad × Dyad × Dyad}
    (hqTab : ∀ v, (qTab v).1.val ≤ q v ∧ q v ≤ (qTab v).2.1.val ∧
      (qTab v).2.2.1.val ≤ 1 - q v ∧ 1 - q v ≤ (qTab v).2.2.2.val)
    (p : MergePlan) {u : Win2DU} (hu : p.evalHi qTab = some u) :
    Upper2D (p.dist q p.slope) p.maxA (p.maxK p.slope) u := by
  induction p generalizing u with
  | bin v c wMax =>
    unfold evalHi at hu
    by_cases hc : c < 2 ^ 16
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)] at hu
      have hq := hqTab v
      simpa [dist, slope, maxA, maxK, sub_self] using
        binLeafHi2D_sound (hq0 v) (hq1 v) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 0 hc hu
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hc)] at hu; simp at hu
  | repack p newStride ih =>
    unfold evalHi at hu
    cases hp : p.evalHi qTab with
    | none => simp [hp] at hu
    | some up =>
      simp only [hp] at hu
      by_cases hc : 0 < newStride ∧ up.w.kLen ≤ newStride
      · have hb : (decide (0 < newStride) && decide (up.w.kLen ≤ newStride)) = true := by simp [hc]
        simp only [hb, ↓reduceIte, Option.some.injEq] at hu; subst hu
        exact (ih hp).repack hc.1 hc.2
      · have hb : (decide (0 < newStride) && decide (up.w.kLen ≤ newStride)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hb] at hu
  | shear p ds newStride ih =>
    unfold evalHi at hu
    cases hp : p.evalHi qTab with
    | none => simp [hp] at hu
    | some up =>
      simp only [hp] at hu
      by_cases hc : 0 < newStride ∧ up.w.kLen + ds.natAbs * (up.w.aLen - 1) ≤ newStride ∧
          (0 < ds → 2 ≤ up.w.aLen → ds.natAbs < newStride)
      · have hds_b : (if 0 < ds ∧ 2 ≤ up.w.aLen then decide (ds.natAbs < newStride) else true) = true := by
          split_ifs with h; exact decide_eq_true (hc.2.2 h.1 h.2); rfl
        have hb : (decide (0 < newStride) && decide (up.w.kLen + ds.natAbs * (up.w.aLen - 1) ≤ newStride) &&
            if (decide (0 < ds) && decide (2 ≤ up.w.aLen)) = true then decide (ds.natAbs < newStride) else true) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hds_b ⊢
          exact ⟨⟨hc.1, hc.2.1⟩, hds_b⟩
        simp only [hb, ↓reduceIte, Option.some.injEq] at hu; subst hu
        have hsh := (ih hp).shear (K' := p.maxK (p.slope + ds)) (p.dist_isDist hq0 hq1 p.slope)
          ds hc.1 hc.2.1 hc.2.2
        have hfun : (fun a k => p.dist q p.slope a (k + ds * (a : ℤ))) = p.dist q (p.slope + ds) := by
          funext a k; exact (p.dist_shift_slope hq0 hq1 p.slope ds a k).symm
        rw [hfun] at hsh
        exact hsh
      · simp at hu
        exact absurd ⟨hu.1.1.1, hu.1.1.2, fun h1 h2 => hu.1.2.resolve_left (by omega)⟩ hc
  | mul a b aOff aLenNew kOff kLenNew iha ihb =>
    unfold evalHi at hu
    cases ha : a.evalHi qTab with
    | none => simp [ha] at hu
    | some ua =>
      cases hb : b.evalHi qTab with
      | none => simp [ha, hb] at hu
      | some ub =>
        simp only [ha, hb] at hu
        by_cases hc : a.slope = b.slope ∧ ua.w.stride = ub.w.stride ∧
            ua.w.kLen + ub.w.kLen ≤ ua.w.stride + 1 ∧
            kOff + kLenNew ≤ ua.w.stride ∧ aLenNew * kLenNew < 4 * unit40
        · have hcond : ((a.slope == b.slope) && (ua.w.stride == ub.w.stride) &&
              decide (ua.w.kLen + ub.w.kLen ≤ ua.w.stride + 1) &&
              decide (kOff + kLenNew ≤ ua.w.stride) && decide (aLenNew * kLenNew < 4 * unit40)) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨⟨hc.1, hc.2.1⟩, hc.2.2.1⟩, hc.2.2.2.1⟩, hc.2.2.2.2⟩
          simp only [hcond, ↓reduceIte] at hu
          by_cases hs2 : (mulHi2D ua ub aOff aLenNew kOff kLenNew).w.val % (base86 - 1) ≤ 2 * unit40
          · simp only [hs2, ↓reduceIte, Option.some.injEq] at hu; subst hu
            have ihb' : Upper2D (b.dist q a.slope) b.maxA (b.maxK a.slope) ub := by rw [hc.1]; exact ihb hb
            exact (iha ha).mulHi (a.dist_isDist hq0 hq1 a.slope) (b.dist_isDist hq0 hq1 a.slope)
              ihb' hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hs2
          · simp [hs2] at hu
        · have hcond : ((a.slope == b.slope) && (ua.w.stride == ub.w.stride) &&
              decide (ua.w.kLen + ub.w.kLen ≤ ua.w.stride + 1) &&
              decide (kOff + kLenNew ≤ ua.w.stride) && decide (aLenNew * kLenNew < 4 * unit40)) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; tauto
          simp [hcond] at hu

/-- Tilted subset distribution on `S : Finset (ZMod n)` with slope-shifted sum `∑ (m j - slope)`. -/
def tiltedSubsetProb {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (q : ℤ → ℝ) (slope : ℤ)
    (S : Finset (ZMod n)) (w : ℕ) (k : ℤ) : ℝ :=
  ∑ b : S → Bool,
    if (∑ j : S, if b j then (1 : ℕ) else 0) = w ∧
       (∑ j : S, if b j then m j.1 - slope else 0) = k
    then ∏ j : S, if b j then q (m j.1) else 1 - q (m j.1)
    else 0

lemma tiltedSubsetProb_univ {n L : ℕ} [NeZero n] (m : ZMod n → ℤ) (κ T : ℝ) (slope : ℤ)
    (w : ℕ) (k : ℤ) :
    tiltedSubsetProb m (tiltedQ L κ T) slope Finset.univ w (k - (w : ℤ) * slope) =
      tiltedProb n L m κ T w k := by
  unfold tiltedSubsetProb tiltedProb
  let e0 : ↥(Finset.univ : Finset (ZMod n)) ≃ ZMod n :=
    { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e : (↥(Finset.univ : Finset (ZMod n)) → Bool) ≃ (ZMod n → Bool) :=
    Equiv.arrowCongr e0 (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun b => ?_
  have hw_eq : (∑ j : ↥(Finset.univ : Finset (ZMod n)), if b j then (1 : ℕ) else 0) =
      ∑ j : ZMod n, if e b j then (1 : ℕ) else 0 :=
    Fintype.sum_equiv e0 _ _ fun j => by simp [e, e0]
  have hk_eq : (∑ j : ↥(Finset.univ : Finset (ZMod n)), if b j then m j.1 - slope else 0) =
      (∑ j : ZMod n, if e b j then m j else 0) -
      ((∑ j : ZMod n, if e b j then (1 : ℕ) else 0 : ℕ) : ℤ) * slope := by
    have h1 : (∑ j : ↥(Finset.univ : Finset (ZMod n)), if b j then m j.1 - slope else 0) =
        ∑ j : ZMod n, if e b j then m j - slope else 0 :=
      Fintype.sum_equiv e0 _ _ fun j => by simp [e, e0]
    rw [h1]
    have h2 : ∀ j : ZMod n, (if e b j then m j - slope else 0) =
        (if e b j then m j else 0) - (if e b j then (1 : ℤ) else 0) * slope := fun j => by
      cases e b j <;> simp
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 2; push_cast
    refine Finset.sum_congr rfl fun j _ => by cases e b j <;> simp
  have hprod : (∏ j : ↥(Finset.univ : Finset (ZMod n)),
        if b j then tiltedQ L κ T (m j.1) else 1 - tiltedQ L κ T (m j.1)) =
      ∏ j : ZMod n, if e b j then tiltedQ L κ T (m j) else 1 - tiltedQ L κ T (m j) :=
    Fintype.prod_equiv e0 _ _ fun j => by simp [e, e0]
  rw [hw_eq, hk_eq, hprod]
  have hiff : ((∑ j : ZMod n, if e b j then (1 : ℕ) else 0) = w ∧
      (∑ j : ZMod n, if e b j then m j else 0) -
      ((∑ j : ZMod n, if e b j then (1 : ℕ) else 0 : ℕ) : ℤ) * slope = k - (w : ℤ) * slope) ↔
      ((∑ j : ZMod n, if e b j then (1 : ℕ) else 0) = w ∧
      (∑ j : ZMod n, if e b j then m j else 0) = k) := by
    constructor
    · rintro ⟨hw, hk⟩; rw [hw] at hk; exact ⟨hw, by omega⟩
    · rintro ⟨hw, hk⟩; rw [hw, hk]; exact ⟨rfl, rfl⟩
  simp only [hiff]

lemma tiltedSubsetProb_bin {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (q : ℤ → ℝ) (slope : ℤ) (v : ℤ)
    (w : ℕ) (k : ℤ) :
    tiltedSubsetProb m q slope (Finset.univ.filter (fun j : ZMod n => m j = v)) w k =
      binDist (q v) (v - slope) (binCount n m v) w k := by
  set S := Finset.univ.filter (fun j : ZMod n => m j = v)
  have hcard : Fintype.card S = binCount n m v := by rw [Fintype.card_coe]; rfl
  unfold tiltedSubsetProb binDist
  have hm_eq : ∀ j : S, m j.1 = v := fun j => (Finset.mem_filter.mp j.2).2
  have hterm : ∀ b : S → Bool,
      (if (∑ j : S, if b j then (1 : ℕ) else 0) = w ∧
          (∑ j : S, if b j then m j.1 - slope else 0) = k
       then ∏ j : S, if b j then q (m j.1) else 1 - q (m j.1)
       else 0) =
      if (∑ j : S, if b j then (1 : ℕ) else 0) = w ∧ k = (w : ℤ) * (v - slope) then
        q v ^ w * (1 - q v) ^ (binCount n m v - w)
      else 0 := by
    intro b
    set wb := ∑ j : S, if b j then (1 : ℕ) else 0
    have hsumk : (∑ j : S, if b j then m j.1 - slope else 0) = (wb : ℤ) * (v - slope) := by
      have h1 : ∀ j : S, (if b j then m j.1 - slope else 0) = (if b j then (1 : ℤ) else 0) * (v - slope) :=
        fun j => by rw [hm_eq j]; cases b j <;> simp
      simp_rw [h1]; rw [← Finset.sum_mul]; congr 1
      dsimp only [wb]; push_cast; refine Finset.sum_congr rfl fun j _ => by cases b j <;> simp
    rw [hsumk]
    by_cases hcond : wb = w ∧ k = (w : ℤ) * (v - slope)
    · have hc1 : wb = w ∧ (wb : ℤ) * (v - slope) = k := ⟨hcond.1, by rw [hcond.1, hcond.2]⟩
      simp only [hc1, hcond, and_self, ↓reduceIte]
      have hprod : (∏ j : S, if b j then q (m j.1) else 1 - q (m j.1)) =
          (∏ j : S, if b j then q v else 1) * (∏ j : S, if b j then 1 else 1 - q v) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by rw [hm_eq j]; cases b j <;> simp
      rw [hprod]
      have h1 : (∏ j : S, if b j then q v else (1 : ℝ)) = q v ^ wb := by
        have hp : ∀ j : S, (if b j then q v else (1 : ℝ)) = q v ^ (if b j then (1 : ℕ) else 0) :=
          fun j => by cases b j <;> simp
        simp_rw [hp, Finset.prod_pow_eq_pow_sum]; rfl
      have h2 : (∏ j : S, if b j then (1 : ℝ) else 1 - q v) = (1 - q v) ^ (binCount n m v - wb) := by
        have hp : ∀ j : S, (if b j then (1 : ℝ) else 1 - q v) = (1 - q v) ^ (if b j then 0 else (1 : ℕ)) :=
          fun j => by cases b j <;> simp
        simp_rw [hp, Finset.prod_pow_eq_pow_sum]
        congr 1
        have htot : (∑ j : S, if b j then (1 : ℕ) else 0) + (∑ j : S, if b j then 0 else (1 : ℕ)) = binCount n m v := by
          rw [← Finset.sum_add_distrib]
          have h1' : ∀ j : S, (if b j then (1 : ℕ) else 0) + (if b j then 0 else (1 : ℕ)) = 1 :=
            fun j => by cases b j <;> simp
          simp_rw [h1', Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard]
        omega
      rw [h1, h2, hcond.1]
    · have hc1 : ¬(wb = w ∧ (wb : ℤ) * (v - slope) = k) := by
        rintro ⟨rfl, hk⟩; exact hcond ⟨rfl, hk.symm⟩
      simp [hc1, hcond]
  simp_rw [hterm]
  by_cases hk : k = (w : ℤ) * (v - slope)
  · by_cases hw : w ≤ binCount n m v
    · simp only [hk, hw, and_self, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Count `{b : S → Bool | weight b = w} = (Fintype.card S).choose w`
      have hcnt : (Finset.univ.filter (fun b : S → Bool => (∑ j : S, if b j then (1 : ℕ) else 0) = w)).card =
          (binCount n m v).choose w := by
        let φ : (S → Bool) → Finset S := fun b => Finset.univ.filter (fun j : S => b j = true)
        have hbij : Finset.card (Finset.univ.filter (fun b : S → Bool => (∑ j : S, if b j then (1 : ℕ) else 0) = w)) =
            Finset.card (Finset.powersetCard w (Finset.univ : Finset S)) := by
          refine Finset.card_nbij φ ?_ ?_ ?_
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powersetCard, Finset.subset_univ, true_and, φ] at hb ⊢
            rw [← hb, Finset.card_eq_sum_ones, Finset.sum_filter]
          · intro b₁ _ b₂ _ h
            funext j
            have hmem : j ∈ φ b₁ ↔ j ∈ φ b₂ := by rw [h]
            simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all
          · intro T hT
            simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
            refine ⟨fun j => decide (j ∈ T), ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 : (∑ j : S, if decide (j ∈ T) = true then (1 : ℕ) else 0) = T.card := by
                rw [Finset.card_eq_sum_ones]
                have h2 : Finset.univ.filter (fun j : S => j ∈ T) = T := by ext j; simp
                rw [← h2, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => by simp
              rw [h1, hT]
            · ext j; simp [φ]
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, hcard]
      rw [hcnt]; ring
    · simp only [hk, hw, ↓reduceIte, and_true]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hle : (∑ j : S, if b j then (1 : ℕ) else 0) ≤ binCount n m v := by
        calc (∑ j : S, if b j then (1 : ℕ) else 0) ≤ ∑ _j : S, (1 : ℕ) :=
              Finset.sum_le_sum fun j _ => by cases b j <;> simp
          _ = binCount n m v := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard]
      have hne : (∑ j : S, if b j then (1 : ℕ) else 0) ≠ w := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  · simp [hk]

lemma tiltedSubsetProb_union {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (q : ℤ → ℝ) (slope : ℤ)
    {S₁ S₂ : Finset (ZMod n)} (hdisj : Disjoint S₁ S₂) {A₁ K₁ : ℕ}
    (hA₁ : S₁.card ≤ A₁) (hK₁ : ∑ j ∈ S₁, (m j - slope).natAbs ≤ K₁)
    (w : ℕ) (k : ℤ) :
    tiltedSubsetProb m q slope (S₁ ∪ S₂) w k =
      conv2D (tiltedSubsetProb m q slope S₁) (tiltedSubsetProb m q slope S₂) A₁ K₁ w k := by
  -- Bijection `(S₁ ∪ S₂ → Bool) ≃ (S₁ → Bool) × (S₂ → Bool)`
  let e : (↥(S₁ ∪ S₂) → Bool) ≃ (S₁ → Bool) × (S₂ → Bool) :=
    { toFun := fun b => (fun j => b ⟨j.1, Finset.mem_union_left S₂ j.2⟩,
                         fun j => b ⟨j.1, Finset.mem_union_right S₁ j.2⟩)
      invFun := fun p j => if hj : j.1 ∈ S₁ then p.1 ⟨j.1, hj⟩
                           else p.2 ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hj⟩
      left_inv := fun b => by
        funext ⟨j, hj⟩; dsimp only; split_ifs with h1
        · rfl
        · rfl
      right_inv := fun ⟨b₁, b₂⟩ => by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hnot : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
          simp [hnot] }
  unfold tiltedSubsetProb
  rw [Fintype.sum_equiv e _ (fun p : (S₁ → Bool) × (S₂ → Bool) =>
    if (∑ j : S₁, if p.1 j then (1 : ℕ) else 0) + (∑ j : S₂, if p.2 j then (1 : ℕ) else 0) = w ∧
       (∑ j : S₁, if p.1 j then m j.1 - slope else 0) + (∑ j : S₂, if p.2 j then m j.1 - slope else 0) = k
    then (∏ j : S₁, if p.1 j then q (m j.1) else 1 - q (m j.1)) *
         (∏ j : S₂, if p.2 j then q (m j.1) else 1 - q (m j.1))
    else 0)]
  · rw [Fintype.sum_prod_type]
    -- Group outer sum by `(w₁, k₁) ∈ box2D A₁ K₁`
    unfold conv2D
    -- Expand RHS into a double sum over `b₁, b₂`
    have hrhs : ∑ p ∈ box2D A₁ K₁,
        (if p.1 ≤ w then
          (∑ b₁ : S₁ → Bool, if (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) = p.1 ∧
            (∑ j : S₁, if b₁ j then m j.1 - slope else 0) = p.2
            then ∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1) else 0) *
          (∑ b₂ : S₂ → Bool, if (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w - p.1 ∧
            (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k - p.2
            then ∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1) else 0)
        else 0) =
        ∑ b₁ : S₁ → Bool, ∑ b₂ : S₂ → Bool,
          if ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
              (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∈ box2D A₁ K₁ ∧
             (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
             (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k
          then (∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1)) *
               (∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1))
          else 0 := by
      have h1 : ∀ p ∈ box2D A₁ K₁,
          (if p.1 ≤ w then
            (∑ b₁ : S₁ → Bool, if (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) = p.1 ∧
              (∑ j : S₁, if b₁ j then m j.1 - slope else 0) = p.2
              then ∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1) else 0) *
            (∑ b₂ : S₂ → Bool, if (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w - p.1 ∧
              (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k - p.2
              then ∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1) else 0)
          else 0) =
          ∑ b₁ : S₁ → Bool, ∑ b₂ : S₂ → Bool,
            if p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
                    (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∧
               (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
               (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k
            then (∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1)) *
                 (∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1))
            else 0 := by
        intro p _
        split_ifs with hle
        · rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          by_cases h1 : (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) = p.1 ∧
              (∑ j : S₁, if b₁ j then m j.1 - slope else 0) = p.2
          · by_cases h2 : (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w - p.1 ∧
                (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k - p.2
            · have h3 : p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
                  (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∧
                  (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
                  (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k :=
                ⟨Prod.ext h1.1.symm h1.2.symm, by omega, by omega⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h3 hn)]
            · have h3 : ¬(p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
                  (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∧
                  (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
                  (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k) := by
                rintro ⟨hp, ha, hk⟩
                have h1' : p.1 = ∑ j : S₁, if b₁ j then (1 : ℕ) else 0 := congrArg Prod.fst hp
                have h2' : p.2 = ∑ j : S₁, if b₁ j then m j.1 - slope else 0 := congrArg Prod.snd hp
                exact h2 ⟨by omega, by omega⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                  ite_eq_right_iff.mpr (fun hp => absurd hp h2),
                  ite_eq_right_iff.mpr (fun hp => absurd hp h3), mul_zero]
          · have h3 : ¬(p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
                (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∧
                (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
                (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k) := by
              rintro ⟨hp, _, _⟩
              have h1' : p.1 = ∑ j : S₁, if b₁ j then (1 : ℕ) else 0 := congrArg Prod.fst hp
              have h2' : p.2 = ∑ j : S₁, if b₁ j then m j.1 - slope else 0 := congrArg Prod.snd hp
              exact h1 ⟨h1'.symm, h2'.symm⟩
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1),
                ite_eq_right_iff.mpr (fun hp => absurd hp h3), zero_mul]
        · symm; refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
          split_ifs with h3
          · exfalso; rcases h3 with ⟨hp, ha, _⟩
            have h1' : p.1 = ∑ j : S₁, if b₁ j then (1 : ℕ) else 0 := congrArg Prod.fst hp
            omega
          · rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hite : ∀ p ∈ box2D A₁ K₁,
          (if p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
                   (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∧
              (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
              (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k
          then (∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1)) *
               (∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1))
          else 0) =
          if ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
              (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) = p then
            (if (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) + (∑ j : S₂, if b₂ j then (1 : ℕ) else 0) = w ∧
                (∑ j : S₁, if b₁ j then m j.1 - slope else 0) + (∑ j : S₂, if b₂ j then m j.1 - slope else 0) = k
             then (∏ j : S₁, if b₁ j then q (m j.1) else 1 - q (m j.1)) *
                  (∏ j : S₂, if b₂ j then q (m j.1) else 1 - q (m j.1))
             else 0)
          else 0 := fun p _ => by
        by_cases hp : p = ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0), (∑ j : S₁, if b₁ j then m j.1 - slope else 0))
        · simp only [hp, true_and, ↓reduceIte]
        · have hp' : ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0), (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ≠ p := Ne.symm hp
          simp only [hp, hp', false_and, ↓reduceIte]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq]
      by_cases hmem : ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0), (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∈ box2D A₁ K₁
      · simp only [hmem, true_and, ↓reduceIte]
      · simp only [hmem, false_and, ↓reduceIte]
    rw [hrhs]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    have hmem : ((∑ j : S₁, if b₁ j then (1 : ℕ) else 0),
        (∑ j : S₁, if b₁ j then m j.1 - slope else 0)) ∈ box2D A₁ K₁ := by
      simp only [box2D, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have hw1 : (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) ≤ A₁ := by
        calc (∑ j : S₁, if b₁ j then (1 : ℕ) else 0) ≤ ∑ _j : S₁, (1 : ℕ) :=
              Finset.sum_le_sum fun j _ => by cases b₁ j <;> simp
          _ = S₁.card := by simp
          _ ≤ A₁ := hA₁
      have hk1 : |∑ j : S₁, if b₁ j then m j.1 - slope else 0| ≤ (K₁ : ℤ) := by
        calc |∑ j : S₁, if b₁ j then m j.1 - slope else 0|
            ≤ ∑ j : S₁, |if b₁ j then m j.1 - slope else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : S₁, ((m j.1 - slope).natAbs : ℤ) :=
              Finset.sum_le_sum fun j _ => by cases b₁ j <;> simp
          _ = ((∑ j ∈ S₁, (m j - slope).natAbs : ℕ) : ℤ) := by
              rw [Nat.cast_sum, ← Finset.sum_attach S₁ (fun j => ((m j - slope).natAbs : ℤ))]
              rfl
          _ ≤ (K₁ : ℤ) := by exact_mod_cast hK₁
      have h1' := abs_le.mp hk1
      exact ⟨by omega, h1'.1, h1'.2⟩
    simp only [hmem, true_and]
  · intro b
    have hsum1 : (∑ j : ↥(S₁ ∪ S₂), if b j then (1 : ℕ) else 0) =
        (∑ j : S₁, if (e b).1 j then (1 : ℕ) else 0) + (∑ j : S₂, if (e b).2 j then (1 : ℕ) else 0) := by
      have hsub := Finset.sum_union hdisj (f := fun j => if hj : j ∈ S₁ ∪ S₂ then if b ⟨j, hj⟩ then (1 : ℕ) else 0 else 0)
      rw [← Finset.sum_attach (S₁ ∪ S₂), ← Finset.sum_attach S₁, ← Finset.sum_attach S₂] at hsub
      simpa [e] using hsub
    have hsum2 : (∑ j : ↥(S₁ ∪ S₂), if b j then m j.1 - slope else 0) =
        (∑ j : S₁, if (e b).1 j then m j.1 - slope else 0) + (∑ j : S₂, if (e b).2 j then m j.1 - slope else 0) := by
      have hsub := Finset.sum_union hdisj (f := fun j => if hj : j ∈ S₁ ∪ S₂ then if b ⟨j, hj⟩ then m j - slope else 0 else 0)
      rw [← Finset.sum_attach (S₁ ∪ S₂), ← Finset.sum_attach S₁, ← Finset.sum_attach S₂] at hsub
      simpa [e] using hsub
    have hprod : (∏ j : ↥(S₁ ∪ S₂), if b j then q (m j.1) else 1 - q (m j.1)) =
        (∏ j : S₁, if (e b).1 j then q (m j.1) else 1 - q (m j.1)) *
        (∏ j : S₂, if (e b).2 j then q (m j.1) else 1 - q (m j.1)) := by
      have hsub := Finset.prod_union hdisj (f := fun j => if hj : j ∈ S₁ ∪ S₂ then if b ⟨j, hj⟩ then q (m j) else 1 - q (m j) else 1)
      rw [← Finset.prod_attach (S₁ ∪ S₂), ← Finset.prod_attach S₁, ← Finset.prod_attach S₂] at hsub
      simpa [e] using hsub
    rw [hsum1, hsum2, hprod]

/-- Support set of a `MergePlan` inside `ZMod n`. -/
def supportSet {n : ℕ} [NeZero n] (m : ZMod n → ℤ) : MergePlan → Finset (ZMod n)
  | bin v _ _ => Finset.univ.filter (fun j : ZMod n => m j = v)
  | repack p _ => p.supportSet m
  | shear p _ _ => p.supportSet m
  | mul a b _ _ _ _ => a.supportSet m ∪ b.supportSet m

lemma supportSet_eq_biUnion {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (p : MergePlan) :
    p.supportSet m = (p.bins.map Prod.fst).toFinset.biUnion (fun v => Finset.univ.filter (fun j : ZMod n => m j = v)) := by
  induction p with
  | bin v c _ => simp [supportSet, bins]
  | repack p _ ih => exact ih
  | shear p _ _ ih => exact ih
  | mul a b _ _ _ _ iha ihb =>
    simp only [supportSet, bins, iha, ihb, List.map_append, List.toFinset_append]
    rw [Finset.union_biUnion]

lemma supportSet_bounds {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (s : ℤ) (p : MergePlan)
    (hcnt : ∀ vc ∈ p.bins, vc.2 = binCount n m vc.1) :
    (p.supportSet m).card ≤ p.maxA ∧
    ∑ j ∈ p.supportSet m, (m j - s).natAbs ≤ p.maxK s := by
  induction p with
  | bin v c _ =>
    have hc : c = binCount n m v := hcnt (v, c) (by simp [bins])
    constructor
    · simp [supportSet, maxA, hc, binCount]
    · simp only [supportSet, maxK]
      have hcongr : ∀ j ∈ Finset.univ.filter (fun j : ZMod n => m j = v),
          (m j - s).natAbs = (v - s).natAbs := fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, ← binCount, ← hc]
  | repack p _ ih => exact ih hcnt
  | shear p _ _ ih => exact ih hcnt
  | mul a b _ _ _ _ iha ihb =>
    obtain ⟨ha1, ha2⟩ := iha (fun vc hvc => hcnt vc (by simp [bins, hvc]))
    obtain ⟨hb1, hb2⟩ := ihb (fun vc hvc => hcnt vc (by simp [bins, hvc]))
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add ha1 hb1), ?_⟩
    have hunion : ∑ j ∈ a.supportSet m ∪ b.supportSet m, (m j - s).natAbs ≤
        ∑ j ∈ a.supportSet m, (m j - s).natAbs + ∑ j ∈ b.supportSet m, (m j - s).natAbs := by
      have h := Finset.sum_union_inter (s₁ := a.supportSet m) (s₂ := b.supportSet m)
        (f := fun j => (m j - s).natAbs)
      omega
    exact hunion.trans (Nat.add_le_add ha2 hb2)

lemma dist_eq_tiltedSubsetProb {n : ℕ} [NeZero n] (m : ZMod n → ℤ) (q : ℤ → ℝ) (s : ℤ)
    (p : MergePlan) (hnd : (p.bins.map Prod.fst).Nodup)
    (hcnt : ∀ vc ∈ p.bins, vc.2 = binCount n m vc.1) (w : ℕ) (k : ℤ) :
    p.dist q s w k = tiltedSubsetProb m q s (p.supportSet m) w k := by
  induction p generalizing w k with
  | bin v c _ =>
    have hc : c = binCount n m v := hcnt (v, c) (by simp [bins])
    simp only [dist, supportSet, hc]
    exact (tiltedSubsetProb_bin m q s v w k).symm
  | repack p _ ih => exact ih hnd hcnt w k
  | shear p _ _ ih => exact ih hnd hcnt w k
  | mul a b _ _ _ _ iha ihb =>
    simp only [bins, List.map_append, List.nodup_append] at hnd
    have hcntA : ∀ vc ∈ a.bins, vc.2 = binCount n m vc.1 := fun vc hvc => hcnt vc (by simp [bins, hvc])
    have hcntB : ∀ vc ∈ b.bins, vc.2 = binCount n m vc.1 := fun vc hvc => hcnt vc (by simp [bins, hvc])
    have hdisj : Disjoint (a.supportSet m) (b.supportSet m) := by
      rw [supportSet_eq_biUnion, supportSet_eq_biUnion, Finset.disjoint_biUnion_left]
      intro v₁ hv₁
      rw [Finset.disjoint_biUnion_right]
      intro v₂ hv₂
      have hne : v₁ ≠ v₂ := hnd.2.2 v₁ (List.mem_toFinset.mp hv₁) v₂ (List.mem_toFinset.mp hv₂)
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; exact hne (h1.symm.trans h2)
    obtain ⟨hA₁, hK₁⟩ := supportSet_bounds m s a hcntA
    simp only [dist, supportSet]
    rw [tiltedSubsetProb_union m q s hdisj hA₁ hK₁]
    unfold conv2D
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [iha hnd.1 hcntA, ihb hnd.2.1 hcntB]
    · rfl

/-- Bitwise-OR `O(L)` permutation check that `bs` visits every bin `v ∈ [-L, L]`
exactly once with matching multiplicity `cnt v`. -/
def checkBins (L : ℕ) (cnt : ℤ → ℕ) (bs : List (ℤ × ℕ)) : Bool :=
  bs.length == 2 * L + 1 &&
  bs.all (fun vc => decide (-(L : ℤ) ≤ vc.1) && decide (vc.1 ≤ (L : ℤ)) && (vc.2 == cnt vc.1)) &&
  (bs.foldl (fun acc vc => acc ||| (1 <<< (vc.1 + (L : ℤ)).toNat)) 0 == (1 <<< (2 * L + 1)) - 1)

lemma foldl_or_testBit {α : Type*} (f : α → ℕ) (l : List α) (init k : ℕ) :
    (l.foldl (fun acc x => acc ||| (1 <<< f x)) init).testBit k =
      (init.testBit k || l.any (fun x => f x == k)) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases h : f a = k
    · subst h; simp
    · have h1 : (decide (f a ≤ k) && (1 : ℕ).testBit (k - f a)) = false := by
        by_cases hle : f a ≤ k
        · have hne : k - f a ≠ 0 := by omega
          have hbit : (1 : ℕ).testBit (k - f a) = false := by
            cases hm : k - f a with
            | zero => exact absurd hm hne
            | succ m => simp [Nat.testBit_succ]
          simp [hle, hbit]
        · simp [hle]
      have hb : (f a == k) = false := beq_false_of_ne h
      simp [h1, hb]

theorem checkBins_spec {L : ℕ} {cnt : ℤ → ℕ} {bs : List (ℤ × ℕ)}
    (hc : checkBins L cnt bs = true) :
    (bs.map Prod.fst).Nodup ∧
    (∀ vc ∈ bs, vc.2 = cnt vc.1) ∧
    (∀ v : ℤ, -(L : ℤ) ≤ v → v ≤ (L : ℤ) → v ∈ bs.map Prod.fst) := by
  unfold checkBins at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hall⟩, hmask⟩ := hc
  have hcover : ∀ k < 2 * L + 1, ∃ i : Fin (2 * L + 1),
      ((bs.get ⟨i.1, by omega⟩).1 + (L : ℤ)).toNat = k := by
    intro k hk
    have hbit : ((bs.foldl (fun acc vc => acc ||| (1 <<< (vc.1 + (L : ℤ)).toNat)) 0)).testBit k = true := by
      rw [hmask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hk
    rw [foldl_or_testBit] at hbit
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, beq_iff_eq] at hbit
    obtain ⟨vc, hvc, hvk⟩ := hbit
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvc
    exact ⟨⟨i, by omega⟩, hvk⟩
  let g : Fin (2 * L + 1) → Fin (2 * L + 1) := fun i =>
    ⟨((bs.get ⟨i.1, by omega⟩).1 + (L : ℤ)).toNat, by
      have hmem := hall _ (List.get_mem bs ⟨i.1, by omega⟩)
      omega⟩
  have hg_surj : Function.Surjective g := fun k => by
    obtain ⟨i, hi⟩ := hcover k.1 k.2
    exact ⟨i, Fin.ext hi⟩
  have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
  refine ⟨?_, fun vc hvc => (hall vc hvc).2, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i₁ i₂ h
    have hi1 : i₁.1 < 2 * L + 1 := by
      have h1 := i₁.2; simp only [List.length_map, hlen] at h1; exact h1
    have hi2 : i₂.1 < 2 * L + 1 := by
      have h2 := i₂.2; simp only [List.length_map, hlen] at h2; exact h2
    have heq : (bs.get ⟨i₁.1, by omega⟩).1 = (bs.get ⟨i₂.1, by omega⟩).1 := by
      simpa using h
    have hg_eq : g ⟨i₁.1, hi1⟩ = g ⟨i₂.1, hi2⟩ := Fin.ext (by dsimp only [g]; rw [heq])
    have := hg_inj hg_eq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro v hv1 hv2
    obtain ⟨i, hi⟩ := hcover (v + (L : ℤ)).toNat (by omega)
    have hmem := hall _ (List.get_mem bs ⟨i.1, by omega⟩)
    have hveq : (bs.get ⟨i.1, by omega⟩).1 = v := by omega
    rw [← hveq]
    exact List.mem_map.mpr ⟨bs.get ⟨i.1, by omega⟩, List.get_mem _ _, rfl⟩

/-- Master bridge: a verified `MergePlan` computes `tiltedProb n L m κ T w k` at `(w, k - w * slope)`. -/
theorem dist_eq_tiltedProb {n L : ℕ} [NeZero n] {m : ZMod n → ℤ}
    (hm : ∀ j : ZMod n, m j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ))
    (κ T : ℝ) (slope : ℤ) (p : MergePlan)
    (hbins : checkBins L (binCount n m) p.bins = true) (w : ℕ) (k : ℤ) :
    p.dist (tiltedQ L κ T) slope w (k - (w : ℤ) * slope) = tiltedProb n L m κ T w k := by
  obtain ⟨hnd, hcnt, hcov⟩ := checkBins_spec hbins
  rw [p.dist_eq_tiltedSubsetProb m (tiltedQ L κ T) slope hnd hcnt]
  have huniv : p.supportSet m = Finset.univ := by
    rw [p.supportSet_eq_biUnion]
    ext j
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hj := Finset.mem_Icc.mp (hm j)
    exact ⟨m j, hcov (m j) hj.1 hj.2, rfl⟩
  rw [huniv]
  exact tiltedSubsetProb_univ m κ T slope w k

end MergePlan

end FourierBounds.Cert
