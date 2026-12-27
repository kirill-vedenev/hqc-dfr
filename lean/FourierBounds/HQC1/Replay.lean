module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.Cyclic2DData

/-! Replay the existing verifier in separate reductions. Every intermediate value
is checked by the kernel. The last theorem returns the original Boolean equality. -/

@[expose] public section
namespace FourierBounds.HQC1.Replay
open FourierBounds.Cert

def same : BinTree Dyad → BinTree Dyad → Bool
  | .leaf d, .leaf e => decide (d = e)
  | .node a b, .node x y => same a x && same b y
  | _, _ => false

theorem same_eq : ∀ {t u : BinTree Dyad}, same t u = true → t = u
  | .leaf _, .leaf _, h => by simpa [same] using h
  | .node a b, .node x y, h => by
    simp only [same, Bool.and_eq_true] at h
    exact congrArg₂ BinTree.node (same_eq h.1) (same_eq h.2)
  | .node _ _, .leaf _, h | .leaf _, .node _ _, h => by simp [same] at h

def valid (cert : Cyclic2DCert) : Bool :=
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
  basicOk && aOk && gridOk

def zeroTree := BinTree.ofFn (fun _ => Dyad.zero) 10 0 1

def lowerTree (c : Cyclic2DCert) :=
  binProdLoListOuter c.B_lo c.ΔP (zipGridLo c.rWr.toList c.FLWr.toList)
    (zipGridLo c.rW.toList c.FLW.toList) zeroTree

def upperTree (c : Cyclic2DCert) :=
  binProdHiListOuter c.B_hi c.ΔP (zipGridHi c.wr c.rWr.toList c.FHWr.toList)
    (zipGridHi c.w c.rW.toList c.FHW.toList) zeroTree

def lo (a : AcosTableCert) (c : Cyclic2DCert) (q : BinTree Dyad) :=
  let inv := Dyad.divHi 64 Dyad.one (Dyad.ofNat c.n)
  sum2DLoOuter inv ((Dyad.mk 1 (-1)).subLo inv) (buildAcosTree a) q
    (buildSufLoGo q (c.B_lo + 1) Dyad.zero zeroTree)
    (c.aHi.num.toNat * c.ΔP.den) (c.ΔP.num.toNat * c.aHi.den) c.B_lo

def hi (a : AcosTableCert) (c : Cyclic2DCert) (q : BinTree Dyad) :=
  let inv := Dyad.divHi 64 Dyad.one (Dyad.ofNat c.n)
  sum2DHiOuter inv (buildAcosTree a) q
    (buildSufHiGo q (c.B_hi + 2) Dyad.zero zeroTree)
    (c.aLo.num.toNat * c.ΔP.den) (c.ΔP.num.toNat * c.aLo.den) c.B_hi

theorem lo_add {a : AcosTableCert} {c : Cyclic2DCert} {q : BinTree Dyad}
    (i k t : ℕ) (u : Dyad) :
    lo a c q (k + t) i u = lo a c q t (i + k) (lo a c q k i u) := by
  induction k generalizing i u with
  | zero => simp [lo, sum2DLoOuter]
  | succ k ih =>
    unfold lo at *
    rw [Nat.succ_add, sum2DLoOuter, ih, sum2DLoOuter, show i + 1 + k = i + k.succ by omega]

theorem hi_add {a : AcosTableCert} {c : Cyclic2DCert} {q : BinTree Dyad}
    (i k t : ℕ) (u : Dyad) :
    hi a c q (k + t) i u = hi a c q t (i + k) (hi a c q k i u) := by
  induction k generalizing i u with
  | zero => simp [hi, sum2DHiOuter]
  | succ k ih =>
    unfold hi at *
    rw [Nat.succ_add, sum2DHiOuter, ih, sum2DHiOuter, show i + 1 + k = i + k.succ by omega]

theorem lo_join {a : AcosTableCert} {c : Cyclic2DCert} {q : BinTree Dyad}
    {i k t : ℕ} {u v w : Dyad}
    (h₁ : lo a c q k i u = v) (h₂ : lo a c q t (i + k) v = w) :
    lo a c q (k + t) i u = w := by
  rw [lo_add, h₁, h₂]

theorem hi_join {a : AcosTableCert} {c : Cyclic2DCert} {q : BinTree Dyad}
    {i k t : ℕ} {u v w : Dyad}
    (h₁ : hi a c q k i u = v) (h₂ : hi a c q t (i + k) v = w) :
    hi a c q (k + t) i u = w := by
  rw [hi_add, h₁, h₂]

theorem accept {a : AcosTableCert} {c : Cyclic2DCert} {ql qh : BinTree Dyad} {l h : Dyad}
    (hv : valid c = true)
    (hl : same (lowerTree c) ql = true) (hh : same (upperTree c) qh = true)
    (hlo : lo a c ql (c.B_lo + 1) 0 Dyad.zero = l)
    (hhi : hi a c qh (c.B_hi + 2) 0 Dyad.zero = h)
    (ht : (c.lCycLo.le l && h.le c.uCycHi) = true) :
    verifyCyclic2D a c = true := by
  change (if valid c then
      c.lCycLo.le (lo a c (lowerTree c) (c.B_lo + 1) 0 Dyad.zero) &&
        (hi a c (upperTree c) (c.B_hi + 2) 0 Dyad.zero).le c.uCycHi
      else false) = true
  rw [ite_eq_left hv, same_eq hl, same_eq hh, hlo, hhi]
  exact ht

end FourierBounds.HQC1.Replay
