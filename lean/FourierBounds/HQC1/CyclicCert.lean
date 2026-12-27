module

public import FourierBounds.HQC1.Replay40
public import FourierBounds.HQC1.Replay100
public import FourierBounds.HQC1.Replay200
public import FourierBounds.HQC1.Replay275

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.Cyclic2DData
public import FourierBounds.HQC1.TiltCerts.WLo_2
public import FourierBounds.HQC1.TiltCerts.WLo_3
public import FourierBounds.HQC1.TiltCerts.WLo_4
public import FourierBounds.HQC1.TiltCerts.WLo_5
public import FourierBounds.HQC1.TiltCerts.WLo_6
public import FourierBounds.HQC1.TiltCerts.WHi_0
public import FourierBounds.HQC1.TiltCerts.WHi_1
public import FourierBounds.HQC1.TiltCerts.WHi_2
public import FourierBounds.HQC1.TiltCerts.WHi_3
public import FourierBounds.HQC1.TiltCerts.WHi_4
public import FourierBounds.HQC1.TiltCerts.WHi_5
public import FourierBounds.HQC1.TiltCerts.WHi_6
public import FourierBounds.HQC1.TiltCerts.WrLo_2
public import FourierBounds.HQC1.TiltCerts.WrLo_3
public import FourierBounds.HQC1.TiltCerts.WrLo_4
public import FourierBounds.HQC1.TiltCerts.WrLo_5
public import FourierBounds.HQC1.TiltCerts.WrLo_6
public import FourierBounds.HQC1.TiltCerts.WrHi_0
public import FourierBounds.HQC1.TiltCerts.WrHi_1
public import FourierBounds.HQC1.TiltCerts.WrHi_2
public import FourierBounds.HQC1.TiltCerts.WrHi_3
public import FourierBounds.HQC1.TiltCerts.WrHi_4
public import FourierBounds.HQC1.TiltCerts.WrHi_5
public import FourierBounds.HQC1.TiltCerts.WrHi_6

/-!
# HQC-1 Certified Two-Sided Cyclic Enclosures

The 24 tilt certificates bound the radial probabilities on the two grids.
The four imported Replay modules check the same two-dimensional sums in parts.
Together these proofs give both cyclic bounds at each of the four thresholds
for every nonzero frequency.
-/

@[expose] public section

namespace FourierBounds.HQC1

open FourierBounds.Cert

/-! ### `O(8 · M)` Sorted-Head Radial Grid Coverage Checkers -/

lemma probSingle_tail_nonneg {n w : ℕ} [NeZero n] (f : ZMod n) (r : ℝ) :
    0 ≤ probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) :=
  expectSingle_nonneg fun _ _ => by split_ifs <;> norm_num

lemma probSingle_tail_le_one {n w : ℕ} [NeZero n] (hw : w ≤ n) (f : ZMod n) (r : ℝ) :
    probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) ≤ 1 := by
  have h1 : probSingle n w (fun S => r ≤ ‖fourierCoeff n f S‖) ≤ expectSingle n w (fun _ => (1 : ℝ)) :=
    expectSingle_mono fun _ _ => by dsimp only; split_ifs <;> norm_num
  rwa [expectSingle_const hw] at h1

lemma probSingle_tail_zero {n w : ℕ} [NeZero n] (hw : w ≤ n) (f : ZMod n) :
    probSingle n w (fun S => (0 : ℝ) ≤ ‖fourierCoeff n f S‖) = 1 := by
  have heq : probSingle n w (fun S => (0 : ℝ) ≤ ‖fourierCoeff n f S‖) = expectSingle n w (fun _ => (1 : ℝ)) := by
    unfold probSingle
    congr 1; funext S; simp [norm_nonneg]
  rw [heq, expectSingle_const hw]

lemma probSingle_tail_anti {n w : ℕ} [NeZero n] (f : ZMod n) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    probSingle n w (fun S => r₂ ≤ ‖fourierCoeff n f S‖) ≤
      probSingle n w (fun S => r₁ ≤ ‖fourierCoeff n f S‖) :=
  expectSingle_mono fun _ _ => by
    dsimp only; split_ifs with h2 h1
    · exact le_rfl
    · exfalso; exact h1 (h12.trans h2)
    · norm_num
    · exact le_rfl

/-- Pop the first matching head `(q :: qs)` with `r ≤ q.r` and `fl ≤ q.targetFL`. -/
def popMatchLo (r : ℚ) (fl : Dyad) : List (List AbelQueryLo) → Option (List (List AbelQueryLo))
  | [] => none
  | [] :: rest => (popMatchLo r fl rest).map ([] :: ·)
  | (q :: qs) :: rest =>
    if decide (r ≤ q.r) && fl.le q.targetFL then some (qs :: rest)
    else (popMatchLo r fl rest).map ((q :: qs) :: ·)

lemma popMatchLo_spec {r : ℚ} {fl : Dyad} :
    ∀ {qss qss' : List (List AbelQueryLo)},
      popMatchLo r fl qss = some qss' →
      (∃ qs ∈ qss, ∃ q ∈ qs, r ≤ q.r ∧ fl.le q.targetFL = true) ∧
      (∀ qs' ∈ qss', ∀ q ∈ qs', ∃ qs ∈ qss, q ∈ qs)
  | [], _, h => by simp [popMatchLo] at h
  | [] :: rest, qss', h => by
    unfold popMatchLo at h
    cases hm : popMatchLo r fl rest with
    | none => simp [hm] at h
    | some rest' =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨⟨qs, hqs, q, hq, hok⟩, hsub⟩ := popMatchLo_spec hm
      refine ⟨⟨qs, List.mem_cons_of_mem _ hqs, q, hq, hok⟩, fun qs' hqs' q' hq' => ?_⟩
      rcases List.mem_cons.mp hqs' with rfl | hmem
      · simp at hq'
      · obtain ⟨qs0, hqs0, hq0⟩ := hsub qs' hmem q' hq'
        exact ⟨qs0, List.mem_cons_of_mem _ hqs0, hq0⟩
  | (q0 :: qs0) :: rest, qss', h => by
    unfold popMatchLo at h
    split_ifs at h with hok
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨⟨q0 :: qs0, List.mem_cons_self, q0, List.mem_cons_self, hok⟩, fun qs' hqs' q' hq' => ?_⟩
      rcases List.mem_cons.mp hqs' with rfl | hmem
      · exact ⟨q0 :: qs', List.mem_cons_self, List.mem_cons_of_mem _ hq'⟩
      · exact ⟨qs', List.mem_cons_of_mem _ hmem, hq'⟩
    · cases hm : popMatchLo r fl rest with
      | none => simp [hm] at h
      | some rest' =>
        simp only [hm, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨⟨qs, hqs, q, hq, hok'⟩, hsub⟩ := popMatchLo_spec hm
        refine ⟨⟨qs, List.mem_cons_of_mem _ hqs, q, hq, hok'⟩, fun qs' hqs' q' hq' => ?_⟩
        rcases List.mem_cons.mp hqs' with rfl | hmem
        · exact ⟨q0 :: qs0, List.mem_cons_self, hq'⟩
        · obtain ⟨qs1, hqs1, hq1⟩ := hsub qs' hmem q' hq'
          exact ⟨qs1, List.mem_cons_of_mem _ hqs1, hq1⟩

def checkGridCoveredLo : List ℚ → List Dyad → List (List AbelQueryLo) → Bool
  | [], [], _ => true
  | r :: rs, fl :: fls, qss =>
    if (fl.m == 0) || ((r == 0) && (fl == Dyad.one)) then
      checkGridCoveredLo rs fls qss
    else
      match popMatchLo r fl qss with
      | some qss' => checkGridCoveredLo rs fls qss'
      | none => false
  | _, _, _ => false

lemma checkGridCoveredLo_sound {n w : ℕ} [NeZero n] (hw : w ≤ n) (f : ZMod n) :
    ∀ (rs : List ℚ) (fls : List Dyad) (qss : List (List AbelQueryLo)),
      (∀ qs ∈ qss, ∀ q ∈ qs, q.targetFL.val ≤ probSingle n w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff n f S‖)) →
      checkGridCoveredLo rs fls qss = true →
      ∀ i < rs.length,
        (fls.getD i Dyad.zero).val ≤ probSingle n w (fun S => (rs.getD i 0 : ℝ) ≤ ‖fourierCoeff n f S‖)
  | [], [], _, _, _, _, hi => by simp at hi
  | [], _ :: _, _, _, h, _, _ => by simp [checkGridCoveredLo] at h
  | _ :: _, [], _, _, h, _, _ => by simp [checkGridCoveredLo] at h
  | r :: rs, fl :: fls, qss, hqss, hc, i, hi => by
    unfold checkGridCoveredLo at hc
    split_ifs at hc with htriv
    · cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htriv
        rcases htriv with hm0 | ⟨rfl, rfl⟩
        · simp only [Dyad.val, hm0, Nat.cast_zero, zero_mul]
          exact probSingle_tail_nonneg f _
        · simp only [Dyad.val_one, Rat.cast_zero]
          rw [probSingle_tail_zero hw f]
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getD_cons_succ] using checkGridCoveredLo_sound hw f rs fls qss hqss hc i' (by omega)
    · cases hm : popMatchLo r fl qss with
      | none => simp [hm] at hc
      | some qss' =>
        simp only [hm] at hc
        obtain ⟨⟨qs, hqs, q, hq, hrle, hflle⟩, hsub⟩ := popMatchLo_spec hm
        have hqss' : ∀ qs' ∈ qss', ∀ q' ∈ qs',
            q'.targetFL.val ≤ probSingle n w (fun S => (q'.r : ℝ) ≤ ‖fourierCoeff n f S‖) := by
          intro qs' hqs' q' hq'
          obtain ⟨qs0, hqs0, hq0⟩ := hsub qs' hqs' q' hq'
          exact hqss qs0 hqs0 q' hq0
        cases i with
        | zero =>
          simp only [List.getD_cons_zero]
          exact (Dyad.val_le_of_le hflle).trans
            ((hqss qs hqs q hq).trans (probSingle_tail_anti f (by exact_mod_cast hrle)))
        | succ i' =>
          simp only [List.length_cons] at hi
          simpa only [List.getD_cons_succ] using checkGridCoveredLo_sound hw f rs fls qss' hqss' hc i' (by omega)

/-- Pop the first matching head `(q :: qs)` with `q.r ≤ r`. -/
def popMatchHi (r : ℚ) : List (List AbelQueryHi) → Option (Dyad × List (List AbelQueryHi))
  | [] => none
  | [] :: rest => (popMatchHi r rest).map (fun p => (p.1, [] :: p.2))
  | (q :: qs) :: rest =>
    if decide (q.r ≤ r) then some (q.targetFH, qs :: rest)
    else (popMatchHi r rest).map (fun p => (p.1, (q :: qs) :: p.2))

lemma popMatchHi_spec {r : ℚ} :
    ∀ {qss qss' : List (List AbelQueryHi)} {d : Dyad},
      popMatchHi r qss = some (d, qss') →
      (∃ qs ∈ qss, ∃ q ∈ qs, q.r ≤ r ∧ q.targetFH = d) ∧
      (∀ qs' ∈ qss', ∀ q ∈ qs', ∃ qs ∈ qss, q ∈ qs)
  | [], _, _, h => by simp [popMatchHi] at h
  | [] :: rest, qss', d, h => by
    unfold popMatchHi at h
    cases hm : popMatchHi r rest with
    | none => simp [hm] at h
    | some p =>
      rcases p with ⟨d0, rest'⟩
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨qs, hqs, q, hq, hok⟩, hsub⟩ := popMatchHi_spec hm
      refine ⟨⟨qs, List.mem_cons_of_mem _ hqs, q, hq, hok⟩, fun qs' hqs' q' hq' => ?_⟩
      rcases List.mem_cons.mp hqs' with rfl | hmem
      · simp at hq'
      · obtain ⟨qs0, hqs0, hq0⟩ := hsub qs' hmem q' hq'
        exact ⟨qs0, List.mem_cons_of_mem _ hqs0, hq0⟩
  | (q0 :: qs0) :: rest, qss', d, h => by
    unfold popMatchHi at h
    split_ifs at h with hok
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [decide_eq_true_eq] at hok
      refine ⟨⟨q0 :: qs0, List.mem_cons_self, q0, List.mem_cons_self, hok, rfl⟩, fun qs' hqs' q' hq' => ?_⟩
      rcases List.mem_cons.mp hqs' with rfl | hmem
      · exact ⟨q0 :: qs', List.mem_cons_self, List.mem_cons_of_mem _ hq'⟩
      · exact ⟨qs', List.mem_cons_of_mem _ hmem, hq'⟩
    · cases hm : popMatchHi r rest with
      | none => simp [hm] at h
      | some p =>
        rcases p with ⟨d0, rest'⟩
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨⟨qs, hqs, q, hq, hok'⟩, hsub⟩ := popMatchHi_spec hm
        refine ⟨⟨qs, List.mem_cons_of_mem _ hqs, q, hq, hok'⟩, fun qs' hqs' q' hq' => ?_⟩
        rcases List.mem_cons.mp hqs' with rfl | hmem
        · exact ⟨q0 :: qs0, List.mem_cons_self, hq'⟩
        · obtain ⟨qs1, hqs1, hq1⟩ := hsub qs' hmem q' hq'
          exact ⟨qs1, List.mem_cons_of_mem _ hqs1, hq1⟩

def checkGridCoveredHi (prevR : ℚ) (curFH : Dyad) : List ℚ → List Dyad → List (List AbelQueryHi) → Bool
  | [], [], _ => true
  | r :: rs, fh :: fhs, qss =>
    if decide (prevR ≤ r) then
      match popMatchHi r qss with
      | some (d, qss') =>
        let cur' := if d.le curFH then d else curFH
        if cur'.le fh then checkGridCoveredHi r cur' rs fhs qss' else false
      | none =>
        if curFH.le fh then checkGridCoveredHi r curFH rs fhs qss else false
    else false
  | _, _, _ => false

lemma checkGridCoveredHi_sound {n w : ℕ} [NeZero n] (f : ZMod n) :
    ∀ (rs : List ℚ) (fhs : List Dyad) (prevR : ℚ) (curFH : Dyad) (qss : List (List AbelQueryHi)),
      probSingle n w (fun S => (prevR : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ curFH.val →
      (∀ qs ∈ qss, ∀ q ∈ qs, probSingle n w (fun S => (q.r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ q.targetFH.val) →
      checkGridCoveredHi prevR curFH rs fhs qss = true →
      ∀ i < rs.length,
        probSingle n w (fun S => (rs.getD i 0 : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ (fhs.getD i Dyad.zero).val
  | [], [], _, _, _, _, _, _, _, hi => by simp at hi
  | [], _ :: _, _, _, _, _, _, h, _, _ => by simp [checkGridCoveredHi] at h
  | _ :: _, [], _, _, _, _, _, h, _, _ => by simp [checkGridCoveredHi] at h
  | r :: rs, fh :: fhs, prevR, curFH, qss, hprev, hqss, hc, i, hi => by
    unfold checkGridCoveredHi at hc
    simp only [Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hle, hc⟩ := hc
    have hr_prev : probSingle n w (fun S => (r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ curFH.val :=
      (probSingle_tail_anti f (by exact_mod_cast hle)).trans hprev
    cases hm : popMatchHi r qss with
    | none =>
      simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hfh, hc⟩ := hc
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        exact hr_prev.trans (Dyad.val_le_of_le hfh)
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getD_cons_succ] using checkGridCoveredHi_sound f rs fhs r curFH qss hr_prev hqss hc i' (by omega)
    | some p =>
      rcases p with ⟨d, qss'⟩
      simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hfh, hc⟩ := hc
      obtain ⟨⟨qs, hqs, q, hq, hqr, hqd⟩, hsub⟩ := popMatchHi_spec hm
      have hr_d : probSingle n w (fun S => (r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ d.val := by
        rw [← hqd]
        exact (probSingle_tail_anti f (by exact_mod_cast hqr)).trans (hqss qs hqs q hq)
      have hr_cur' : probSingle n w (fun S => (r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤
          (if d.le curFH then d else curFH).val := by
        split_ifs <;> assumption
      have hqss' : ∀ qs' ∈ qss', ∀ q' ∈ qs',
          probSingle n w (fun S => (q'.r : ℝ) ≤ ‖fourierCoeff n f S‖) ≤ q'.targetFH.val := by
        intro qs' hqs' q' hq'
        obtain ⟨qs0, hqs0, hq0⟩ := hsub qs' hqs' q' hq'
        exact hqss qs0 hqs0 q' hq0
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        exact hr_cur'.trans (Dyad.val_le_of_le hfh)
      | succ i' =>
        simp only [List.length_cons] at hi
        simpa only [List.getD_cons_succ] using
          checkGridCoveredHi_sound f rs fhs r (if d.le curFH then d else curFH) qss' hr_cur' hqss' hc i' (by omega)

/-! ### Active Query Lists & Kernel-Verified Grid Coverage -/

def queriesWLo : List (List AbelQueryLo) :=
  [Data.tiltLoW_2.queries, Data.tiltLoW_3.queries, Data.tiltLoW_4.queries,
   Data.tiltLoW_5.queries, Data.tiltLoW_6.queries]

def queriesWHi : List (List AbelQueryHi) :=
  [Data.tiltHiW_0.queries, Data.tiltHiW_1.queries, Data.tiltHiW_2.queries, Data.tiltHiW_3.queries,
   Data.tiltHiW_4.queries, Data.tiltHiW_5.queries, Data.tiltHiW_6.queries]

def queriesWrLo : List (List AbelQueryLo) :=
  [Data.tiltLoWr_2.queries, Data.tiltLoWr_3.queries, Data.tiltLoWr_4.queries,
   Data.tiltLoWr_5.queries, Data.tiltLoWr_6.queries]

def queriesWrHi : List (List AbelQueryHi) :=
  [Data.tiltHiWr_0.queries, Data.tiltHiWr_1.queries, Data.tiltHiWr_2.queries, Data.tiltHiWr_3.queries,
   Data.tiltHiWr_4.queries, Data.tiltHiWr_5.queries, Data.tiltHiWr_6.queries]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cov_WLo : checkGridCoveredLo Data.rW.toList Data.FLW.toList queriesWLo = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cov_WHi : checkGridCoveredHi 0 Dyad.one Data.rW.toList Data.FHW.toList queriesWHi = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cov_WrLo : checkGridCoveredLo Data.rWr.toList Data.FLWr.toList queriesWrLo = true := by
  decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cov_WrHi : checkGridCoveredHi 0 Dyad.one Data.rWr.toList Data.FHWr.toList queriesWrHi = true := by
  decide +kernel

lemma hqc1_FLW_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ i : Fin Data.rW.size,
      (Data.FLW.getD i.val Dyad.zero).val ≤
        probSingle 17669 67 (fun S => (Data.rW.getD i.val 0 : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
  have hall : ∀ qs ∈ queriesWLo, ∀ q ∈ qs,
      q.targetFL.val ≤ probSingle 17669 67 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
    intro qs hqs q hq
    simp only [queriesWLo, List.mem_cons, List.not_mem_nil, or_false] at hqs
    rcases hqs with rfl | rfl | rfl | rfl | rfl
    · exact TiltCerts.tiltLoW_2_bounds hf q hq
    · exact TiltCerts.tiltLoW_3_bounds hf q hq
    · exact TiltCerts.tiltLoW_4_bounds hf q hq
    · exact TiltCerts.tiltLoW_5_bounds hf q hq
    · exact TiltCerts.tiltLoW_6_bounds hf q hq
  intro i
  simpa only [array_getD_eq_toList_getD] using
    checkGridCoveredLo_sound (by omega) f Data.rW.toList Data.FLW.toList queriesWLo hall hqc1_cov_WLo i.val
      (by rw [Array.length_toList]; exact i.isLt)

lemma hqc1_FHW_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ i : Fin Data.rW.size,
      probSingle 17669 67 (fun S => (Data.rW.getD i.val 0 : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤
        (Data.FHW.getD i.val Dyad.zero).val := by
  have hall : ∀ qs ∈ queriesWHi, ∀ q ∈ qs,
      probSingle 17669 67 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
    intro qs hqs q hq
    simp only [queriesWHi, List.mem_cons, List.not_mem_nil, or_false] at hqs
    rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact TiltCerts.tiltHiW_0_bounds hf q hq
    · exact TiltCerts.tiltHiW_1_bounds hf q hq
    · exact TiltCerts.tiltHiW_2_bounds hf q hq
    · exact TiltCerts.tiltHiW_3_bounds hf q hq
    · exact TiltCerts.tiltHiW_4_bounds hf q hq
    · exact TiltCerts.tiltHiW_5_bounds hf q hq
    · exact TiltCerts.tiltHiW_6_bounds hf q hq
  intro i
  simpa only [array_getD_eq_toList_getD] using
    checkGridCoveredHi_sound f Data.rW.toList Data.FHW.toList 0 Dyad.one queriesWHi
      (by simp only [Dyad.val_one]; exact probSingle_tail_le_one (by omega) f _)
      hall hqc1_cov_WHi i.val (by rw [Array.length_toList]; exact i.isLt)

lemma hqc1_FLWr_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ j : Fin Data.rWr.size,
      (Data.FLWr.getD j.val Dyad.zero).val ≤
        probSingle 17669 76 (fun S => (Data.rWr.getD j.val 0 : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
  have hall : ∀ qs ∈ queriesWrLo, ∀ q ∈ qs,
      q.targetFL.val ≤ probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
    intro qs hqs q hq
    simp only [queriesWrLo, List.mem_cons, List.not_mem_nil, or_false] at hqs
    rcases hqs with rfl | rfl | rfl | rfl | rfl
    · exact TiltCerts.tiltLoWr_2_bounds hf q hq
    · exact TiltCerts.tiltLoWr_3_bounds hf q hq
    · exact TiltCerts.tiltLoWr_4_bounds hf q hq
    · exact TiltCerts.tiltLoWr_5_bounds hf q hq
    · exact TiltCerts.tiltLoWr_6_bounds hf q hq
  intro j
  simpa only [array_getD_eq_toList_getD] using
    checkGridCoveredLo_sound (by omega) f Data.rWr.toList Data.FLWr.toList queriesWrLo hall hqc1_cov_WrLo j.val
      (by rw [Array.length_toList]; exact j.isLt)

lemma hqc1_FHWr_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ j : Fin Data.rWr.size,
      probSingle 17669 76 (fun S => (Data.rWr.getD j.val 0 : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤
        (Data.FHWr.getD j.val Dyad.zero).val := by
  have hall : ∀ qs ∈ queriesWrHi, ∀ q ∈ qs,
      probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
    intro qs hqs q hq
    simp only [queriesWrHi, List.mem_cons, List.not_mem_nil, or_false] at hqs
    rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact TiltCerts.tiltHiWr_0_bounds hf q hq
    · exact TiltCerts.tiltHiWr_1_bounds hf q hq
    · exact TiltCerts.tiltHiWr_2_bounds hf q hq
    · exact TiltCerts.tiltHiWr_3_bounds hf q hq
    · exact TiltCerts.tiltHiWr_4_bounds hf q hq
    · exact TiltCerts.tiltHiWr_5_bounds hf q hq
    · exact TiltCerts.tiltHiWr_6_bounds hf q hq
  intro j
  simpa only [array_getD_eq_toList_getD] using
    checkGridCoveredHi_sound f Data.rWr.toList Data.FHWr.toList 0 Dyad.one queriesWrHi
      (by simp only [Dyad.val_one]; exact probSingle_tail_le_one (by omega) f _)
      hall hqc1_cov_WrHi j.val (by rw [Array.length_toList]; exact j.isLt)

/-! ### Kernel-Verified 2D Cyclic Two-Sided Enclosures (`η ∈ {40, 100, 200, 275}`) -/

theorem hqc1_cyclic_eta40 (f : ZMod 17669) (hf : f ≠ 0) :
    Data.cyclic2DCert_40.lCycLo.val ≤ probCyclic 17669 67 76 f (threshA 17669 67 76 40) ∧
    probCyclic 17669 67 76 f (threshA 17669 67 76 40) ≤ Data.cyclic2DCert_40.uCycHi.val := by
  have : Fact (Nat.Prime Data.cyclic2DCert_40.n) := hqc1_prime
  simpa [Data.cyclic2DCert_40] using
    verifyCyclic2D_sound Data.acosTable Data.cyclic2DCert_40 hf hqc1_acos_ok
      (hqc1_FLW_bounds hf) (hqc1_FHW_bounds hf) (hqc1_FLWr_bounds hf) (hqc1_FHWr_bounds hf)
      hqc1_cyclic2d_40_ok

theorem hqc1_cyclic_eta100 (f : ZMod 17669) (hf : f ≠ 0) :
    Data.cyclic2DCert_100.lCycLo.val ≤ probCyclic 17669 67 76 f (threshA 17669 67 76 100) ∧
    probCyclic 17669 67 76 f (threshA 17669 67 76 100) ≤ Data.cyclic2DCert_100.uCycHi.val := by
  have : Fact (Nat.Prime Data.cyclic2DCert_100.n) := hqc1_prime
  simpa [Data.cyclic2DCert_100] using
    verifyCyclic2D_sound Data.acosTable Data.cyclic2DCert_100 hf hqc1_acos_ok
      (hqc1_FLW_bounds hf) (hqc1_FHW_bounds hf) (hqc1_FLWr_bounds hf) (hqc1_FHWr_bounds hf)
      hqc1_cyclic2d_100_ok

theorem hqc1_cyclic_eta200 (f : ZMod 17669) (hf : f ≠ 0) :
    Data.cyclic2DCert_200.lCycLo.val ≤ probCyclic 17669 67 76 f (threshA 17669 67 76 200) ∧
    probCyclic 17669 67 76 f (threshA 17669 67 76 200) ≤ Data.cyclic2DCert_200.uCycHi.val := by
  have : Fact (Nat.Prime Data.cyclic2DCert_200.n) := hqc1_prime
  simpa [Data.cyclic2DCert_200] using
    verifyCyclic2D_sound Data.acosTable Data.cyclic2DCert_200 hf hqc1_acos_ok
      (hqc1_FLW_bounds hf) (hqc1_FHW_bounds hf) (hqc1_FLWr_bounds hf) (hqc1_FHWr_bounds hf)
      hqc1_cyclic2d_200_ok

theorem hqc1_cyclic_eta275 (f : ZMod 17669) (hf : f ≠ 0) :
    Data.cyclic2DCert_275.lCycLo.val ≤ probCyclic 17669 67 76 f (threshA 17669 67 76 275) ∧
    probCyclic 17669 67 76 f (threshA 17669 67 76 275) ≤ Data.cyclic2DCert_275.uCycHi.val := by
  have : Fact (Nat.Prime Data.cyclic2DCert_275.n) := hqc1_prime
  simpa [Data.cyclic2DCert_275] using
    verifyCyclic2D_sound Data.acosTable Data.cyclic2DCert_275 hf hqc1_acos_ok
      (hqc1_FLW_bounds hf) (hqc1_FHW_bounds hf) (hqc1_FLWr_bounds hf) (hqc1_FHWr_bounds hf)
      hqc1_cyclic2d_275_ok

end FourierBounds.HQC1
