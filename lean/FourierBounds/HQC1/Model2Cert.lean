module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.Model2Data

/-!
# HQC-1 Certified Model 2 Upper Bounds

Kernel-verifies (`decide +kernel`) the 1D Kronecker-packed `PW(17669, 67, 76)` lower bound
and all four Model 2 single-frequency upper bounds (`η ∈ {40, 100, 200, 275}`), universally
over every nonzero frequency `f : ZMod 17669`.
-/

@[expose] public section

namespace FourierBounds.HQC1

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_pw_ok : verifyPW 17669 67 76 Data.pwPlan Data.pwTarget = true := by decide +kernel

theorem hqc1_pw_lb : (Data.pwTarget : ℝ) / (unit64 : ℝ) ≤ PW 17669 67 76 :=
  verifyPW_sound (by omega) (by omega) hqc1_pw_ok

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_model2_40_ok : verifyModel2Cert Data.model2Cert_40 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_model2_100_ok : verifyModel2Cert Data.model2Cert_100 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_model2_200_ok : verifyModel2Cert Data.model2Cert_200 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_model2_275_ok : verifyModel2Cert Data.model2Cert_275 = true := by decide +kernel

theorem hqc1_model2_eta40 (f : ZMod 17669) (hf : f ≠ 0) :
    probModel2 17669 67 76 f (threshA 17669 67 76 40) ≤ (2 : ℝ) ^ (-(5219 : ℝ) / 100) := by
  have : Fact (Nat.Prime Data.model2Cert_40.n) := hqc1_prime
  simpa [Data.model2Cert_40] using verifyModel2Cert_sound Data.model2Cert_40 hf hqc1_pw_lb hqc1_model2_40_ok

theorem hqc1_model2_eta100 (f : ZMod 17669) (hf : f ≠ 0) :
    probModel2 17669 67 76 f (threshA 17669 67 76 100) ≤ (2 : ℝ) ^ (-(13819 : ℝ) / 100) := by
  have : Fact (Nat.Prime Data.model2Cert_100.n) := hqc1_prime
  simpa [Data.model2Cert_100] using verifyModel2Cert_sound Data.model2Cert_100 hf hqc1_pw_lb hqc1_model2_100_ok

theorem hqc1_model2_eta200 (f : ZMod 17669) (hf : f ≠ 0) :
    probModel2 17669 67 76 f (threshA 17669 67 76 200) ≤ (2 : ℝ) ^ (-(28280 : ℝ) / 100) := by
  have : Fact (Nat.Prime Data.model2Cert_200.n) := hqc1_prime
  simpa [Data.model2Cert_200] using verifyModel2Cert_sound Data.model2Cert_200 hf hqc1_pw_lb hqc1_model2_200_ok

theorem hqc1_model2_eta275 (f : ZMod 17669) (hf : f ≠ 0) :
    probModel2 17669 67 76 f (threshA 17669 67 76 275) ≤ (2 : ℝ) ^ (-(39192 : ℝ) / 100) := by
  have : Fact (Nat.Prime Data.model2Cert_275.n) := hqc1_prime
  simpa [Data.model2Cert_275] using verifyModel2Cert_sound Data.model2Cert_275 hf hqc1_pw_lb hqc1_model2_275_ok

end FourierBounds.HQC1
