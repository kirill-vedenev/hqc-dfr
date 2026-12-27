module

public import FourierBounds.HQC1.Data.BaseData
import Mathlib.Tactic.NormNum.Prime

/-!
# HQC-1 Base Certificates

Kernel-verifies (`decide +kernel`) the primality of `n = 17669`, the two cosine
quantization tables (`L = 200` and `L = 480`), the 1024-interval `arccos` table,
and the certified Gaussian lower bound `L_G(275) ≤ gaussTailPG 275`.
-/

@[expose] public section

namespace FourierBounds.HQC1

open FourierBounds.Cert

instance hqc1_prime : Fact (Nat.Prime 17669) := ⟨by norm_num⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cos200_ok : verifyCosineBins Data.cosBin200 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_cos480_ok : verifyCosineBins Data.cosBin480 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_acos_ok : verifyAcosTable Data.acosTable = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem hqc1_gauss_275_ok : verifyGaussLower Data.gaussCert_275 = true := by decide +kernel

theorem hqc1_gauss_lb_eta275 :
    Data.gaussCert_275.targetLo.val ≤ gaussTailPG 275 := by
  simpa [Data.gaussCert_275] using verifyGaussLower_sound Data.gaussCert_275 hqc1_gauss_275_ok

end FourierBounds.HQC1
