module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltHiWr_1

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltHiWr_1_ok : verifyTiltHi Data.tiltHiWr_1 = true := by decide +kernel

theorem tiltHiWr_1_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltHiWr_1.queries,
      probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
  have : Fact (Nat.Prime Data.tiltHiWr_1.cosCert.n) := hqc1_prime
  exact verifyTiltHi_sound Data.tiltHiWr_1 hf hqc1_cos200_ok tiltHiWr_1_ok

end FourierBounds.HQC1.TiltCerts
