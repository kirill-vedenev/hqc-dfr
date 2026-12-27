module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltHiWr_6

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltHiWr_6_ok : verifyTiltHi Data.tiltHiWr_6 = true := by decide +kernel

theorem tiltHiWr_6_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltHiWr_6.queries,
      probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
  have : Fact (Nat.Prime Data.tiltHiWr_6.cosCert.n) := hqc1_prime
  exact verifyTiltHi_sound Data.tiltHiWr_6 hf hqc1_cos200_ok tiltHiWr_6_ok

end FourierBounds.HQC1.TiltCerts
