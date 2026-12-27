module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltHiW_3

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltHiW_3_ok : verifyTiltHi Data.tiltHiW_3 = true := by decide +kernel

theorem tiltHiW_3_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltHiW_3.queries,
      probSingle 17669 67 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
  have : Fact (Nat.Prime Data.tiltHiW_3.cosCert.n) := hqc1_prime
  exact verifyTiltHi_sound Data.tiltHiW_3 hf hqc1_cos480_ok tiltHiW_3_ok

end FourierBounds.HQC1.TiltCerts
