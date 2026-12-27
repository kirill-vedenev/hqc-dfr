module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltHiW_4

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltHiW_4_ok : verifyTiltHi Data.tiltHiW_4 = true := by decide +kernel

theorem tiltHiW_4_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltHiW_4.queries,
      probSingle 17669 67 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) ≤ q.targetFH.val := by
  have : Fact (Nat.Prime Data.tiltHiW_4.cosCert.n) := hqc1_prime
  exact verifyTiltHi_sound Data.tiltHiW_4 hf hqc1_cos480_ok tiltHiW_4_ok

end FourierBounds.HQC1.TiltCerts
