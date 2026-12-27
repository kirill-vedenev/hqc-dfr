module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltLoWr_5

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltLoWr_5_ok : verifyTiltLo Data.tiltLoWr_5 = true := by decide +kernel

theorem tiltLoWr_5_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltLoWr_5.queries,
      q.targetFL.val ≤ probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
  have : Fact (Nat.Prime Data.tiltLoWr_5.cosCert.n) := hqc1_prime
  exact verifyTiltLo_sound Data.tiltLoWr_5 hf hqc1_cos200_ok tiltLoWr_5_ok

end FourierBounds.HQC1.TiltCerts
