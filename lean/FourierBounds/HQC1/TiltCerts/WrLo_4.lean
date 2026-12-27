module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltLoWr_4

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltLoWr_4_ok : verifyTiltLo Data.tiltLoWr_4 = true := by decide +kernel

theorem tiltLoWr_4_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltLoWr_4.queries,
      q.targetFL.val ≤ probSingle 17669 76 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
  have : Fact (Nat.Prime Data.tiltLoWr_4.cosCert.n) := hqc1_prime
  exact verifyTiltLo_sound Data.tiltLoWr_4 hf hqc1_cos480_ok tiltLoWr_4_ok

end FourierBounds.HQC1.TiltCerts
