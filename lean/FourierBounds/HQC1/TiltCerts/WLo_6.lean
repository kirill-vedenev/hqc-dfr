module

public import FourierBounds.HQC1.BaseCerts
public import FourierBounds.HQC1.Data.TiltLoW_6

@[expose] public section

namespace FourierBounds.HQC1.TiltCerts

open FourierBounds.Cert

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem tiltLoW_6_ok : verifyTiltLo Data.tiltLoW_6 = true := by decide +kernel

theorem tiltLoW_6_bounds {f : ZMod 17669} (hf : f ≠ 0) :
    ∀ q ∈ Data.tiltLoW_6.queries,
      q.targetFL.val ≤ probSingle 17669 67 (fun S => (q.r : ℝ) ≤ ‖fourierCoeff 17669 f S‖) := by
  have : Fact (Nat.Prime Data.tiltLoW_6.cosCert.n) := hqc1_prime
  exact verifyTiltLo_sound Data.tiltLoW_6 hf hqc1_cos200_ok tiltLoW_6_ok

end FourierBounds.HQC1.TiltCerts
