module

public import FourierBounds.HQC1.ReplayLo40
public import FourierBounds.HQC1.ReplayHi40

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem hqc1_cyclic2d_40_ok : verifyCyclic2D Data.acosTable Data.cyclic2DCert_40 = true :=
  Replay.accept (ql := Lo40.tree) (qh := Hi40.tree)
    (l := ⟨34642005612647949196, (-88)⟩) (h := ⟨21169813023344787801, (-82)⟩)
    (by decide +kernel)
    Lo40.tree_checked Hi40.tree_checked
    Lo40.sum_checked Hi40.sum_checked (by decide +kernel)

end FourierBounds.HQC1
