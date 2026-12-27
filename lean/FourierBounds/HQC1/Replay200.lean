module

public import FourierBounds.HQC1.ReplayLo200
public import FourierBounds.HQC1.ReplayHi200

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem hqc1_cyclic2d_200_ok : verifyCyclic2D Data.acosTable Data.cyclic2DCert_200 = true :=
  Replay.accept (ql := Lo200.tree) (qh := Hi200.tree)
    (l := ⟨20645635075776270004, (-120)⟩) (h := ⟨22562121515125325297, (-114)⟩)
    (by decide +kernel)
    Lo200.tree_checked Hi200.tree_checked
    Lo200.sum_checked Hi200.sum_checked (by decide +kernel)

end FourierBounds.HQC1
