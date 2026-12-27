module

public import FourierBounds.HQC1.ReplayLo100
public import FourierBounds.HQC1.ReplayHi100

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem hqc1_cyclic2d_100_ok : verifyCyclic2D Data.acosTable Data.cyclic2DCert_100 = true :=
  Replay.accept (ql := Lo100.tree) (qh := Hi100.tree)
    (l := ⟨34964035394169711250, (-103)⟩) (h := ⟨26243562783522852062, (-97)⟩)
    (by decide +kernel)
    Lo100.tree_checked Hi100.tree_checked
    Lo100.sum_checked Hi100.sum_checked (by decide +kernel)

end FourierBounds.HQC1
