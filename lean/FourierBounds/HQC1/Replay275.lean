module

public import FourierBounds.HQC1.ReplayLo275
public import FourierBounds.HQC1.ReplayHi275

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

theorem hqc1_cyclic2d_275_ok : verifyCyclic2D Data.acosTable Data.cyclic2DCert_275 = true :=
  Replay.accept (ql := Lo275.tree) (qh := Hi275.tree)
    (l := ⟨23857792203005141853, (-131)⟩) (h := ⟨34187296944970117133, (-125)⟩)
    (by decide +kernel)
    Lo275.tree_checked Hi275.tree_checked
    Lo275.sum_checked Hi275.sum_checked (by decide +kernel)

end FourierBounds.HQC1
