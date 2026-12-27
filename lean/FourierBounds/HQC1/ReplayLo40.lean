module

public import FourierBounds.HQC1.ReplayLo40Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Lo40

private theorem step0 :
    lo Data.acosTable Data.cyclic2DCert_40 tree 88 0
      Dyad.zero = ⟨18813778776925557483, (-89)⟩ := by
  decide +kernel

private theorem step1 :
    lo Data.acosTable Data.cyclic2DCert_40 tree 88 88
      ⟨18813778776925557483, (-89)⟩ = ⟨35371084182638598515, (-89)⟩ := by
  decide +kernel

private theorem step2 :
    lo Data.acosTable Data.cyclic2DCert_40 tree 88 176
      ⟨35371084182638598515, (-89)⟩ = ⟨25863766176619690118, (-88)⟩ := by
  decide +kernel

private theorem step3 :
    lo Data.acosTable Data.cyclic2DCert_40 tree 71 264
      ⟨25863766176619690118, (-88)⟩ = ⟨34642005612647949196, (-88)⟩ := by
  decide +kernel

theorem sum_checked :
    lo Data.acosTable Data.cyclic2DCert_40 tree 335 0 Dyad.zero = ⟨34642005612647949196, (-88)⟩ :=
  (lo_join (lo_join (lo_join step0 step1) step2) step3)

end Replay.Lo40

end FourierBounds.HQC1
