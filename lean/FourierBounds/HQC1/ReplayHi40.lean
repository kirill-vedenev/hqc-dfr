module

public import FourierBounds.HQC1.ReplayHi40Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Hi40

private theorem step0 :
    hi Data.acosTable Data.cyclic2DCert_40 tree 88 0
      Dyad.zero = ⟨29374444833939833246, (-85)⟩ := by
  decide +kernel

private theorem step1 :
    hi Data.acosTable Data.cyclic2DCert_40 tree 88 88
      ⟨29374444833939833246, (-85)⟩ = ⟨21746677572096329597, (-83)⟩ := by
  decide +kernel

private theorem step2 :
    hi Data.acosTable Data.cyclic2DCert_40 tree 88 176
      ⟨21746677572096329597, (-83)⟩ = ⟨35684447590495552495, (-83)⟩ := by
  decide +kernel

private theorem step3 :
    hi Data.acosTable Data.cyclic2DCert_40 tree 72 264
      ⟨35684447590495552495, (-83)⟩ = ⟨21169813023344787801, (-82)⟩ := by
  decide +kernel

theorem sum_checked :
    hi Data.acosTable Data.cyclic2DCert_40 tree 336 0 Dyad.zero = ⟨21169813023344787801, (-82)⟩ :=
  (hi_join (hi_join (hi_join step0 step1) step2) step3)

end Replay.Hi40

end FourierBounds.HQC1
