module

public import FourierBounds.HQC1.ReplayHi100Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Hi100

private theorem step0 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 0
      Dyad.zero = ⟨31968723772182009242, (-102)⟩ := by
  decide +kernel

private theorem step1 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 56
      ⟨31968723772182009242, (-102)⟩ = ⟨28156530295988731761, (-100)⟩ := by
  decide +kernel

private theorem step2 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 112
      ⟨28156530295988731761, (-100)⟩ = ⟨27225793150104728142, (-99)⟩ := by
  decide +kernel

private theorem step3 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 168
      ⟨27225793150104728142, (-99)⟩ = ⟨20675653097369130409, (-98)⟩ := by
  decide +kernel

private theorem step4 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 224
      ⟨20675653097369130409, (-98)⟩ = ⟨28344177885327235156, (-98)⟩ := by
  decide +kernel

private theorem step5 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 280
      ⟨28344177885327235156, (-98)⟩ = ⟨35769753793580803453, (-98)⟩ := by
  decide +kernel

private theorem step6 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 336
      ⟨35769753793580803453, (-98)⟩ = ⟨21284046266634162037, (-97)⟩ := by
  decide +kernel

private theorem step7 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 392
      ⟨21284046266634162037, (-97)⟩ = ⟨24170961527848365580, (-97)⟩ := by
  decide +kernel

private theorem step8 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 56 448
      ⟨24170961527848365580, (-97)⟩ = ⟨25826710267691079969, (-97)⟩ := by
  decide +kernel

private theorem step9 :
    hi Data.acosTable Data.cyclic2DCert_100 tree 26 504
      ⟨25826710267691079969, (-97)⟩ = ⟨26243562783522852062, (-97)⟩ := by
  decide +kernel

theorem sum_checked :
    hi Data.acosTable Data.cyclic2DCert_100 tree 530 0 Dyad.zero = ⟨26243562783522852062, (-97)⟩ :=
  (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9)

end Replay.Hi100

end FourierBounds.HQC1
