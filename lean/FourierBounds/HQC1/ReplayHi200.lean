module

public import FourierBounds.HQC1.ReplayHi200Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Hi200

private theorem step0 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 0
      Dyad.zero = ⟨26862516591669804361, (-121)⟩ := by
  decide +kernel

private theorem step1 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 40
      ⟨26862516591669804361, (-121)⟩ = ⟨28837660399064024633, (-119)⟩ := by
  decide +kernel

private theorem step2 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 80
      ⟨28837660399064024633, (-119)⟩ = ⟨30364109467150760301, (-118)⟩ := by
  decide +kernel

private theorem step3 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 120
      ⟨30364109467150760301, (-118)⟩ = ⟨24914748482062358428, (-117)⟩ := by
  decide +kernel

private theorem step4 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 160
      ⟨24914748482062358428, (-117)⟩ = ⟨35622013110546353734, (-117)⟩ := by
  decide +kernel

private theorem step5 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 200
      ⟨35622013110546353734, (-117)⟩ = ⟨23806251165523134988, (-116)⟩ := by
  decide +kernel

private theorem step6 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 240
      ⟨23806251165523134988, (-116)⟩ = ⟨30229440024866138939, (-116)⟩ := by
  decide +kernel

private theorem step7 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 280
      ⟨30229440024866138939, (-116)⟩ = ⟨18454524999987933733, (-115)⟩ := by
  decide +kernel

private theorem step8 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 320
      ⟨18454524999987933733, (-115)⟩ = ⟨21844674249400657804, (-115)⟩ := by
  decide +kernel

private theorem step9 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 360
      ⟨21844674249400657804, (-115)⟩ = ⟨25244016793796351171, (-115)⟩ := by
  decide +kernel

private theorem step10 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 400
      ⟨25244016793796351171, (-115)⟩ = ⟨28610245225038323214, (-115)⟩ := by
  decide +kernel

private theorem step11 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 440
      ⟨28610245225038323214, (-115)⟩ = ⟨31877270485185274628, (-115)⟩ := by
  decide +kernel

private theorem step12 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 480
      ⟨31877270485185274628, (-115)⟩ = ⟨34941460202262040180, (-115)⟩ := by
  decide +kernel

private theorem step13 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 520
      ⟨34941460202262040180, (-115)⟩ = ⟨18886780271157827027, (-114)⟩ := by
  decide +kernel

private theorem step14 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 560
      ⟨18886780271157827027, (-114)⟩ = ⟨20150831444103510794, (-114)⟩ := by
  decide +kernel

private theorem step15 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 600
      ⟨20150831444103510794, (-114)⟩ = ⟨21280650219774454583, (-114)⟩ := by
  decide +kernel

private theorem step16 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 640
      ⟨21280650219774454583, (-114)⟩ = ⟨22038951675504905788, (-114)⟩ := by
  decide +kernel

private theorem step17 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 40 680
      ⟨22038951675504905788, (-114)⟩ = ⟨22452069376172123223, (-114)⟩ := by
  decide +kernel

private theorem step18 :
    hi Data.acosTable Data.cyclic2DCert_200 tree 29 720
      ⟨22452069376172123223, (-114)⟩ = ⟨22562121515125325297, (-114)⟩ := by
  decide +kernel

theorem sum_checked :
    hi Data.acosTable Data.cyclic2DCert_200 tree 749 0 Dyad.zero = ⟨22562121515125325297, (-114)⟩ :=
  (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9) step10) step11) step12) step13) step14) step15) step16) step17) step18)

end Replay.Hi200

end FourierBounds.HQC1
