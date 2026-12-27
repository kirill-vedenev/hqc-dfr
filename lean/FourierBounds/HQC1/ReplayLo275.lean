module

public import FourierBounds.HQC1.ReplayLo275Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Lo275

private theorem step0 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 0
      Dyad.zero = ⟨34798695819931769930, (-139)⟩ := by
  decide +kernel

private theorem step1 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 32
      ⟨34798695819931769930, (-139)⟩ = ⟨35625879311024564472, (-138)⟩ := by
  decide +kernel

private theorem step2 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 64
      ⟨35625879311024564472, (-138)⟩ = ⟨29839446414029014949, (-137)⟩ := by
  decide +kernel

private theorem step3 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 96
      ⟨29839446414029014949, (-137)⟩ = ⟨23505646574428191982, (-136)⟩ := by
  decide +kernel

private theorem step4 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 128
      ⟨23505646574428191982, (-136)⟩ = ⟨34662021779181111261, (-136)⟩ := by
  decide +kernel

private theorem step5 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 160
      ⟨34662021779181111261, (-136)⟩ = ⟨25391268056502847627, (-135)⟩ := by
  decide +kernel

private theorem step6 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 192
      ⟨25391268056502847627, (-135)⟩ = ⟨35964813332191426672, (-135)⟩ := by
  decide +kernel

private theorem step7 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 224
      ⟨35964813332191426672, (-135)⟩ = ⟨24946344938429887774, (-134)⟩ := by
  decide +kernel

private theorem step8 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 256
      ⟨24946344938429887774, (-134)⟩ = ⟨33970188922621168683, (-134)⟩ := by
  decide +kernel

private theorem step9 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 288
      ⟨33970188922621168683, (-134)⟩ = ⟨22533322402135353246, (-133)⟩ := by
  decide +kernel

private theorem step10 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 320
      ⟨22533322402135353246, (-133)⟩ = ⟨29125118104791632187, (-133)⟩ := by
  decide +kernel

private theorem step11 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 352
      ⟨29125118104791632187, (-133)⟩ = ⟨36484956165662724587, (-133)⟩ := by
  decide +kernel

private theorem step12 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 384
      ⟨36484956165662724587, (-133)⟩ = ⟨22168101171511184540, (-132)⟩ := by
  decide +kernel

private theorem step13 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 416
      ⟨22168101171511184540, (-132)⟩ = ⟨26175464106667455923, (-132)⟩ := by
  decide +kernel

private theorem step14 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 448
      ⟨26175464106667455923, (-132)⟩ = ⟨30053436573372745836, (-132)⟩ := by
  decide +kernel

private theorem step15 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 480
      ⟨30053436573372745836, (-132)⟩ = ⟨33733300950158054043, (-132)⟩ := by
  decide +kernel

private theorem step16 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 512
      ⟨33733300950158054043, (-132)⟩ = ⟨18461669445117658985, (-131)⟩ := by
  decide +kernel

private theorem step17 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 544
      ⟨18461669445117658985, (-131)⟩ = ⟨19821261827006675835, (-131)⟩ := by
  decide +kernel

private theorem step18 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 576
      ⟨19821261827006675835, (-131)⟩ = ⟨20883747735112040735, (-131)⟩ := by
  decide +kernel

private theorem step19 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 608
      ⟨20883747735112040735, (-131)⟩ = ⟨21745197471696918552, (-131)⟩ := by
  decide +kernel

private theorem step20 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 640
      ⟨21745197471696918552, (-131)⟩ = ⟨22357797962030792093, (-131)⟩ := by
  decide +kernel

private theorem step21 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 672
      ⟨22357797962030792093, (-131)⟩ = ⟨22857595699020106183, (-131)⟩ := by
  decide +kernel

private theorem step22 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 704
      ⟨22857595699020106183, (-131)⟩ = ⟨23172040221845042844, (-131)⟩ := by
  decide +kernel

private theorem step23 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 736
      ⟨23172040221845042844, (-131)⟩ = ⟨23419147221365923456, (-131)⟩ := by
  decide +kernel

private theorem step24 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 768
      ⟨23419147221365923456, (-131)⟩ = ⟨23616157387769152055, (-131)⟩ := by
  decide +kernel

private theorem step25 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 800
      ⟨23616157387769152055, (-131)⟩ = ⟨23755050441050637046, (-131)⟩ := by
  decide +kernel

private theorem step26 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 32 832
      ⟨23755050441050637046, (-131)⟩ = ⟨23846001932571515732, (-131)⟩ := by
  decide +kernel

private theorem step27 :
    lo Data.acosTable Data.cyclic2DCert_275 tree 13 864
      ⟨23846001932571515732, (-131)⟩ = ⟨23857792203005141853, (-131)⟩ := by
  decide +kernel

theorem sum_checked :
    lo Data.acosTable Data.cyclic2DCert_275 tree 877 0 Dyad.zero = ⟨23857792203005141853, (-131)⟩ :=
  (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9) step10) step11) step12) step13) step14) step15) step16) step17) step18) step19) step20) step21) step22) step23) step24) step25) step26) step27)

end Replay.Lo275

end FourierBounds.HQC1
