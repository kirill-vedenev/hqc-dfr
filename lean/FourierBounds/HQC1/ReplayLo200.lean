module

public import FourierBounds.HQC1.ReplayLo200Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Lo200

private theorem step0 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 0
      Dyad.zero = ⟨22923542180076608726, (-126)⟩ := by
  decide +kernel

private theorem step1 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 40
      ⟨22923542180076608726, (-126)⟩ = ⟨24255300382423847940, (-125)⟩ := by
  decide +kernel

private theorem step2 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 80
      ⟨24255300382423847940, (-125)⟩ = ⟨20432926467035659887, (-124)⟩ := by
  decide +kernel

private theorem step3 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 120
      ⟨20432926467035659887, (-124)⟩ = ⟨32385202133163371734, (-124)⟩ := by
  decide +kernel

private theorem step4 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 160
      ⟨32385202133163371734, (-124)⟩ = ⟨24624381404150117387, (-123)⟩ := by
  decide +kernel

private theorem step5 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 200
      ⟨24624381404150117387, (-123)⟩ = ⟨34998016330983126963, (-123)⟩ := by
  decide +kernel

private theorem step6 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 240
      ⟨34998016330983126963, (-123)⟩ = ⟨23923189128350848850, (-122)⟩ := by
  decide +kernel

private theorem step7 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 280
      ⟨23923189128350848850, (-122)⟩ = ⟨31366324535887964752, (-122)⟩ := by
  decide +kernel

private theorem step8 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 320
      ⟨31366324535887964752, (-122)⟩ = ⟨19749985664609308311, (-121)⟩ := by
  decide +kernel

private theorem step9 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 360
      ⟨19749985664609308311, (-121)⟩ = ⟨23894248987008474439, (-121)⟩ := by
  decide +kernel

private theorem step10 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 400
      ⟨23894248987008474439, (-121)⟩ = ⟨27786375442415087505, (-121)⟩ := by
  decide +kernel

private theorem step11 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 440
      ⟨27786375442415087505, (-121)⟩ = ⟨31229714667774013338, (-121)⟩ := by
  decide +kernel

private theorem step12 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 480
      ⟨31229714667774013338, (-121)⟩ = ⟨34132500540300779289, (-121)⟩ := by
  decide +kernel

private theorem step13 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 520
      ⟨34132500540300779289, (-121)⟩ = ⟨36432686696091158677, (-121)⟩ := by
  decide +kernel

private theorem step14 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 560
      ⟨36432686696091158677, (-121)⟩ = ⟨19087258495139595026, (-120)⟩ := by
  decide +kernel

private theorem step15 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 600
      ⟨19087258495139595026, (-120)⟩ = ⟨19707095581470941805, (-120)⟩ := by
  decide +kernel

private theorem step16 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 640
      ⟨19707095581470941805, (-120)⟩ = ⟨20138130094863636470, (-120)⟩ := by
  decide +kernel

private theorem step17 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 40 680
      ⟨20138130094863636470, (-120)⟩ = ⟨20513168491925061220, (-120)⟩ := by
  decide +kernel

private theorem step18 :
    lo Data.acosTable Data.cyclic2DCert_200 tree 28 720
      ⟨20513168491925061220, (-120)⟩ = ⟨20645635075776270004, (-120)⟩ := by
  decide +kernel

theorem sum_checked :
    lo Data.acosTable Data.cyclic2DCert_200 tree 748 0 Dyad.zero = ⟨20645635075776270004, (-120)⟩ :=
  (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9) step10) step11) step12) step13) step14) step15) step16) step17) step18)

end Replay.Lo200

end FourierBounds.HQC1
