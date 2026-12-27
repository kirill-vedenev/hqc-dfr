module

public import FourierBounds.HQC1.ReplayLo100Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Lo100

private theorem step0 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 0
      Dyad.zero = ⟨24604018331877890883, (-106)⟩ := by
  decide +kernel

private theorem step1 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 56
      ⟨24604018331877890883, (-106)⟩ = ⟨24671233508533562216, (-105)⟩ := by
  decide +kernel

private theorem step2 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 112
      ⟨24671233508533562216, (-105)⟩ = ⟨19838781748764839151, (-104)⟩ := by
  decide +kernel

private theorem step3 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 168
      ⟨19838781748764839151, (-104)⟩ = ⟨28423630622546454862, (-104)⟩ := by
  decide +kernel

private theorem step4 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 224
      ⟨28423630622546454862, (-104)⟩ = ⟨18688043942100189765, (-103)⟩ := by
  decide +kernel

private theorem step5 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 280
      ⟨18688043942100189765, (-103)⟩ = ⟨23129678448505814296, (-103)⟩ := by
  decide +kernel

private theorem step6 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 336
      ⟨23129678448505814296, (-103)⟩ = ⟨27187471147385040749, (-103)⟩ := by
  decide +kernel

private theorem step7 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 392
      ⟨27187471147385040749, (-103)⟩ = ⟨30580023246574987567, (-103)⟩ := by
  decide +kernel

private theorem step8 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 56 448
      ⟨30580023246574987567, (-103)⟩ = ⟨33597152995165167172, (-103)⟩ := by
  decide +kernel

private theorem step9 :
    lo Data.acosTable Data.cyclic2DCert_100 tree 25 504
      ⟨33597152995165167172, (-103)⟩ = ⟨34964035394169711250, (-103)⟩ := by
  decide +kernel

theorem sum_checked :
    lo Data.acosTable Data.cyclic2DCert_100 tree 529 0 Dyad.zero = ⟨34964035394169711250, (-103)⟩ :=
  (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join (lo_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9)

end Replay.Lo100

end FourierBounds.HQC1
