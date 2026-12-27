module

public import FourierBounds.HQC1.ReplayHi275Tree

@[expose] public section
namespace FourierBounds.HQC1
open FourierBounds.Cert Replay

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Replay.Hi275

private theorem step0 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 0
      Dyad.zero = ⟨28656804971154117665, (-137)⟩ := by
  decide +kernel

private theorem step1 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 16
      ⟨28656804971154117665, (-137)⟩ = ⟨21167673195555449144, (-133)⟩ := by
  decide +kernel

private theorem step2 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 32
      ⟨21167673195555449144, (-133)⟩ = ⟨30623788464273183485, (-132)⟩ := by
  decide +kernel

private theorem step3 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 48
      ⟨30623788464273183485, (-132)⟩ = ⟨29393958152141105526, (-131)⟩ := by
  decide +kernel

private theorem step4 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 64
      ⟨29393958152141105526, (-131)⟩ = ⟨23912708328256584199, (-130)⟩ := by
  decide +kernel

private theorem step5 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 80
      ⟨23912708328256584199, (-130)⟩ = ⟨34385784742930549486, (-130)⟩ := by
  decide +kernel

private theorem step6 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 96
      ⟨34385784742930549486, (-130)⟩ = ⟨23910129388607144682, (-129)⟩ := by
  decide +kernel

private theorem step7 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 112
      ⟨23910129388607144682, (-129)⟩ = ⟨31472394041016009264, (-129)⟩ := by
  decide +kernel

private theorem step8 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 128
      ⟨31472394041016009264, (-129)⟩ = ⟨19773717888936046103, (-128)⟩ := by
  decide +kernel

private theorem step9 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 144
      ⟨19773717888936046103, (-128)⟩ = ⟨24395451697283449770, (-128)⟩ := by
  decide +kernel

private theorem step10 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 160
      ⟨24395451697283449770, (-128)⟩ = ⟨29322200817312284062, (-128)⟩ := by
  decide +kernel

private theorem step11 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 176
      ⟨29322200817312284062, (-128)⟩ = ⟨34559458229421185558, (-128)⟩ := by
  decide +kernel

private theorem step12 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 192
      ⟨34559458229421185558, (-128)⟩ = ⟨20011935866811306467, (-127)⟩ := by
  decide +kernel

private theorem step13 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 208
      ⟨20011935866811306467, (-127)⟩ = ⟨22871452484115838472, (-127)⟩ := by
  decide +kernel

private theorem step14 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 224
      ⟨22871452484115838472, (-127)⟩ = ⟨25985187007500560172, (-127)⟩ := by
  decide +kernel

private theorem step15 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 240
      ⟨25985187007500560172, (-127)⟩ = ⟨29262278309628425790, (-127)⟩ := by
  decide +kernel

private theorem step16 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 256
      ⟨29262278309628425790, (-127)⟩ = ⟨32505893876118512880, (-127)⟩ := by
  decide +kernel

private theorem step17 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 272
      ⟨32505893876118512880, (-127)⟩ = ⟨35931291867199527596, (-127)⟩ := by
  decide +kernel

private theorem step18 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 288
      ⟨35931291867199527596, (-127)⟩ = ⟨19707014058704604658, (-126)⟩ := by
  decide +kernel

private theorem step19 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 304
      ⟨19707014058704604658, (-126)⟩ = ⟨21482215460062108652, (-126)⟩ := by
  decide +kernel

private theorem step20 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 320
      ⟨21482215460062108652, (-126)⟩ = ⟨23287624345093555132, (-126)⟩ := by
  decide +kernel

private theorem step21 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 336
      ⟨23287624345093555132, (-126)⟩ = ⟨25116221827703597850, (-126)⟩ := by
  decide +kernel

private theorem step22 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 352
      ⟨25116221827703597850, (-126)⟩ = ⟨26937813667540090025, (-126)⟩ := by
  decide +kernel

private theorem step23 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 368
      ⟨26937813667540090025, (-126)⟩ = ⟨28788740844140606149, (-126)⟩ := by
  decide +kernel

private theorem step24 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 384
      ⟨28788740844140606149, (-126)⟩ = ⟨30687548186370982469, (-126)⟩ := by
  decide +kernel

private theorem step25 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 400
      ⟨30687548186370982469, (-126)⟩ = ⟨32569820093581948085, (-126)⟩ := by
  decide +kernel

private theorem step26 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 416
      ⟨32569820093581948085, (-126)⟩ = ⟨34445304462381495090, (-126)⟩ := by
  decide +kernel

private theorem step27 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 432
      ⟨34445304462381495090, (-126)⟩ = ⟨36351152453986303921, (-126)⟩ := by
  decide +kernel

private theorem step28 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 448
      ⟨36351152453986303921, (-126)⟩ = ⟨19113299729409181862, (-125)⟩ := by
  decide +kernel

private theorem step29 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 464
      ⟨19113299729409181862, (-125)⟩ = ⟨20051119060704785617, (-125)⟩ := by
  decide +kernel

private theorem step30 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 480
      ⟨20051119060704785617, (-125)⟩ = ⟨20978294616831933457, (-125)⟩ := by
  decide +kernel

private theorem step31 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 496
      ⟨20978294616831933457, (-125)⟩ = ⟨21896917505097244208, (-125)⟩ := by
  decide +kernel

private theorem step32 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 512
      ⟨21896917505097244208, (-125)⟩ = ⟨22803460794784688848, (-125)⟩ := by
  decide +kernel

private theorem step33 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 528
      ⟨22803460794784688848, (-125)⟩ = ⟨23699998609910918617, (-125)⟩ := by
  decide +kernel

private theorem step34 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 544
      ⟨23699998609910918617, (-125)⟩ = ⟨24587595218111534209, (-125)⟩ := by
  decide +kernel

private theorem step35 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 560
      ⟨24587595218111534209, (-125)⟩ = ⟨25446893996598574479, (-125)⟩ := by
  decide +kernel

private theorem step36 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 576
      ⟨25446893996598574479, (-125)⟩ = ⟨26308620686010720814, (-125)⟩ := by
  decide +kernel

private theorem step37 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 592
      ⟨26308620686010720814, (-125)⟩ = ⟨27101016023073783445, (-125)⟩ := by
  decide +kernel

private theorem step38 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 608
      ⟨27101016023073783445, (-125)⟩ = ⟨27913439392228633334, (-125)⟩ := by
  decide +kernel

private theorem step39 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 624
      ⟨27913439392228633334, (-125)⟩ = ⟨28723896699195710493, (-125)⟩ := by
  decide +kernel

private theorem step40 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 640
      ⟨28723896699195710493, (-125)⟩ = ⟨29356429257545269116, (-125)⟩ := by
  decide +kernel

private theorem step41 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 656
      ⟨29356429257545269116, (-125)⟩ = ⟨30027425467818134381, (-125)⟩ := by
  decide +kernel

private theorem step42 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 672
      ⟨30027425467818134381, (-125)⟩ = ⟨30722460900010192263, (-125)⟩ := by
  decide +kernel

private theorem step43 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 688
      ⟨30722460900010192263, (-125)⟩ = ⟨31347138608251024165, (-125)⟩ := by
  decide +kernel

private theorem step44 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 704
      ⟨31347138608251024165, (-125)⟩ = ⟨31824631838216490433, (-125)⟩ := by
  decide +kernel

private theorem step45 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 720
      ⟨31824631838216490433, (-125)⟩ = ⟨32364698872879876770, (-125)⟩ := by
  decide +kernel

private theorem step46 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 736
      ⟨32364698872879876770, (-125)⟩ = ⟨32862392508949369697, (-125)⟩ := by
  decide +kernel

private theorem step47 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 752
      ⟨32862392508949369697, (-125)⟩ = ⟨33163159045891091777, (-125)⟩ := by
  decide +kernel

private theorem step48 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 768
      ⟨33163159045891091777, (-125)⟩ = ⟨33516052952680126367, (-125)⟩ := by
  decide +kernel

private theorem step49 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 784
      ⟨33516052952680126367, (-125)⟩ = ⟨33751868902275129294, (-125)⟩ := by
  decide +kernel

private theorem step50 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 800
      ⟨33751868902275129294, (-125)⟩ = ⟨33928091334240082208, (-125)⟩ := by
  decide +kernel

private theorem step51 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 816
      ⟨33928091334240082208, (-125)⟩ = ⟨34055481855060755525, (-125)⟩ := by
  decide +kernel

private theorem step52 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 832
      ⟨34055481855060755525, (-125)⟩ = ⟨34129877037737136726, (-125)⟩ := by
  decide +kernel

private theorem step53 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 16 848
      ⟨34129877037737136726, (-125)⟩ = ⟨34170289417726287548, (-125)⟩ := by
  decide +kernel

private theorem step54 :
    hi Data.acosTable Data.cyclic2DCert_275 tree 14 864
      ⟨34170289417726287548, (-125)⟩ = ⟨34187296944970117133, (-125)⟩ := by
  decide +kernel

theorem sum_checked :
    hi Data.acosTable Data.cyclic2DCert_275 tree 878 0 Dyad.zero = ⟨34187296944970117133, (-125)⟩ :=
  (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join (hi_join step0 step1) step2) step3) step4) step5) step6) step7) step8) step9) step10) step11) step12) step13) step14) step15) step16) step17) step18) step19) step20) step21) step22) step23) step24) step25) step26) step27) step28) step29) step30) step31) step32) step33) step34) step35) step36) step37) step38) step39) step40) step41) step42) step43) step44) step45) step46) step47) step48) step49) step50) step51) step52) step53) step54)

end Replay.Hi275

end FourierBounds.HQC1
