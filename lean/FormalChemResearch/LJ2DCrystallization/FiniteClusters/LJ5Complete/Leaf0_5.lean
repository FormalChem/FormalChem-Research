module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Tensor
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Check

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem leaf0_5 {X : Config 2 5} (h : Context X)
    (b0 : Range 170724 269101 (sqDist X 0 1))
    (b1 : Range 150222 269101 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 140540 (sqDist X 1 4))
    (b7 : Range 116189 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 114093 269101 (sqDist X 3 4))
    (o01 : (sqDist X 0 2) ≤ (sqDist X 0 1))
    (o07 : (sqDist X 2 3) ≤ (sqDist X 0 1))
    (o08 : (sqDist X 2 4) ≤ (sqDist X 0 1))
    (o09 : (sqDist X 3 4) ≤ (sqDist X 0 1))
    (o12 : (sqDist X 0 3) ≤ (sqDist X 0 2))
    (o14 : (sqDist X 1 2) ≤ (sqDist X 0 2))
    (o15 : (sqDist X 1 3) ≤ (sqDist X 0 2))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X (-5922674843) 3614344359 (-5544949703) 13672452206 10878193026 56914798 17129168057 (-5255223581) (-2820415247) (-2802100024))
    (tensor_ok X (-26114496899) (-6320296140) (-7595509957) (-9715309541) (-14436622049) (-7198936987) (-5250734936) (-5891717428) (-28381362570) (-34001900406)))
    (Valid.add (square X ⟨2587275, 9370353, 11519893, -18687827, 13962924, 10817834, -14195379, 1488997, -12634408, -150224, -9800791⟩)
    (square X ⟨1116354684, -27608168760, 21910546388, -8598577425, -502323437, -7996535496, -12189486993, 4991495544, 15075843990, 14679162783, 5260189128⟩)))
    (Valid.add (Valid.add (square X ⟨-3895767758, 1043112543, 3386058106, -16190305724, -55938868740, 52888620480, -2756377195, -4699648068, 12617054485, 787996171, 503672133⟩)
    (square X ⟨41190723076, -3580598373, -26799223713, -22020278390, -25074485153, -13853262910, 8951835480, 118845516155, -14156490601, -6153429012, -9641976045⟩))
    (Valid.add (square X ⟨-367741046293, 15188795837, 8188713395, 3605898387, 44536540783, 33213014967, 16985284533, 145076958016, 1511094165, 23731345161, 15430074166⟩)
    ((positive (high0 b0) (low1 b1)).mul 9580552))))
    (Valid.add (Valid.add (Valid.add ((positive (low1 b1) (low3 b3)).mul 390923064484)
    ((positive (low1 b1) (low4 b4)).mul 430209063144))
    (Valid.add ((positive (low2 b2) (low5 b5)).mul 150665190667)
    ((positive (low3 b3) (low5 b5)).mul 20621030)))
    (Valid.add (Valid.add ((positive (high0 b0) (low7 b7)).mul 9763195)
    ((positive (low5 b5) (low7 b7)).mul 320785579721))
    (Valid.add ((positive (low7 b7) (low8 b8)).mul 670414643137)
    (Valid.add ((positive (high0 b0) (low9 b9)).mul 9796455)
    ((positive (high1 b1) (low9 b9)).mul 18983217))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low2 b2) (low9 b9)).mul 95043342215)
    ((positive (low3 b3) (low9 b9)).mul 12973606))
    (Valid.add ((positive (low4 b4) (low9 b9)).mul 1541940)
    ((positive (low7 b7) (low9 b9)).mul 587036216461)))
    (Valid.add (Valid.add ((positive (low8 b8) (low9 b9)).mul 28735428165)
    ((positive (low1 b1) (order01 o01)).mul 461359371056))
    (Valid.add ((positive (low9 b9) (order01 o01)).mul 105052282345)
    (Valid.add ((positive (low7 b7) (order07 o07)).mul 101870638671)
    ((positive (high0 b0) (order08 o08)).mul 153905565058)))))
    (Valid.add (Valid.add (Valid.add ((positive (low9 b9) (order09 o09)).mul 225687106953)
    ((positive (high0 b0) (order12 o12)).mul 72555058101))
    (Valid.add ((positive (low2 b2) (order12 o12)).mul 29715659056)
    ((positive (high0 b0) (order14 o14)).mul 1596686)))
    (Valid.add (Valid.add ((positive (low8 b8) (order15 o15)).mul 112240688866)
    ((positive (low3 b3) (order23 o23)).mul 345510293646))
    (Valid.add ((positive (low5 b5) (order23 o23)).mul 449972358606)
    (Valid.add ((positive (low7 b7) (order23 o23)).mul 122020073773)
    ((positive (low9 b9) (order23 o23)).mul 487222893)))))))
  have s0 := scalar ⟨-14571864102446371669243, 19281609781411549379896, -4998568891047365397654, 10000000000000000000000, 196828952539788279808⟩ [] h.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨1435732251226523073285, 5836750723461545898608, -2212881281858657511627, 10000000000000000000000, 196828952539788279808⟩ [] h.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨-209280434126032438523, 16156832652736028240728, -5820137474627713750791, 10000000000000000000000, 196828952539788279808⟩ [91880, 103695, 127324, 174583] h.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-11822497176923617330427, 32467200620080900019870, -10275160337443662911061, 10000000000000000000000, 196828952539788279808⟩ [91880, 103695, 127324, 174583] h.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-11818496320195100116219, 32461514177864934726490, -10273595796275759633247, 10000000000000000000000, 196828952539788279808⟩ [91880, 103695, 127324, 174583] h.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨51073150177902361349, 15795636996066036896632, -5722006179817134878720, 10000000000000000000000, 196828952539788279808⟩ [91880, 103695, 127324, 174583] h.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-42075826207203955803387, 96863077136688337018186, -44532742510390358381368, 10000000000000000000000, 196828952539788279808⟩ [95184, 110303] h.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-2161966259045183751419, 15792189698708949685382, -5415584368732265409047, 10000000000000000000000, 196828952539788279808⟩ [] h.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨-10217131037071194162427, 30193219140340026295462, -9653348212542155397081, 10000000000000000000000, 196828952539788279808⟩ [91880, 103695, 127324, 174583] h.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-3046936002135994893563, 17371215168524209255690, -5880155057517071850363, 10000000000000000000000, 196828952539788279808⟩ [] h.p9 b9 (by decide +kernel)
  exact finish h hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 (by decide +kernel)

end
end MorseAnd2DLJ.Five.Replay
