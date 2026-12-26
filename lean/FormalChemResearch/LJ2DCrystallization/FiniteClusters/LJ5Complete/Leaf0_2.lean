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

theorem leaf0_2 {X : Config 2 5} (h : Context X)
    (b0 : Range 170724 269101 (sqDist X 0 1))
    (b1 : Range 80066 150222 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 269101 (sqDist X 1 4))
    (b7 : Range 80066 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 114093 269101 (sqDist X 3 4))
    (o01 : (sqDist X 0 2) ≤ (sqDist X 0 1))
    (o02 : (sqDist X 0 3) ≤ (sqDist X 0 1))
    (o04 : (sqDist X 1 2) ≤ (sqDist X 0 1))
    (o07 : (sqDist X 2 3) ≤ (sqDist X 0 1))
    (o08 : (sqDist X 2 4) ≤ (sqDist X 0 1))
    (o09 : (sqDist X 3 4) ≤ (sqDist X 0 1))
    (o12 : (sqDist X 0 3) ≤ (sqDist X 0 2))
    (o13 : (sqDist X 0 4) ≤ (sqDist X 0 2))
    (o14 : (sqDist X 1 2) ≤ (sqDist X 0 2))
    (o15 : (sqDist X 1 3) ≤ (sqDist X 0 2))
    (o16 : (sqDist X 1 4) ≤ (sqDist X 0 2))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X (-402954560) (-2219323728) 923610742 (-8160994864) 1882068368 8451626922 1755822145 194100169 1221829100 (-741095713))
    (Valid.add (tensor_ok X (-43676763646) (-5487220960) (-1083037894) (-2365398102) (-4513792229) (-1743061916) (-648349385) (-37811807512) (-38181000073) (-40850228080))
    (square X ⟨-608820873, 522127258, -1718820691, 7228806443, 8306262974, -8913836292, -655858592, -2192010521, -1100724067, -1754345658, 1005392691⟩)))
    (Valid.add (Valid.add (square X ⟨-9095918624, 9404102968, 10656746549, 530243861, 5581518505, 6521725065, 2941350307, -3015169630, -8445727037, -8883123293, -13678780351⟩)
    (square X ⟨-1442634656, 1725948699, -21973839177, 52379545454, -44140326406, 12955867289, 46621964328, -36552458876, 9895139736, -15850667819, -2510668256⟩))
    (Valid.add (square X ⟨-18815169970, -7265135462, 122140730247, 14293227855, -54434168655, -44029789668, -58700677928, -83079815406, 32836116736, 29713918607, 26143308169⟩)
    (square X ⟨-288915832997, -14008232324, -44795474610, -1529778970, 24451137243, 21409893884, 28776074783, 33013019068, 78508382281, 78059626203, 67459654860⟩))))
    (Valid.add (Valid.add ((positive (high0 b0) (order01 o01)).mul 127263946308)
    (Valid.add ((positive (low4 b4) (order02 o02)).mul 48770998890)
    ((positive (low4 b4) (order04 o04)).mul 32074518123)))
    (Valid.add (Valid.add ((positive (low7 b7) (order07 o07)).mul 941842443655)
    ((positive (low8 b8) (order08 o08)).mul 953093575833))
    (Valid.add ((positive (low9 b9) (order09 o09)).mul 992286457405)
    ((positive (low2 b2) (order12 o12)).mul 909424263708)))))
    (Valid.add (Valid.add (Valid.add ((positive (low4 b4) (order12 o12)).mul 596581768974)
    (Valid.add ((positive (high1 b1) (order13 o13)).mul 767788842920)
    ((positive (high1 b1) (order14 o14)).mul 2160058962161)))
    (Valid.add (Valid.add ((positive (low3 b3) (order14 o14)).mul 1130730249517)
    ((positive (low4 b4) (order14 o14)).mul 52911164823))
    (Valid.add ((positive (low5 b5) (order15 o15)).mul 1223259158289)
    ((positive (low9 b9) (order15 o15)).mul 22396209468))))
    (Valid.add (Valid.add ((positive (low2 b2) (order16 o16)).mul 185465225)
    (Valid.add ((positive (low6 b6) (order16 o16)).mul 1505171243569)
    ((positive (high1 b1) (order23 o23)).mul 245938689753)))
    (Valid.add (Valid.add ((positive (low3 b3) (order23 o23)).mul 1475512796644)
    ((positive (low5 b5) (order23 o23)).mul 1111069745951))
    (Valid.add ((positive (high6 b6) (order23 o23)).mul 52741071136)
    ((positive (low9 b9) (order23 o23)).mul 20485684235))))))
  have s0 := scalar ⟨-10473117417894279106909, 15524804569942397047284, -4160090305981303457013, 10000000000000000000000, 500012932885303984128⟩ [] h.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨26375238775493042122403, -18080311728581197192718, 2726699905967375252164, 10000000000000000000000, 500012932885303984128⟩ [115144] h.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨9286660047493911555747, 3204655231895337794174, -2309036665973756013219, 10000000000000000000000, 500012932885303984128⟩ [103695, 127324, 174583] h.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨2032580109310455197347, 7768786634334550868014, 395679891290732122589, 10000000000000000000000, 500012932885303984128⟩ [91880, 103695, 127324, 174583] h.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-12684687612662208254301, 33574714723641479551232, -10561678197723556813888, 10000000000000000000000, 500012932885303984128⟩ [91880, 103695, 127324, 174583] h.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨8285810834828925611683, 4556355806263711340822, -2673933729653110298074, 10000000000000000000000, 500012932885303984128⟩ [103695, 127324, 174583] h.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨8894526609995683081891, 3733872840468681656734, -2451900992144003931457, 10000000000000000000000, 500012932885303984128⟩ [103695, 127324, 174583] h.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-16470003097342166421853, 38932874417386429294628, -12027805713988428602667, 10000000000000000000000, 500012932885303984128⟩ [91880, 103695, 127324, 174583] h.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨-16083238724630712406365, 38382959746471654777302, -11876458506961118164376, 10000000000000000000000, 500012932885303984128⟩ [91880, 103695, 127324, 174583] h.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-11686207565772966580573, 28387950558362324505266, -8772615721561258825259, 10000000000000000000000, 500012932885303984128⟩ [] h.p9 b9 (by decide +kernel)
  exact finish h hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 (by decide +kernel)

end
end MorseAnd2DLJ.Five.Replay
