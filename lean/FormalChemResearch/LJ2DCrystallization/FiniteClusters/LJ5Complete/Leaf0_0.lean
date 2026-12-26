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

theorem leaf0_0 {X : Config 2 5} (h : Context X)
    (b0 : Range 80066 170724 (sqDist X 0 1))
    (b1 : Range 80066 269101 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 269101 (sqDist X 1 4))
    (b7 : Range 80066 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 80066 269101 (sqDist X 3 4))
    (o01 : (sqDist X 0 2) ≤ (sqDist X 0 1))
    (o02 : (sqDist X 0 3) ≤ (sqDist X 0 1))
    (o03 : (sqDist X 0 4) ≤ (sqDist X 0 1))
    (o04 : (sqDist X 1 2) ≤ (sqDist X 0 1))
    (o05 : (sqDist X 1 3) ≤ (sqDist X 0 1))
    (o06 : (sqDist X 1 4) ≤ (sqDist X 0 1))
    (o07 : (sqDist X 2 3) ≤ (sqDist X 0 1))
    (o08 : (sqDist X 2 4) ≤ (sqDist X 0 1))
    (o09 : (sqDist X 3 4) ≤ (sqDist X 0 1))
    (o12 : (sqDist X 0 3) ≤ (sqDist X 0 2))
    (o13 : (sqDist X 0 4) ≤ (sqDist X 0 2))
    (o14 : (sqDist X 1 2) ≤ (sqDist X 0 2))
    (o15 : (sqDist X 1 3) ≤ (sqDist X 0 2))
    (o16 : (sqDist X 1 4) ≤ (sqDist X 0 2))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X 25789361418 15542428168 17330546932 15750852701 18882699195 15888555881 16117836819 18878793226 19295704301 18467212336)
    (square X ⟨-1971376646, 4774626300, -5195256167, 31024446051, -30165570854, 1773874854, 30333888081, -21137423880, 14002839854, -23727135973, -1837558909⟩))
    (Valid.add (square X ⟨11945685656, -40134438503, 22271308435, -12050676723, -25377823374, 18494575827, -9296956312, -18163109163, 30027486356, 25688042771, 3521727868⟩)
    (square X ⟨-4966776986, 24139673739, -1380961108, -31211255672, -23383128663, 50157712215, 11729401210, 16975942536, -7014165018, -3224702405, -36180532337⟩)))
    (Valid.add (Valid.add (square X ⟨-251562419468, -56884906367, -13677163572, 20904869217, 31649797737, 44017560724, 55091833950, 56365441209, 47222879490, 47004899669, 50598632274⟩)
    ((positive (low1 b1) (order01 o01)).mul 814338896115))
    (Valid.add ((positive (high0 b0) (order02 o02)).mul 680465251634)
    (Valid.add ((positive (low2 b2) (order02 o02)).mul 7226688519)
    ((positive (high0 b0) (order03 o03)).mul 719587674960)))))
    (Valid.add (Valid.add (Valid.add ((positive (high0 b0) (order04 o04)).mul 635251385846)
    ((positive (high0 b0) (order05 o05)).mul 216598259813))
    (Valid.add ((positive (low5 b5) (order05 o05)).mul 729620189584)
    (Valid.add ((positive (high0 b0) (order06 o06)).mul 111662512762)
    ((positive (low6 b6) (order06 o06)).mul 770239948538))))
    (Valid.add (Valid.add ((positive (low3 b3) (order07 o07)).mul 10846922384)
    ((positive (low7 b7) (order07 o07)).mul 763844452475))
    (Valid.add ((positive (low5 b5) (order08 o08)).mul 11191658041)
    (Valid.add ((positive (low8 b8) (order08 o08)).mul 759073173271)
    ((positive (low4 b4) (order09 o09)).mul 199735927358))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low9 b9) (order09 o09)).mul 759027537796)
    ((positive (high0 b0) (order12 o12)).mul 47400050651))
    (Valid.add ((positive (low2 b2) (order12 o12)).mul 696408879677)
    ((positive (high9 b9) (order12 o12)).mul 27074393691)))
    (Valid.add (Valid.add ((positive (high0 b0) (order13 o13)).mul 47389546687)
    ((positive (low3 b3) (order13 o13)).mul 616381184410))
    (Valid.add ((positive (low7 b7) (order13 o13)).mul 30653088273)
    (Valid.add ((positive (high0 b0) (order14 o14)).mul 47109183461)
    ((positive (low3 b3) (order14 o14)).mul 119774316085)))))
    (Valid.add (Valid.add (Valid.add ((positive (low4 b4) (order14 o14)).mul 802642853496)
    ((positive (high0 b0) (order15 o15)).mul 40699460461))
    (Valid.add ((positive (low8 b8) (order15 o15)).mul 446015521302)
    (Valid.add ((positive (high0 b0) (order16 o16)).mul 34899184833)
    ((positive (low7 b7) (order16 o16)).mul 480660531002))))
    (Valid.add (Valid.add ((positive (low3 b3) (order23 o23)).mul 397401364599)
    ((positive (low5 b5) (order23 o23)).mul 360186646152))
    (Valid.add ((positive (high6 b6) (order23 o23)).mul 221188504316)
    (Valid.add ((positive (low7 b7) (order23 o23)).mul 182963686530)
    ((positive (high8 b8) (order23 o23)).mul 107510658444)))))))
  have s0 := scalar ⟨33997867465527217147020, -29121444100758442558668, 6771687708485483185087, 10000000000000000000000, 853876749111292723200⟩ [125395] h.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨6403845637141428227212, 7151883945758083171148, -3373324010190690189782, 10000000000000000000000, 853876749111292723200⟩ [103695, 127324, 174583] h.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨-711725227970180100980, 16824496761718389424396, -5984484941432723096253, 10000000000000000000000, 853876749111292723200⟩ [103695, 127324, 174583] h.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-11610493108262247805812, 25407200847226246883716, -3327670266090510364696, 10000000000000000000000, 853876749111292723200⟩ [91880, 103695, 127324, 174583] h.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-8375131421802680497012, 26473812937066845961988, -7905763074130449386786, 10000000000000000000000, 853876749111292723200⟩ [91880, 103695, 127324, 174583] h.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-5308097092174970041204, 23156145511999330217316, -7704712023775838163255, 10000000000000000000000, 853876749111292723200⟩ [91880, 103695, 127324, 174583] h.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-4011364153697899590516, 21364787055383895785512, -7218023048678114004228, 10000000000000000000000, 853876749111292723200⟩ [91880, 103695, 127324, 174583] h.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-711724822223348773748, 16824496005613998551440, -5984484591007729407976, 10000000000000000000000, 853876749111292723200⟩ [103695, 127324, 174583] h.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨-652051504605339530100, 16742824609814324050856, -5962437063642354004216, 10000000000000000000000, 853876749111292723200⟩ [103695, 127324, 174583] h.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-1080202518407107523444, 17330207932838934426656, -6121879989736514718100, 10000000000000000000000, 853876749111292723200⟩ [103695, 127324, 174583] h.p9 b9 (by decide +kernel)
  exact finish h hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 (by decide +kernel)

end
end MorseAnd2DLJ.Five.Replay
