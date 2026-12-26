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

theorem leaf0_1 {X : Config 2 5} (h : Context X)
    (b0 : Range 170724 269101 (sqDist X 0 1))
    (b1 : Range 80066 269101 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 269101 (sqDist X 1 4))
    (b7 : Range 80066 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 80066 114093 (sqDist X 3 4))
    (o01 : (sqDist X 0 2) ≤ (sqDist X 0 1))
    (o02 : (sqDist X 0 3) ≤ (sqDist X 0 1))
    (o06 : (sqDist X 1 4) ≤ (sqDist X 0 1))
    (o07 : (sqDist X 2 3) ≤ (sqDist X 0 1))
    (o08 : (sqDist X 2 4) ≤ (sqDist X 0 1))
    (o12 : (sqDist X 0 3) ≤ (sqDist X 0 2))
    (o13 : (sqDist X 0 4) ≤ (sqDist X 0 2))
    (o15 : (sqDist X 1 3) ≤ (sqDist X 0 2))
    (o16 : (sqDist X 1 4) ≤ (sqDist X 0 2))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X (-5751431330) (-6529322835) (-2736968742) 14093831682 (-14682891980) (-14135998663) 5295609434 (-3183891966) (-7129042243) (-877683328))
    (tensor_ok X (-13349623957) (-5161347214) (-54371639110) (-66968375110) (-1001290484) (-33253612272) (-40174612216) (-37523093016) (-33473877013) (-61999607205)))
    (Valid.add (square X ⟨-2635523, 21542351, 3961346, -12457656, -26187706, -26263125, -4398796, 5238381, 12247101, -1382874, -1348174⟩)
    (square X ⟨-4773485741, 8700589117, -7910060097, 52821400578, -27439893098, 3517098609, 9769628740, -43043387715, 9371013159, -7162876531, -5129056843⟩)))
    (Valid.add (Valid.add (square X ⟨-1655494640, 27161906599, 33276589033, 14241805311, 87469166336, -70047124110, -44333274611, -52785029779, -2703246424, -9044336836, -6794559973⟩)
    (square X ⟨-6382008648, -82044016591, 91184460548, -26286751618, -37670285978, 27187840744, -66383480186, -51098069665, 70806477946, 85343204446, -11841523089⟩))
    (Valid.add (square X ⟨97872287916, -64730878509, -18203898916, 17616816352, -39272100828, -61317077002, -41340447430, -29772692552, -25097523733, -12650811218, 319586600710⟩)
    (Valid.add (square X ⟨-1025573287341, 36375612978, 30344707353, 19261399428, 95044639877, 39089642316, 74292660463, 59136834114, 59776844408, 55295450753, 363294642535⟩)
    ((positive (high0 b0) (order01 o01)).mul 934230151712)))))
    (Valid.add (Valid.add (Valid.add ((positive (high0 b0) (order02 o02)).mul 1352767553491)
    ((positive (high0 b0) (order06 o06)).mul 893852317658))
    (Valid.add ((positive (high0 b0) (order07 o07)).mul 464695264823)
    ((positive (high0 b0) (order08 o08)).mul 404110448265)))
    (Valid.add (Valid.add ((positive (low8 b8) (order08 o08)).mul 673793497845)
    ((positive (high9 b9) (order08 o08)).mul 393279))
    (Valid.add ((positive (high0 b0) (order12 o12)).mul 1256907)
    (Valid.add ((positive (high1 b1) (order12 o12)).mul 2186618816674)
    ((positive (low2 b2) (order12 o12)).mul 329026500858))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low3 b3) (order12 o12)).mul 587727)
    ((positive (low6 b6) (order12 o12)).mul 62703695451))
    (Valid.add ((positive (high9 b9) (order12 o12)).mul 2380929189693)
    ((positive (high1 b1) (order13 o13)).mul 1154385)))
    (Valid.add (Valid.add ((positive (low3 b3) (order13 o13)).mul 1153026)
    ((positive (high1 b1) (order15 o15)).mul 454018581554))
    (Valid.add ((positive (low3 b3) (order15 o15)).mul 1216810077620)
    (Valid.add ((positive (low5 b5) (order15 o15)).mul 325757226316)
    ((positive (high0 b0) (order16 o16)).mul 1255601)))))
    (Valid.add (Valid.add (Valid.add ((positive (high1 b1) (order16 o16)).mul 413140083848)
    ((positive (low3 b3) (order16 o16)).mul 4941798))
    (Valid.add ((positive (low6 b6) (order16 o16)).mul 201856866200)
    (Valid.add ((positive (high9 b9) (order16 o16)).mul 679505)
    ((positive (high1 b1) (order23 o23)).mul 588115))))
    (Valid.add (Valid.add ((positive (high2 b2) (order23 o23)).mul 1084383357983)
    ((positive (low3 b3) (order23 o23)).mul 1999148390687))
    (Valid.add ((positive (low4 b4) (order23 o23)).mul 95344071879)
    (Valid.add ((positive (low5 b5) (order23 o23)).mul 581031508051)
    ((positive (low7 b7) (order23 o23)).mul 580156481691)))))))
  have s0 := scalar ⟨27698836671727512135873, -17173632043893630651192, 2832503511838375540435, 10000000000000000000000, 9048167501170993004544⟩ [] h.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨15576532942569433278657, -95387010562487826532, -1838849088112633619497, 10000000000000000000000, 9048167501170993004544⟩ [103695, 115509, 127324, 174583] h.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨-99583846505296122795839, 152435100841018276546604, -42615511353024082384249, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-137204203078729447954239, 205298576670829782693890, -57058333581602398764291, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-55704246356076836869951, 92329749465182168516388, -26337720224846452050640, 10000000000000000000000, 9048167501170993004544⟩ [91880, 103695, 127324, 174583] h.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-104622247020910820120383, 159443433892905217574454, -44519588601001731924298, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-104622187627167575103295, 159443347538180172682948, -44519562413449167696394, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-91342815863515306186559, 141013059385413093287692, -39512291944739280380241, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨-77805727306986129643327, 122366256774435945543712, -34446195615046337946998, 10000000000000000000000, 9048167501170993004544⟩ [91880, 97787, 103695, 127324, 174583] h.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-362397837400060469368639, 682390608951149306700036, -309693218919976246112054, 10000000000000000000000, 9048167501170993004544⟩ [97079] h.p9 b9 (by decide +kernel)
  exact finish h hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 (by decide +kernel)

end
end MorseAnd2DLJ.Five.Replay
