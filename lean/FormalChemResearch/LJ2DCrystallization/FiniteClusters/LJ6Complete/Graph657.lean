module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Ranges
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Check
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Tensor

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768


theorem exclude657 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 657) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 657 0 = true by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 657 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 657 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 657 3 = false by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 657 4 = true by decide)
        simpa [edge] using l)
  have b5 := small (lj6_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e5.symm.trans (show bit 657 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 657 6 = false by decide)
        simpa [edge] using l)
  have b7 := big (lj6_global_minimizer_bounds X h 1 4 (by decide))
    (by have l := e7.symm.trans (show bit 657 7 = true by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 657 8 = false by decide)
        simpa [edge] using l)
  have b9 := big (lj6_global_minimizer_bounds X h 2 3 (by decide))
    (by have l := e9.symm.trans (show bit 657 9 = true by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 657 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 657 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 657 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 657 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 657 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X 0 (-6205562888) (-6205562891) (-16670271796) 6118886867 6205562891 6205562888 (-6118886867) 16670271796 0 (-3633129804) 3633129808 (-3633129808) 3633129803 0)
    (Valid.add (tensor_ok X 0 8132108464 8132108456 (-3593725944) (-9720044176) (-8132108456) (-8132108465) 9720044176 3593725945 0 (-13830510983) 13830510978 (-13830510978) 13830510984 0)
    (tensor_ok X (-7145399938) 7007734203 7007734202 (-8951660984) (-13433590437) 7007734201 7007734202 (-13433590437) (-8951660984) (-21896366057) (-7281762608) (-7281762607) (-7281762607) (-7281762607) (-5487286835))))
    (Valid.add (square X ⟨-1,0,-15349608935,-15349608917,11525058456,4084242801,15349608918,15349608937,-4084242803,-11525058456,0,4342005505,-4342005484,4342005487,-4342005504,1⟩)
    (Valid.add (square X ⟨-21494641031,7159158924,2888677368,2888677367,1294971776,-16316549558,2888677365,2888677365,-16316549559,1294971781,3282823626,8590317889,8590317877,8590317878,8590317888,15530632766⟩)
    (square X ⟨-1,1,-7239259635,-7239259678,3769228090,-13631901156,7239259679,7239259634,13631901153,-3769228090,1,-24182856208,24182856233,-24182856233,24182856209,2⟩))))
    (Valid.add (Valid.add (square X ⟨0,0,-17799794129,17799794086,-28,-11,-17799794086,17799794127,11,31,0,-22299342788,-22299342748,22299342746,22299342788,2⟩)
    (Valid.add (square X ⟨-1,2,14427995117,14427995149,39620987357,-1840901124,-14427995146,-14427995115,1840901120,-39620987383,0,-712498269,712498230,-712498217,712498283,-11⟩)
    (square X ⟨1288046620,-966845682,-6144137247,-6144137249,32776415726,439942636,-6144137257,-6144137260,439942636,32776415692,2305090481,-13750787863,-13750787858,-13750787860,-13750787867,32194219323⟩)))
    (Valid.add (square X ⟨-42375782547,-27082168418,21307407729,21307407726,6635116759,12900183805,21307407724,21307407727,12900183805,6635116752,-14543736608,-9505301470,-9505301471,-9505301472,-9505301468,-11913257450⟩)
    (Valid.add ((positive (low0 b0) (low3 b3)).mul 191465672117)
    ((positive (low0 b0) (low8 b8)).mul 191465672109)))))
    (Valid.add (Valid.add (Valid.add ((positive (low0 b0) (low9 b9)).mul 23978902545)
    (Valid.add ((positive (low0 b0) (high0 b0)).mul 212849305)
    ((positive (low1 b1) (low11 b11)).mul 79492915318)))
    (Valid.add ((positive (low2 b2) (low13 b13)).mul 79492915289)
    (Valid.add ((positive (low3 b3) (low4 b4)).mul 33727389725)
    ((positive (low3 b3) (low7 b7)).mul 90062373172))))
    (Valid.add (Valid.add ((positive (low3 b3) (low9 b9)).mul 194506068265)
    (Valid.add ((positive (low3 b3) (low14 b14)).mul 38937106825)
    ((positive (low4 b4) (low7 b7)).mul 42617341351)))
    (Valid.add (Valid.add ((positive (low4 b4) (low8 b8)).mul 90062373169)
    ((positive (low4 b4) (low9 b9)).mul 134574595623))
    (Valid.add ((positive (low4 b4) (low10 b10)).mul 101450294087)
    ((positive (low4 b4) (low12 b12)).mul 101450294062))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low4 b4) (high1 b1)).mul 18749884647)
    (Valid.add ((positive (low4 b4) (high2 b2)).mul 18749884632)
    ((positive (low4 b4) (high4 b4)).mul 872145745)))
    (Valid.add ((positive (low4 b4) (high14 b14)).mul 834236431)
    (Valid.add ((positive (low5 b5) (low10 b10)).mul 79492915317)
    ((positive (low6 b6) (low12 b12)).mul 79492915319))))
    (Valid.add (Valid.add ((positive (low7 b7) (low8 b8)).mul 33727389714)
    (Valid.add ((positive (low7 b7) (low9 b9)).mul 134574595619)
    ((positive (low7 b7) (low11 b11)).mul 101450294061)))
    (Valid.add (Valid.add ((positive (low7 b7) (low13 b13)).mul 101450294091)
    ((positive (low7 b7) (high5 b5)).mul 18749884634))
    (Valid.add ((positive (low7 b7) (high6 b6)).mul 18749884640)
    ((positive (low7 b7) (high7 b7)).mul 872145335)))))
    (Valid.add (Valid.add (Valid.add ((positive (low7 b7) (high14 b14)).mul 834236436)
    (Valid.add ((positive (low8 b8) (low9 b9)).mul 194506068270)
    ((positive (low8 b8) (low14 b14)).mul 38937106835)))
    (Valid.add ((positive (low9 b9) (low10 b10)).mul 38424725737)
    (Valid.add ((positive (low9 b9) (low11 b11)).mul 38424725791)
    ((positive (low9 b9) (low12 b12)).mul 38424725795))))
    (Valid.add (Valid.add ((positive (low9 b9) (low13 b13)).mul 38424725734)
    (Valid.add ((positive (low9 b9) (low14 b14)).mul 109535897083)
    ((positive (low9 b9) (high9 b9)).mul 2658717721)))
    (Valid.add (Valid.add ((positive (low10 b10) (low12 b12)).mul 279650432560)
    ((positive (low10 b10) (low13 b13)).mul 101580024348))
    (Valid.add ((positive (low11 b11) (low12 b12)).mul 101580024330)
    ((positive (low11 b11) (low13 b13)).mul 279650432561)))))))
  have s0 := scalar ⟨-2182817910959029092352,1705199056417137098752,-192981435799937384448,10000000000000000000000,-310193276926405443584⟩
    [] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨9970445204177989664768,2077754765452921274368,-2009576245861379473408,10000000000000000000000,-310193276926405443584⟩
    [91880, 103695, 127324, 174583] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨9970445204238272299008,2077754765370280640512,-2009576245838997880832,10000000000000000000000,-310193276926405443584⟩
    [91880, 103695, 127324, 174583] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨973323293666840281088,14563007224267174576128,-5406880156112447864832,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-11882405692457239969792,6656818794332567896064,-693600153605343805440,10000000000000000000000,-310193276926405443584⟩
    [] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨9970445204234914758656,2077754765374881529856,-2009576245840244113408,10000000000000000000000,-310193276926405443584⟩
    [91880, 103695, 127324, 174583] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨9970445204181424799744,2077754765448215003136,-2009576245860104929280,10000000000000000000000,-310193276926405443584⟩
    [91880, 103695, 127324, 174583] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-11882405771695005630464,6656818834783285018624,-693600157694992580608,10000000000000000000000,-310193276926405443584⟩
    [] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨973323294195144196096,14563007223525904744448,-5406880155909973082112,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-21859229978984863236096,11749967201337264308224,-1208527704574822187008,10000000000000000000000,-310193276926405443584⟩
    [] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨6360876910316974243840,7051990267334333825024,-3359566279100683255808,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨6360876910282750820352,7051990267381727363072,-3359566279113567633408,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨6360876910278924566528,7051990267387024769024,-3359566279115008901120,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨6360876910314037182464,7051990267338398105600,-3359566279101788454912,10000000000000000000000,-310193276926405443584⟩
    [91880, 97787, 103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨9224898295688903786496,3101268291183988178944,-2287089716678362398720,10000000000000000000000,-310193276926405443584⟩
    [91880, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
