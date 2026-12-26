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


theorem exclude120 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 120) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 120 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 120 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 120 2 = false by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 120 3 = true by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 120 4 = true by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 120 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 120 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 120 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 120 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 120 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 120 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 120 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 120 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 120 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 120 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (tensor_ok X (-377) 1719433 (-1719511) (-1684622) 1685266 (-1656981) 1655523 1749589 (-1747616) 1173 2533175 (-21747) 20622 (-2533923) (-415))
    (Valid.add (tensor_ok X 622 (-1756284) 1754115 (-1660455) 1661640 1688753 (-1689353) 1724929 (-1725851) 181 (-21143) (-2539868) 2542261 21571 (-880))
    (tensor_ok X 6397329 7885410 7885103 (-1148811) (-1148583) (-1148379) (-1148774) 7885021 7885389 4398768 8999796 8997927 8997488 8999617 4398873)))
    (Valid.add (tensor_ok X 0 8118585432 8118585437 (-2606113967) (-2606113970) 2606113969 2606113967 (-8118585435) (-8118585435) 13937512117 (-1) (-3) 0 2 (-13937512118))
    (Valid.add (tensor_ok X (-9612199579) (-2954480228) (-2954480236) 14983805370 14983805371 14983805363 14983805379 (-2954480233) (-2954480233) 21201871939 1027835500 1027835502 1027835499 1027835498 21201871938)
    (square X ⟨-2600562048,-19121146438,-8972908789,-8972908791,11754990984,11754990985,11754990978,11754990992,-8972908791,-8972908790,-18295763704,-500161397,-500161391,-500161384,-500161387,-18295763703⟩))))
    (Valid.add (Valid.add (square X ⟨-2206324102,20366103251,7645336359,7645336392,5389497482,5389497481,5389497488,5389497474,7645336373,7645336376,-9786152549,-23284952759,-23284952756,-23284952755,-23284952756,-9786152548⟩)
    (Valid.add (square X ⟨0,1,-29866126878,-29866126879,-5005915385,-5005915379,5005915394,5005915371,29866126882,29866126877,17570919068,-9,-14,15,7,-17570919072⟩)
    (square X ⟨7,-13,-11550544643,11550544598,17155996966,-17155996949,7437947515,-7437947501,-26641907368,26641907334,28,-33781449736,13348399602,-13348399650,33781449749,49⟩)))
    (Valid.add (Valid.add (square X ⟨-13,25,26641907387,-26641907318,7437947488,-7437947528,-17155996971,17155996947,-11550544579,11550544663,-40,13348399650,33781449755,-33781449733,-13348399603,-105⟩)
    (square X ⟨-6212279548,10243750145,18171553396,18171553525,-11279814874,-11279814877,-11279814835,-11279814914,18171553448,18171553461,-37980283277,13723816556,13723816557,13723816673,13723816687,-37980283285⟩))
    (Valid.add (square X ⟨1,-1,15956036123,15956036168,-4196827487,-4196827486,4196827506,4196827474,-15956036149,-15956036151,51851133684,-17,-16,14,12,-51851133677⟩)
    (square X ⟨406248173635,1897387587,-12139208912,-12139208923,-17826420199,-17826420199,-17826420198,-17826420202,-12139208917,-12139208919,-40380388817,-8834789063,-8834789065,-8834789076,-8834789078,-40380388817⟩)))))
  have s0 := scalar ⟨12714861498205086941184,-1423929411237331337216,-1063232806604645728256,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨4263691857117982490624,10075903408691008765952,-4169657048238460502016,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨4263691850275540697088,10075903418103511384064,-4169657050790546636800,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-26924817017068629000192,14428675695336100986880,-1480308007216166469632,10000000000000000000000,153851890367239290880⟩
    [] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-26924817016629586034688,14428675695111967866880,-1480308007193504645120,10000000000000000000000,153851890367239290880⟩
    [] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-26924817015127635132416,14428675694345230221312,-1480308007115987877888,10000000000000000000000,153851890367239290880⟩
    [] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-26924817022093795262464,14428675697901431685120,-1480308007475524665344,10000000000000000000000,153851890367239290880⟩
    [] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨4263691854016192446464,10075903412957846962176,-4169657049395360694272,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨4263691852805261230080,10075903414623612698624,-4169657049847015931904,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-11543179632036427071488,32198688755965136732160,-10207635907595953242112,10000000000000000000000,153851890367239290880⟩
    [91880, 103695, 127324, 174583] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨6327474579969772879872,7243396507943344013312,-3402080398012260548608,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨6327474579194612023296,7243396509010351882240,-3402080398305511604224,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨6327474572210780241920,7243396518568082276352,-3402080400892224864256,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨6327474571357194289152,7243396519730093228032,-3402080401202234261504,10000000000000000000000,153851890367239290880⟩
    [103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨-11543179632040925462528,32198688755971524657152,-10207635907597712752640,10000000000000000000000,153851890367239290880⟩
    [91880, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
