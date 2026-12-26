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


theorem exclude659 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 659) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 659 0 = true by decide)
        simpa [edge] using l)
  have b1 := big (lj6_global_minimizer_bounds X h 0 2 (by decide))
    (by have l := e1.symm.trans (show bit 659 1 = true by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 659 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 659 3 = false by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 659 4 = true by decide)
        simpa [edge] using l)
  have b5 := small (lj6_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e5.symm.trans (show bit 659 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 659 6 = false by decide)
        simpa [edge] using l)
  have b7 := big (lj6_global_minimizer_bounds X h 1 4 (by decide))
    (by have l := e7.symm.trans (show bit 659 7 = true by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 659 8 = false by decide)
        simpa [edge] using l)
  have b9 := big (lj6_global_minimizer_bounds X h 2 3 (by decide))
    (by have l := e9.symm.trans (show bit 659 9 = true by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 659 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 659 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 659 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 659 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 659 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X 1310846186 (-1310846186) 3205480514 (-3205480514) 0 0 (-2101064202) (-1934625703) 2834059856 1934625703 2101064202 (-2834059856) 0 1381442813 (-1381442814))
    (tensor_ok X (-3778550913) 3778550913 5202851651 (-5202851651) 0 0 3721440669 2582935271 (-866216307) (-2582935271) (-3721440669) 866216307 0 2567147209 (-2567147209)))
    (Valid.add (tensor_ok X 254137351 254137351 5722907560 5722907560 (-5101501150) (-4938918082) (-2802849145) 1860074074 (-4447612629) 1860074074 (-2802849145) (-4447612629) (-3998336233) 774885221 774885221)
    (Valid.add (tensor_ok X 2540041901 2540041901 (-5130265507) (-5130265507) (-3570212732) 5435665983 (-4023045259) (-1206474933) (-1168728263) (-1206474933) (-4023045259) (-1168728263) (-10527506079) (-2897478467) (-2897478467))
    (tensor_ok X (-623991935) (-623991935) (-3242423914) (-3242423914) 4948330179 (-9323670138) (-10722537327) 15612831741 19293567049 15612831741 (-10722537327) 19293567049 (-11645195512) 15159841700 15159841700))))
    (Valid.add (Valid.add (square X ⟨1466741771,-867090707,-867090712,3431242304,3431242306,8404420319,-5402303621,-7643593130,5356639705,1449603690,5356639706,-7643593127,1449603688,-9419566607,-6981875922,-6981875924⟩)
    (Valid.add (square X ⟨0,-11184695578,11184695578,4707378260,-4707378259,2,-1,6790825052,1190066684,-5602825219,-1190066682,-6790825056,5602825219,-2,-5211982877,5211982874⟩)
    (square X ⟨0,-3852392172,3852392172,-29614148255,29614148257,1,1,4582677344,88783891,-5876403205,-88783892,-4582677343,5876403204,0,-6171717332,6171717331⟩)))
    (Valid.add (square X ⟨-1222161499,4296727572,4296727573,-13600502381,-13600502378,-13301597196,-13440449872,-14227057085,6513731463,13457793917,6513731463,-14227057087,13457793917,-3214960883,15383803096,15383803096⟩)
    (Valid.add (square X ⟨0,-1817244143,1817244143,-2580667359,2580667361,1,0,24079369040,158964734,12859247469,-158964735,-24079369040,-12859247470,0,19155279797,-19155279798⟩)
    (square X ⟨3473399848,-80708425,-80708425,-19038142599,-19038142599,1028169383,30231191232,6587946663,-3766188242,19678603259,-3766188242,6587946662,19678603258,-17362868910,-14362018747,-14362018747⟩)))))
    (Valid.add (Valid.add (Valid.add (square X ⟨1,-639611614,639611614,156021582,-156021583,0,0,6402900069,66894654,44492255654,-66894653,-6402900069,-44492255654,0,-37957422281,37957422281⟩)
    (Valid.add (square X ⟨-74856992024,3678731032,3678731032,23258178889,23258178888,-9169554905,14376479901,-2544152105,-2995287009,16090606472,-2995287009,-2544152105,16090606470,-10087467526,2662299196,2662299198⟩)
    ((positive (low0 b0) (low8 b8)).mul 16954759263)))
    (Valid.add ((positive (low1 b1) (low11 b11)).mul 16954759263)
    (Valid.add ((positive (low4 b4) (low7 b7)).mul 70566826802)
    ((positive (low4 b4) (low8 b8)).mul 27238201887))))
    (Valid.add (Valid.add ((positive (low4 b4) (low9 b9)).mul 70566826802)
    (Valid.add ((positive (low4 b4) (low11 b11)).mul 27238201888)
    ((positive (low4 b4) (low12 b12)).mul 30606626971)))
    (Valid.add ((positive (low4 b4) (high0 b0)).mul 9938184811)
    (Valid.add ((positive (low4 b4) (high1 b1)).mul 9938184811)
    ((positive (low4 b4) (high5 b5)).mul 4164681169))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low4 b4) (high13 b13)).mul 39768666682)
    (Valid.add ((positive (low4 b4) (high14 b14)).mul 39768666678)
    ((positive (low6 b6) (low12 b12)).mul 44856920230)))
    (Valid.add ((positive (low6 b6) (low13 b13)).mul 72586865757)
    (Valid.add ((positive (low7 b7) (low8 b8)).mul 85422346491)
    ((positive (low7 b7) (low11 b11)).mul 262357697489))))
    (Valid.add (Valid.add ((positive (low7 b7) (low13 b13)).mul 219421283957)
    (Valid.add ((positive (low7 b7) (low14 b14)).mul 23233225721)
    ((positive (low7 b7) (high0 b0)).mul 48087433260)))
    (Valid.add ((positive (low7 b7) (high6 b6)).mul 29230112728)
    (Valid.add ((positive (low7 b7) (high7 b7)).mul 139454934)
    ((positive (low7 b7) (high10 b10)).mul 41333060980)))))
    (Valid.add (Valid.add (Valid.add ((positive (low8 b8) (low9 b9)).mul 262357697489)
    (Valid.add ((positive (low8 b8) (low14 b14)).mul 190793031082)
    ((positive (low9 b9) (low11 b11)).mul 85422346491)))
    (Valid.add ((positive (low9 b9) (low13 b13)).mul 23233225720)
    (Valid.add ((positive (low9 b9) (low14 b14)).mul 219421283956)
    ((positive (low9 b9) (high1 b1)).mul 48087433260))))
    (Valid.add (Valid.add ((positive (low9 b9) (high6 b6)).mul 41333060980)
    (Valid.add ((positive (low9 b9) (high9 b9)).mul 139454935)
    ((positive (low9 b9) (high10 b10)).mul 29230112728)))
    (Valid.add ((positive (low10 b10) (low12 b12)).mul 44856920230)
    (Valid.add ((positive (low10 b10) (low14 b14)).mul 72586865756)
    ((positive (low11 b11) (low13 b13)).mul 190793031080)))))))
  have s0 := scalar ⟨2797426589656110071808,-861355076697937936384,68567920064487546880,10000000000000000000000,-330587381698252636160⟩
    [494550, 607275] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨2797426589698796027904,-861355076721004773376,68567920067160285184,10000000000000000000000,-330587381698252636160⟩
    [494550, 607275] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨8853710598554562592768,3571019333617748803584,-2414831617925228003328,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨8853710598590813962240,3571019333567862800384,-2414831617911701897216,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨2381062285268927119360,-641516503579286175744,44371240974370947072,10000000000000000000000,-330587381698252636160⟩
    [494550] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨10133226905480659468288,1813273246444601999360,-1938239756354342354944,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 100741, 103695, 127324, 174583] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨12483509397524452474880,-1397543047309539672064,-1069754196432200400896,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨-499718205151538184192,829310492698467631104,-104385259453962338304,10000000000000000000000,-330587381698252636160⟩
    [] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨1081178701282314420224,14376525343717102452736,-5356936170536533229568,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-499718204903081902080,829310492571631222784,-104385259441138925568,10000000000000000000000,-330587381698252636160⟩
    [] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨12483509397489260167168,-1397543047261638623232,-1069754196445139959808,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨1081178701292965724160,14376525343702151856128,-5356936170532450074624,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨11332477297806014414848,172082336290681782272,-1494066421025085063168,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 100741, 103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨5559478494948378017792,8124873211898227589120,-3652202442923241373696,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨5559478494822201819136,8124873212073396404224,-3652202442970912260096,10000000000000000000000,-330587381698252636160⟩
    [91880, 97787, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
