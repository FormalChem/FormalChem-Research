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


theorem exclude103 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 103) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 103 0 = true by decide)
        simpa [edge] using l)
  have b1 := big (lj6_global_minimizer_bounds X h 0 2 (by decide))
    (by have l := e1.symm.trans (show bit 103 1 = true by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 103 2 = true by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 103 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 103 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 103 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 103 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 103 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 103 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 103 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 103 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 103 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 103 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 103 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 103 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (Valid.add (Valid.add (tensor_ok X 4665701 (-621679) (-630857) (-2544821) (-2577567) (-609362) (-597691) (-2602500) (-2565734) (-8920027) 2511504 2514617 2518081 2509753 (-647551))
    (tensor_ok X 2778 3156232 3169381 (-7301741) (-7283902) (-3186022) (-3165238) 7279895 7267044 (-30700) 3376 6116 15443 6227 3094))
    (Valid.add (tensor_ok X 2371 17932205 (-17929264) (-6991) (-9041) 17923784 (-17929274) 5021 5675 3258 (-31785684) (-31784912) 31783364 31784403 (-655))
    (tensor_ok X 3126014 595859 597581 (-36682069) (-36680930) 593538 596455 (-36683527) (-36683443) 38008524 (-5993116) (-5992004) (-5995426) (-5998128) (-13438325))))
    (Valid.add (Valid.add (tensor_ok X 34 1226 992 (-7349127103) 7349126277 (-972) (-1263) (-7349126370) 7349126960 152 (-5664674014) 5664674110 (-5664673993) 5664674108 (-12))
    (tensor_ok X (-691279581) (-926642455) (-926649675) 741946411 741946000 (-926649630) (-926642472) 741946180 741946221 9755182412 9635473181 9635473023 9635473128 9635473182 1971892313))
    (Valid.add (tensor_ok X (-8193036188) (-6486743173) (-6486745725) 2719834523 2719833924 (-6486745737) (-6486743197) 2719833909 2719834500 (-1307311147) 1337724174 1337724213 1337724206 1337724224 (-38838119761))
    (Valid.add (square X ⟨84528554,151058783,95896244,95897984,-247793730,-247788659,95896001,95894099,-247789184,-247794406,253666952,-135931345,-135931953,-135932112,-135931302,23809705⟩)
    (square X ⟨69,-60,-2311652634,2311627334,-6781,-5458,-2311627452,2311652766,5338,6908,73,3341369004,3341367429,-3341367041,-3341369201,97⟩)))))
    (Valid.add (Valid.add (Valid.add (square X ⟨414389739,-5174130639,891035038,891033848,6978723461,6978717276,891033593,891034813,6978717799,6978724338,7736698271,-9701647494,-9701646825,-9701646627,-9701647835,3539080579⟩)
    (square X ⟨-13,119,3765304034,3765300010,-12981361574,-12981358386,-3765299997,-3765304110,12981357660,12981361343,-224,-5361,-10330,10949,5819,-120⟩))
    (Valid.add (square X ⟨49,-15,627,515,-23512602573,23512602191,-556,-706,-23512602159,23512602809,-242,-18217389987,18217390027,-18217390068,18217389915,124⟩)
    (Valid.add (square X ⟨13810276975,5978196238,2462853269,2462867409,-3495340192,-3495340554,2462867437,2462853357,-3495340338,-3495340375,-47504345176,-8247378753,-8247379036,-8247378799,-8247378955,45626912499⟩)
    (square X ⟨-143088844661,5820588311,2172028615,2172022186,-5167106931,-5167107324,2172022193,2172028655,-5167107356,-5167106825,27518194314,6392190237,6392190407,6392190332,6392190366,73767170813⟩))))
    (Valid.add (Valid.add ((positive (low0 b0) (low1 b1)).mul 36645595275)
    ((positive (low0 b0) (low2 b2)).mul 36645565813))
    (Valid.add ((positive (low0 b0) (low5 b5)).mul 36645565298)
    (Valid.add ((positive (low0 b0) (low6 b6)).mul 36645595018)
    ((positive (low0 b0) (low14 b14)).mul 26818515252))))))
    (Valid.add (Valid.add (Valid.add (Valid.add ((positive (low0 b0) (high0 b0)).mul 767004793)
    ((positive (low1 b1) (low5 b5)).mul 29969104225))
    (Valid.add ((positive (low1 b1) (low9 b9)).mul 30102274014)
    ((positive (low1 b1) (low14 b14)).mul 69565976424)))
    (Valid.add (Valid.add ((positive (low1 b1) (high1 b1)).mul 380582297)
    ((positive (low2 b2) (low6 b6)).mul 29969104036))
    (Valid.add ((positive (low2 b2) (low9 b9)).mul 30102512168)
    (Valid.add ((positive (low2 b2) (low14 b14)).mul 69565976969)
    ((positive (low2 b2) (high2 b2)).mul 380582146)))))
    (Valid.add (Valid.add (Valid.add ((positive (low3 b3) (low4 b4)).mul 302813657117)
    ((positive (low5 b5) (low9 b9)).mul 30102512529))
    (Valid.add ((positive (low5 b5) (low14 b14)).mul 69565977060)
    (Valid.add ((positive (low5 b5) (high5 b5)).mul 380582123)
    ((positive (low6 b6) (low9 b9)).mul 30102275008))))
    (Valid.add (Valid.add ((positive (low6 b6) (low14 b14)).mul 69565975050)
    ((positive (low6 b6) (high6 b6)).mul 380582292))
    (Valid.add ((positive (low7 b7) (low8 b8)).mul 302813659914)
    (Valid.add ((positive (low10 b10) (low11 b11)).mul 225262419217)
    ((positive (low12 b12) (low13 b13)).mul 225262418535)))))))
  have s0 := scalar ⟨-9796854152014503870464,5588248533171715440640,-585670028416121634816,10000000000000000000000,-259520053363109003264⟩
    [] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨-4933989612512175194112,3105766395945048604672,-334686163130189873152,10000000000000000000000,-259520053363109003264⟩
    [] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨-4933987450429977395200,3105765292188739567616,-334686051533400834048,10000000000000000000000,-259520053363109003264⟩
    [] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨10718217053775071281152,1036598671726532231168,-1727193022228875968512,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨10718217147314320965632,1036598543865164726272,-1727192987570516000768,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-4933987450358662692864,3105765292152333533184,-334686051529720004608,10000000000000000000000,-259520053363109003264⟩
    [] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-4933989602401161576448,3105766390783396544512,-334686162608336470016,10000000000000000000000,-259520053363109003264⟩
    [] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨10718217138247156367360,1036598556252105474048,-1727192990922926718976,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨10718217014650337230848,1036598725176082563072,-1727193036694508797952,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨2478814389485631438848,12420962198254491009024,-4819928533229246611456,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨8651363715221328756736,3868755884421299044352,-2494254230242519416832,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨8651363688824423055360,3868755920719134588928,-2494254240097866088448,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨8651363709988638818304,3868755891631593357312,-2494254232211127533568,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨8651363689948680028160,3868755919155369607168,-2494254239660247089152,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨-8588576463830029172736,28057111928321565786112,-9101897470308291444736,10000000000000000000000,-259520053363109003264⟩
    [91880, 97787, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
