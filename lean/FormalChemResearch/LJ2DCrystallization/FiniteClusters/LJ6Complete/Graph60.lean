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


theorem exclude60 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 60) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 60 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 60 1 = false by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 60 2 = true by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 60 3 = true by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 60 4 = true by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 60 5 = true by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 60 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 60 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 60 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 60 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 60 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 60 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 60 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 60 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 60 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (tensor_ok X 1946943 1948774 (-455651) (-455617) (-457249) (-105024) (-246888) (-244279) (-244408) (-244890) (-245799) (-244053) 1417098 1418090 1416446)
    (Valid.add (tensor_ok X 2952 199 (-1629440) 204014 1424283 176 2564606 (-321965) (-2241686) 2563768 (-322393) (-2243272) (-1000090) (-142648) 1145757)
    (tensor_ok X 1427 (-1298) (-704728) 1765432 (-1059415) (-88) 1109992 (-2776067) 1667129 1107882 (-2775271) 1666402 743389 (-1238707) 494851)))
    (Valid.add (Valid.add (tensor_ok X (-1054045440) (-1054045445) 1129377794 1129377793 1129377794 (-1082073275) 8540014396 8540014397 8540014394 8540014392 8540014393 8540014391 4255944809 4255944816 4255944805)
    (tensor_ok X (-13393942063) (-13393942059) 8662308438 8662308437 8662308438 28194453272 (-4101369924) (-4101369920) (-4101369920) (-4101369919) (-4101369917) (-4101369919) 14339025993 14339025989 14339025995))
    (Valid.add (square X ⟨1256921,-11131729,-11135062,695442,697280,696046,18013300,-1598428,-1598664,-1597222,-1597614,-1596391,-1598496,-7841,-7470,-8022⟩)
    (square X ⟨4823616817,-8649131954,-8649131958,-11783771465,-11783771471,-11783771467,-2209747837,13975700364,13975700361,13975700362,13975700360,13975700356,13975700358,10733779115,10733779109,10733779120⟩))))
    (Valid.add (Valid.add (square X ⟨6,-2,-1,3415955987,-11043958718,7628002744,-10,1251001120,-4044550054,2793548886,1251001123,-4044550052,2793548890,-30381758116,43987252613,-13605494353⟩)
    (Valid.add (square X ⟨-5,3,-1,-10780261982,2431826327,8348435647,8,-3947978237,890590381,3057387899,-3947978243,890590373,3057387891,-33251188017,-9685780441,42936968348⟩)
    (square X ⟨2,-12582761927,12582761931,-4,0,-1,-7,-23139101295,-23139101291,-23139101292,23139101291,23139101290,23139101293,7,6,19⟩)))
    (Valid.add (Valid.add (square X ⟨-5066174510,500078102,500078110,-1402480200,-1402480232,-1402480212,7689392830,12395328841,12395328822,12395328829,12395328855,12395328837,12395328845,-32262652066,-32262651964,-32262652140⟩)
    (square X ⟨0,0,0,-20716341671,4319686277,16396655396,0,37583746983,-7836808192,-29746938801,37583746984,-7836808190,-29746938799,-1353618946,-356609871,1710228825⟩))
    (Valid.add (square X ⟨0,1,0,-6972641375,21427198855,-14454557479,-2,12649819806,-38873389569,26223569759,12649819805,-38873389567,26223569759,1193289895,-1768913362,575623468⟩)
    (square X ⟨358143558684,5944141594,5944141593,-12244798977,-12244798985,-12244798980,-23441072615,-13489102173,-13489102173,-13489102173,-13489102173,-13489102173,-13489102173,-30379938870,-30379938851,-30379938883⟩)))))
  have s0 := scalar ⟨14633511023086711865344,-4169204856494881243136,-324838209819229487104,10000000000000000000000,65726675883961655296⟩
    [103695, 127324, 174583] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨14633511022337430913024,-4169204855492824793088,-324838210087964704768,10000000000000000000000,65726675883961655296⟩
    [103695, 127324, 174583] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨-16159705375686027902976,8870262138543683928064,-918159385107846135808,10000000000000000000000,65726675883961655296⟩
    [] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-16159705386462316855296,8870262144044962414592,-918159385664037715968,10000000000000000000000,65726675883961655296⟩
    [] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-16159705379864934612992,8870262140677010751488,-918159385323530616832,10000000000000000000000,65726675883961655296⟩
    [] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-31868889251391528239104,16889767852484518215680,-1728947399397917327360,10000000000000000000000,65726675883961655296⟩
    [] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨4462294357122744844288,9652837067520498204672,-4056565986280388689920,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨4462294357493409644544,9652837067009107689472,-4056565986141076455424,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨4462294357449990733824,9652837067064969527296,-4056565986153328541696,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨4462294357472247808000,9652837067035385004032,-4056565986146092843008,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨4462294357244404826112,9652837067350012329984,-4056565986232007917568,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨4462294357262020902912,9652837067329693024256,-4056565986229402206208,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨-3931315707037399646208,21330311113199715352576,-7237039590466816835584,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨-3931315697956506042368,21330311100454261489664,-7237039586985457483776,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨-3931315713396265451520,21330311122124678365184,-7237039592904627060736,10000000000000000000000,65726675883961655296⟩
    [91880, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
