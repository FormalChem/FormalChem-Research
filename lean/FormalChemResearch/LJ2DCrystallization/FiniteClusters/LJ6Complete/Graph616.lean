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


theorem exclude616 (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X)
    (hm : mask X = 616) : False := by
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X hm
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 616 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 616 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 616 2 = false by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 616 3 = true by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 616 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 616 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 616 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 616 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 616 8 = false by decide)
        simpa [edge] using l)
  have b9 := big (lj6_global_minimizer_bounds X h 2 3 (by decide))
    (by have l := e9.symm.trans (show bit 616 9 = true by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 616 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 616 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 616 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 616 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 616 14 = false by decide)
        simpa [edge] using l)
  have hg := (Valid.add (Valid.add (Valid.add (tensor_ok X (-3498814153) (-3498814126) (-3498814192) (-315358931) (-91360304) (-1837346164) (-1837346136) (-3498814173) 1470705993 (-1837346118) (-3498814150) 1470706021 (-3498814170) 1470706084 (-91360305))
    (Valid.add (tensor_ok X 4071844488 4071844429 4071844387 (-33) 1126771642 8 11 (-4071844409) 8 1 (-4071844438) (-41) (-4071844469) (-42) (-1126771644))
    (tensor_ok X (-1483507437) (-1483507455) (-1483507453) (-9641001106) (-5321983) (-1613552258) (-1613552277) (-1483507359) (-9763657680) (-1613552270) (-1483507364) (-9763657655) (-1483507375) (-9763657651) (-5321960))))
    (Valid.add (tensor_ok X (-7203627548) (-7203627567) (-7203627593) 21363110806 17643255585 19206283213 19206283233 (-7203627529) (-8022976425) 19206283237 (-7203627538) (-8022976411) (-7203627558) (-8022976394) 17643255591)
    (Valid.add (square X ⟨442805081,-5380905221,-5380905291,-5380905306,6923224668,-2023318274,11569375335,11569375345,-5380905291,-17292351447,11569375370,-5380905246,-17292351373,-5380905222,-17292351336,-2023318346⟩)
    (square X ⟨-349902803,-20089756288,-20089756713,-20089757170,19116066472,-2806584399,8939604577,8939604660,-20089755766,21250830917,8939604741,-20089756156,21250830667,-20089756566,21250830447,-2806584429⟩))))
    (Valid.add (Valid.add (square X ⟨4,30391063074,-30424197265,33134012,-129,-35,6765436,-6212188107,30391063491,20442382529,6205422498,-30424196871,-20464670263,33134376,22287274,78⟩)
    (Valid.add (square X ⟨2,-17584548275,-17527158396,35111707075,235,111,7169310886,-3578796206,-17584549034,-11828150179,-3590514414,-17527159179,-11789547217,35111706331,23617698209,-94⟩)
    (square X ⟨8,-27911789060,-27911788621,-27911788117,-205,-6986638338,-22,-121,27911788544,-536,-192,27911788987,-227,27911789540,111,6986638486⟩)))
    (Valid.add (square X ⟨-474,4924952713,4924952734,4924952739,29,-59025914432,378,375,-4924952101,256,365,-4924952094,252,-4924952097,264,59025906952⟩)
    (Valid.add (square X ⟨7441738705,-5915159290,-5915159299,-5915159354,515246988,58412952655,-4966104977,-4966104938,-5915159999,-4065464311,-4966104934,-5915159990,-4065464291,-5915160055,-4065464332,58412960278⟩)
    (square X ⟨434430862262,-9965680627,-9965680605,-9965680605,-18381401282,-33918110359,-22056821923,-22056821914,-9965680602,-4654095531,-22056821905,-9965680604,-4654095528,-9965680628,-4654095540,-33918110363⟩)))))
  have s0 := scalar ⟨5250258495141988794368,8737543061791844597760,-3809615454750508580864,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p0 b0 (by decide +kernel)
  have s1 := scalar ⟨5250258508410564640768,8737543043517549379584,-3809615449795589570560,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p1 b1 (by decide +kernel)
  have s2 := scalar ⟨5250258508449044234240,8737543043464545959936,-3809615449781215690752,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p2 b2 (by decide +kernel)
  have s3 := scalar ⟨-29955881053521356783616,15970473604872558084096,-1635867869851411546112,10000000000000000000000,-735348146068095872⟩
    [] c.p3 b3 (by decide +kernel)
  have s4 := scalar ⟨-8938583865301361754112,28600587750783636733952,-9231517331222083665920,10000000000000000000000,-735348146068095872⟩
    [91880, 103695, 127324, 174583] c.p4 b4 (by decide +kernel)
  have s5 := scalar ⟨-36349202464164716478464,19234251276787361251328,-1965842401922871984128,10000000000000000000000,-735348146068095872⟩
    [] c.p5 b5 (by decide +kernel)
  have s6 := scalar ⟨-36349202447576281907200,19234251268318990172160,-1965842401066701553664,10000000000000000000000,-735348146068095872⟩
    [] c.p6 b6 (by decide +kernel)
  have s7 := scalar ⟨5250258510427695611904,8737543040739429056512,-3809615449042326126592,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p7 b7 (by decide +kernel)
  have s8 := scalar ⟨8605533966415207333888,4134459448665148227584,-2562517033117359276032,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p8 b8 (by decide +kernel)
  have s9 := scalar ⟨-36349202432268003442688,19234251260504150376448,-1965842400276606615552,10000000000000000000000,-735348146068095872⟩
    [] c.p9 b9 (by decide +kernel)
  have s10 := scalar ⟨5250258508868651843584,8737543042886635880448,-3809615449624518590464,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p10 b10 (by decide +kernel)
  have s11 := scalar ⟨8605533968113181130752,4134459446345467428864,-2562517032489541173248,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p11 b11 (by decide +kernel)
  have s12 := scalar ⟨5250258493489930043392,8737543064067158048768,-3809615455367441416192,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p12 b12 (by decide +kernel)
  have s13 := scalar ⟨8605533960141967196160,4134459457235171934208,-2562517035436720259072,10000000000000000000000,-735348146068095872⟩
    [103695, 127324, 174583] c.p13 b13 (by decide +kernel)
  have s14 := scalar ⟨-8938583866539182653440,28600587752540232220672,-9231517331703105323008,10000000000000000000000,-735348146068095872⟩
    [91880, 103695, 127324, 174583] c.p14 b14 (by decide +kernel)
  exact finish c hg s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 (by decide +kernel)

end
end MorseAnd2DLJ.Six.Replay
