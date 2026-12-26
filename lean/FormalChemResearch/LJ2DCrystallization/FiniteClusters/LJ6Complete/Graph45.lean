module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells45_5

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude45 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 45) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 45 hm 0 3 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 45 0 = true by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 45 1 = false by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 45 2 = true by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 45 3 = true by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 45 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 45 5 = true by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 45 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 45 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 45 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 45 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 45 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 45 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 45 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 45 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 45 14 = false by decide)
        simpa [edge] using l)
  have ord2_3 : 0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 3 4)) = 45 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) = 45
      rw [flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 (Equiv.swap 3 4) pm
    change (sqDist X 0 4) ≤ (sqDist X 0 3) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 133292 b9 with b9|b9
  · rcases cut 148941 b10 with b10|b10
    · rcases cut 142553 b13 with b13|b13
      · rcases cut 157303 b14 with b14|b14
        · exact leaf45_5 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · exact leaf45_6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
      · rcases cut 146378 b6 with b6|b6
        · exact leaf45_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · exact leaf45_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
    · rcases cut 124924 b8 with b8|b8
      · rcases cut 152879 b6 with b6|b6
        · rcases cut 151350 b12 with b12|b12
          · exact leaf45_13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf45_14 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
        · rcases cut 126736 b13 with b13|b13
          · exact leaf45_16 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf45_17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
      · rcases cut 116006 b12 with b12|b12
        · rcases cut 130811 b6 with b6|b6
          · rcases cut 126027 b13 with b13|b13
            · exact leaf45_21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · exact leaf45_22 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · rcases cut 420724 b0 with b0|b0
            · exact leaf45_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_25 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · rcases cut 118673 b13 with b13|b13
          · exact leaf45_27 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · rcases cut 142887 b12 with b12|b12
            · exact leaf45_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_30 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  · rcases cut 123214 b7 with b7|b7
    · rcases cut 134813 b8 with b8|b8
      · rcases cut 127381 b12 with b12|b12
        · rcases cut 140206 b13 with b13|b13
          · exact leaf45_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf45_36 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · rcases cut 139308 b10 with b10|b10
          · exact leaf45_38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf45_39 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
      · rcases cut 114456 b12 with b12|b12
        · rcases cut 119866 b14 with b14|b14
          · exact leaf45_42 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · exact leaf45_43 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · rcases cut 114896 b14 with b14|b14
          · rcases cut 131451 b10 with b10|b10
            · exact leaf45_46 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_47 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · rcases cut 138331 b12 with b12|b12
            · exact leaf45_49 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_50 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
    · rcases cut 324232 b2 with b2|b2
      · rcases cut 400841 b0 with b0|b0
        · exact leaf45_53 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · rcases cut 122590 b12 with b12|b12
          · exact leaf45_55 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf45_56 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
      · rcases cut 116600 b13 with b13|b13
        · rcases cut 385095 b0 with b0|b0
          · rcases cut 114936 b14 with b14|b14
            · exact leaf45_60 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · rcases cut 108823 b12 with b12|b12
              · exact leaf45_62 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
              · exact leaf45_63 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · rcases cut 131177 b8 with b8|b8
            · rcases cut 119380 b14 with b14|b14
              · exact leaf45_66 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
              · exact leaf45_67 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · rcases cut 117559 b12 with b12|b12
              · exact leaf45_69 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
              · exact leaf45_70 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · rcases cut 116420 b14 with b14|b14
          · rcases cut 119974 b10 with b10|b10
            · exact leaf45_73 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_74 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · rcases cut 139559 b13 with b13|b13
            · rcases cut 351812 b0 with b0|b0
              · exact leaf45_77 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
              · exact leaf45_78 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
            · exact leaf45_79 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14

end
end MorseAnd2DLJ.Six.Replay
