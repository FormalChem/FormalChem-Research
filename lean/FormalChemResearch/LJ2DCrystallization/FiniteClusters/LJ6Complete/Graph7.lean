module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells7_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells7_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells7_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells7_3

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude7 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 7) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 7 hm 0 1 0 2 0 4 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 7 0 = true by decide)
        simpa [edge] using l)
  have b1 := big (lj6_global_minimizer_bounds X h 0 2 (by decide))
    (by have l := e1.symm.trans (show bit 7 1 = true by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 7 2 = true by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 7 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 7 4 = false by decide)
        simpa [edge] using l)
  have b5 := small (lj6_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e5.symm.trans (show bit 7 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 7 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 7 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 7 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 7 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 7 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 7 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 7 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 7 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 7 14 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 1 2)) = 7 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 7
      rw [flip X 1 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 (Equiv.swap 1 2) pm
    change (sqDist X 0 2) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_2 : 0 ≤ eval X ⟨0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.swap 1 3))) = 7 := by
      change code (edge X 0 3) (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 3 1) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 7
      rw [flip X 1 3,flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 2 3).trans (Equiv.swap 1 3)) pm
    change (sqDist X 0 3) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 2 3)) = 7 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 7
      rw [flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 2 3) pm rfl
    change (sqDist X 0 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 4 5)) = 7 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) = 7
      rw [flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l2 (Equiv.swap 4 5) pm rfl rfl
    change (sqDist X 0 5) ≤ (sqDist X 0 4) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 141430 b8 with b8|b8
  · rcases cut 136942 b13 with b13|b13
    · rcases cut 149662 b12 with b12|b12
      · rcases cut 136282 b6 with b6|b6
        · exact leaf7_5 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
        · exact leaf7_6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
      · rcases cut 147087 b9 with b9|b9
        · exact leaf7_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
        · exact leaf7_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
    · rcases cut 129038 b6 with b6|b6
      · rcases cut 135464 b5 with b5|b5
        · exact leaf7_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
        · exact leaf7_13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
      · rcases cut 143738 b11 with b11|b11
        · exact leaf7_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
        · rcases cut 361634 b0 with b0|b0
          · exact leaf7_17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
          · exact leaf7_18 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
  · rcases cut 360563 b0 with b0|b0
    · exact leaf7_20 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
    · rcases cut 132539 b7 with b7|b7
      · rcases cut 137033 b10 with b10|b10
        · rcases cut 136199 b9 with b9|b9
          · exact leaf7_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
          · exact leaf7_25 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
        · rcases cut 136624 b12 with b12|b12
          · exact leaf7_27 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
          · rcases cut 152027 b6 with b6|b6
            · exact leaf7_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
            · exact leaf7_30 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2
      · rcases cut 124648 b10 with b10|b10
        · rcases cut 136054 b12 with b12|b12
          · rcases cut 143044 b13 with b13|b13
            · exact leaf7_34 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · exact leaf7_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord1_2
          · rcases cut 135564 b9 with b9|b9
            · exact leaf7_37 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_2 ord1_2
            · exact leaf7_38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord1_2 ord3_4
        · rcases cut 127860 b13 with b13|b13
          · rcases cut 141544 b12 with b12|b12
            · exact leaf7_41 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · exact leaf7_42 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
          · rcases cut 127445 b9 with b9|b9
            · exact leaf7_44 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_2 ord1_2 ord3_4
            · rcases cut 107431 b11 with b11|b11
              · exact leaf7_46 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord1_2 ord3_4
              · exact leaf7_47 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord1_2

end
end MorseAnd2DLJ.Six.Replay
