module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells106_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells106_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells106_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells106_3

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude106 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 106) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 106 hm 0 2 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 106 0 = false by decide)
        simpa [edge] using l)
  have b1 := big (lj6_global_minimizer_bounds X h 0 2 (by decide))
    (by have l := e1.symm.trans (show bit 106 1 = true by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 106 2 = false by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 106 3 = true by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 106 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 106 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 106 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 106 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 106 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 106 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 106 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 106 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 106 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 106 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 106 14 = false by decide)
        simpa [edge] using l)
  have ord1_5 : 0 ≤ eval X ⟨0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans (Equiv.swap 0 1))) = 106 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) = 106
      rw [flip X 0 1,flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans (Equiv.swap 0 1)) pm
    change (sqDist X 1 2) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 143306 b2 with b2|b2
  · rcases cut 143933 b7 with b7|b7
    · rcases cut 121663 b11 with b11|b11
      · rcases cut 116150 b9 with b9|b9
        · rcases cut 198918 b0 with b0|b0
          · exact leaf106_6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · rcases cut 110831 b4 with b4|b4
            · exact leaf106_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
            · exact leaf106_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
        · rcases cut 176753 b0 with b0|b0
          · exact leaf106_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · exact leaf106_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
      · rcases cut 202153 b0 with b0|b0
        · exact leaf106_14 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
        · rcases cut 193277 b12 with b12|b12
          · exact leaf106_16 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · exact leaf106_17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
    · rcases cut 143859 b0 with b0|b0
      · rcases cut 185124 b12 with b12|b12
        · exact leaf106_20 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
        · exact leaf106_21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
      · rcases cut 163986 b12 with b12|b12
        · exact leaf106_23 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
        · exact leaf106_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
  · rcases cut 153939 b12 with b12|b12
    · rcases cut 134618 b11 with b11|b11
      · exact leaf106_27 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
      · exact leaf106_28 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
    · rcases cut 126773 b7 with b7|b7
      · rcases cut 129347 b0 with b0|b0
        · rcases cut 108315 b11 with b11|b11
          · rcases cut 110232 b10 with b10|b10
            · rcases cut 109265 b9 with b9|b9
              · exact leaf106_34 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
              · exact leaf106_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · exact leaf106_36 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · rcases cut 359449 b1 with b1|b1
            · exact leaf106_38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
            · rcases cut 119711 b11 with b11|b11
              · exact leaf106_40 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
              · exact leaf106_41 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
        · rcases cut 325567 b1 with b1|b1
          · exact leaf106_43 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · rcases cut 111936 b11 with b11|b11
            · exact leaf106_45 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
            · exact leaf106_46 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
      · rcases cut 318214 b1 with b1|b1
        · exact leaf106_48 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
        · rcases cut 110998 b11 with b11|b11
          · exact leaf106_50 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
          · rcases cut 322565 b5 with b5|b5
            · exact leaf106_52 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5
            · exact leaf106_53 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5

end
end MorseAnd2DLJ.Six.Replay
