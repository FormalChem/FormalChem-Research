module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells121_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells121_1

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude121 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 121) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 121 hm 0 2 0 4 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 121 0 = true by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 121 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 121 2 = false by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 121 3 = true by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 121 4 = true by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 121 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 121 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 121 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 121 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 121 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 121 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 121 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 121 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 121 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 121 14 = false by decide)
        simpa [edge] using l)
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 2 3)) = 121 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 121
      rw [flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 (Equiv.swap 2 3) pm
    change (sqDist X 0 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_7 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 1)))) = 121 := by
      change code (edge X 1 0) (edge X 1 4) (edge X 1 5) (edge X 1 2) (edge X 1 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 0 3) (edge X 4 5) (edge X 4 2) (edge X 4 3) (edge X 5 2) (edge X 5 3) (edge X 2 3) = 121
      rw [flip X 0 1,flip X 2 4,flip X 3 4,flip X 2 5,flip X 3 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 1))) pm
    change (sqDist X 1 4) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_8 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 1))))) = 121 := by
      change code (edge X 1 0) (edge X 1 5) (edge X 1 4) (edge X 1 2) (edge X 1 3) (edge X 0 5) (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 5 4) (edge X 5 2) (edge X 5 3) (edge X 4 2) (edge X 4 3) (edge X 2 3) = 121
      rw [flip X 0 1,flip X 4 5,flip X 2 5,flip X 3 5,flip X 2 4,flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 1)))) pm
    change (sqDist X 1 5) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 4 5)) = 121 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) = 121
      rw [flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 4 5) pm rfl
    change (sqDist X 0 5) ≤ (sqDist X 0 4) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 122028 b12 with b12|b12
  · rcases cut 142347 b10 with b10|b10
    · rcases cut 152584 b11 with b11|b11
      · exact leaf121_4 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord3_4
      · exact leaf121_5 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
    · rcases cut 126419 b13 with b13|b13
      · exact leaf121_7 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
      · exact leaf121_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_7 ord1_8 ord3_4
  · rcases cut 124967 b11 with b11|b11
    · rcases cut 132133 b10 with b10|b10
      · exact leaf121_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_7 ord1_8 ord3_4
      · exact leaf121_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_7 ord1_8 ord3_4
    · rcases cut 156289 b12 with b12|b12
      · exact leaf121_14 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_7 ord1_8 ord3_4
      · exact leaf121_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_7 ord1_8 ord3_4

end
end MorseAnd2DLJ.Six.Replay
