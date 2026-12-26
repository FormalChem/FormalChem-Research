module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells44_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells44_1

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude44 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 44) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 44 hm 0 1 0 3 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 44 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 44 1 = false by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 44 2 = true by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 44 3 = true by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 44 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 44 5 = true by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 44 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 44 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 44 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 44 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 44 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 44 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 44 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 44 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 44 14 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 1 2)) = 44 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 44
      rw [flip X 1 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 (Equiv.swap 1 2) pm
    change (sqDist X 0 2) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord2_3 : 0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 3 4)) = 44 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) = 44
      rw [flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 3 4) pm rfl
    change (sqDist X 0 4) ≤ (sqDist X 0 3) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 148738 b6 with b6|b6
  · rcases cut 150505 b1 with b1|b1
    · rcases cut 118656 b13 with b13|b13
      · rcases cut 114547 b14 with b14|b14
        · exact leaf44_5 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · exact leaf44_6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
      · rcases cut 117966 b10 with b10|b10
        · rcases cut 126752 b14 with b14|b14
          · exact leaf44_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
          · exact leaf44_10 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · exact leaf44_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
    · rcases cut 171693 b7 with b7|b7
      · exact leaf44_13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
      · rcases cut 325493 b2 with b2|b2
        · exact leaf44_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
        · exact leaf44_16 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
  · rcases cut 147650 b1 with b1|b1
    · rcases cut 121087 b7 with b7|b7
      · rcases cut 118049 b14 with b14|b14
        · exact leaf44_20 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord2_3
        · exact leaf44_21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
      · exact leaf44_22 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
    · rcases cut 172578 b10 with b10|b10
      · exact leaf44_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3
      · exact leaf44_25 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord2_3

end
end MorseAnd2DLJ.Six.Replay
