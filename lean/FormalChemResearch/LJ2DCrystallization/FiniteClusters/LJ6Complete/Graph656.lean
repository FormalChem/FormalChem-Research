module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells656_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude656 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 656) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 656 hm 0 1 0 2 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 656 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 656 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj6_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 656 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 656 3 = false by decide)
        simpa [edge] using l)
  have b4 := big (lj6_global_minimizer_bounds X h 0 5 (by decide))
    (by have l := e4.symm.trans (show bit 656 4 = true by decide)
        simpa [edge] using l)
  have b5 := small (lj6_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e5.symm.trans (show bit 656 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 656 6 = false by decide)
        simpa [edge] using l)
  have b7 := big (lj6_global_minimizer_bounds X h 1 4 (by decide))
    (by have l := e7.symm.trans (show bit 656 7 = true by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 656 8 = false by decide)
        simpa [edge] using l)
  have b9 := big (lj6_global_minimizer_bounds X h 2 3 (by decide))
    (by have l := e9.symm.trans (show bit 656 9 = true by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 656 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 656 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 656 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 656 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 656 14 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans (Equiv.swap 1 2))) = 656 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) = 656
      rw [flip X 1 2,flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans (Equiv.swap 1 2)) pm
    change (sqDist X 0 2) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_3 : 0 ≤ eval X ⟨0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 1 4)) = 656 := by
      change code (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 5) (edge X 4 2) (edge X 4 3) (edge X 4 1) (edge X 4 5) (edge X 2 3) (edge X 2 1) (edge X 2 5) (edge X 3 1) (edge X 3 5) (edge X 1 5) = 656
      rw [flip X 2 4,flip X 3 4,flip X 1 4,flip X 1 2,flip X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 (Equiv.swap 1 4) pm
    change (sqDist X 0 4) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_8 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 1)))) = 656 := by
      change code (edge X 1 5) (edge X 1 2) (edge X 1 3) (edge X 1 0) (edge X 1 4) (edge X 5 2) (edge X 5 3) (edge X 5 0) (edge X 5 4) (edge X 2 3) (edge X 2 0) (edge X 2 4) (edge X 3 0) (edge X 3 4) (edge X 0 4) = 656
      rw [flip X 0 1,flip X 2 5,flip X 3 5,flip X 0 5,flip X 4 5,flip X 0 2,flip X 0 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 1))) pm
    change (sqDist X 1 5) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_10 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 2)))) = 656 := by
      change code (edge X 2 4) (edge X 2 0) (edge X 2 5) (edge X 2 1) (edge X 2 3) (edge X 4 0) (edge X 4 5) (edge X 4 1) (edge X 4 3) (edge X 0 5) (edge X 0 1) (edge X 0 3) (edge X 5 1) (edge X 5 3) (edge X 1 3) = 656
      rw [flip X 0 2,flip X 1 2,flip X 0 4,flip X 1 4,flip X 3 4,flip X 1 5,flip X 3 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 2))) pm
    change (sqDist X 2 4) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_12 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3))))) = 656 := by
      change code (edge X 3 4) (edge X 3 0) (edge X 3 5) (edge X 3 1) (edge X 3 2) (edge X 4 0) (edge X 4 5) (edge X 4 1) (edge X 4 2) (edge X 0 5) (edge X 0 1) (edge X 0 2) (edge X 5 1) (edge X 5 2) (edge X 1 2) = 656
      rw [flip X 0 3,flip X 1 3,flip X 2 3,flip X 0 4,flip X 1 4,flip X 2 4,flip X 1 5,flip X 2 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3)))) pm
    change (sqDist X 3 4) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_13 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 3))))) = 656 := by
      change code (edge X 3 5) (edge X 3 1) (edge X 3 4) (edge X 3 0) (edge X 3 2) (edge X 5 1) (edge X 5 4) (edge X 5 0) (edge X 5 2) (edge X 1 4) (edge X 1 0) (edge X 1 2) (edge X 4 0) (edge X 4 2) (edge X 0 2) = 656
      rw [flip X 1 3,flip X 0 3,flip X 2 3,flip X 1 5,flip X 4 5,flip X 0 5,flip X 2 5,flip X 0 1,flip X 0 4,flip X 2 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 3)))) pm
    change (sqDist X 3 5) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 2 3)) = 656 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 656
      rw [flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 2 3) pm rfl
    change (sqDist X 0 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_5 : 0 ≤ eval X ⟨0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans (Equiv.swap 0 1))) = 656 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) = 656
      rw [flip X 0 1,flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 ((Equiv.swap 4 5).trans (Equiv.swap 0 1)) pm (Six.sym X 0 1)
    change (sqDist X 1 2) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 1)))) = 656 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 2 5) (edge X 2 4) (edge X 5 4) = 656
      rw [flip X 0 1,flip X 2 3,flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 1))) pm (Six.sym X 0 1)
    change (sqDist X 1 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  exact leaf656_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_3 ord0_8 ord0_10 ord0_12 ord0_13 ord1_2 ord1_5 ord1_6

end
end MorseAnd2DLJ.Six.Replay
