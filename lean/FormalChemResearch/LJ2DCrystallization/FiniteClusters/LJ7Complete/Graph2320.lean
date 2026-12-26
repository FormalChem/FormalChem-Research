module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2320_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude2320 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 2320) : False := by
  obtain ⟨X,h,p,l0,l1,_,_,_⟩ := choose Y hy 2320 hm 0 1 0 2 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w4 : -1/10 ≤ ljPair (sqDist X 0 5) := by
    have l := e4.symm.trans (show bit 2320 4 = true by decide)
    simpa [edge] using l
  have w8 : -1/10 ≤ ljPair (sqDist X 1 4) := by
    have l := e8.symm.trans (show bit 2320 8 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 2320 11 = true by decide)
    simpa [edge] using l
  have b0 := small (lj7_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 2320 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj7_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 2320 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj7_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 2320 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj7_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 2320 3 = false by decide)
        simpa [edge] using l)
  have b4 := big ⟨(lj7_global_minimizer_bounds X h 0 5 (by decide)).1,
    diameter_bound X h 0 5 (by decide)⟩ w4
  have b5 := small (lj7_global_minimizer_bounds X h 0 6 (by decide)).1
    (by have l := e5.symm.trans (show bit 2320 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj7_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e6.symm.trans (show bit 2320 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj7_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e7.symm.trans (show bit 2320 7 = false by decide)
        simpa [edge] using l)
  have b8 := big ⟨(lj7_global_minimizer_bounds X h 1 4 (by decide)).1,
    diameter_bound X h 1 4 (by decide)⟩ w8
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 2320 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj7_global_minimizer_bounds X h 1 6 (by decide)).1
    (by have l := e10.symm.trans (show bit 2320 10 = false by decide)
        simpa [edge] using l)
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 2320 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj7_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 2320 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 2320 14 = false by decide)
        simpa [edge] using l)
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 2320 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 2320 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 2320 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 2320 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 2320 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 2320 20 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))) = 2320 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 2320
      rw [symmetry X 1 2,symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 0 2 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_3 : 0 ≤ eval X ⟨0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 4).trans (Equiv.refl (Fin 7)))) = 2320 := by
      change code (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 4 2) (edge X 4 3) (edge X 4 1) (edge X 4 5) (edge X 4 6) (edge X 2 3) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 3 1) (edge X 3 5) (edge X 3 6) (edge X 1 5) (edge X 1 6) (edge X 5 6) = 2320
      rw [symmetry X 2 4,symmetry X 3 4,symmetry X 1 4,symmetry X 1 2,symmetry X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 4).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 0 4 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_9 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))) = 2320 := by
      change code (edge X 1 5) (edge X 1 2) (edge X 1 3) (edge X 1 0) (edge X 1 4) (edge X 1 6) (edge X 5 2) (edge X 5 3) (edge X 5 0) (edge X 5 4) (edge X 5 6) (edge X 2 3) (edge X 2 0) (edge X 2 4) (edge X 2 6) (edge X 3 0) (edge X 3 4) (edge X 3 6) (edge X 0 4) (edge X 0 6) (edge X 4 6) = 2320
      rw [symmetry X 0 1,symmetry X 2 5,symmetry X 3 5,symmetry X 0 5,symmetry X 4 5,symmetry X 0 2,symmetry X 0 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) pm
    change sqDist X 1 5 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_12 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))) = 2320 := by
      change code (edge X 2 4) (edge X 2 0) (edge X 2 5) (edge X 2 1) (edge X 2 3) (edge X 2 6) (edge X 4 0) (edge X 4 5) (edge X 4 1) (edge X 4 3) (edge X 4 6) (edge X 0 5) (edge X 0 1) (edge X 0 3) (edge X 0 6) (edge X 5 1) (edge X 5 3) (edge X 5 6) (edge X 1 3) (edge X 1 6) (edge X 3 6) = 2320
      rw [symmetry X 0 2,symmetry X 1 2,symmetry X 0 4,symmetry X 1 4,symmetry X 3 4,symmetry X 1 5,symmetry X 3 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 5).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))) pm
    change sqDist X 2 4 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_13 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))))) = 2320 := by
      change code (edge X 2 5) (edge X 2 1) (edge X 2 4) (edge X 2 0) (edge X 2 3) (edge X 2 6) (edge X 5 1) (edge X 5 4) (edge X 5 0) (edge X 5 3) (edge X 5 6) (edge X 1 4) (edge X 1 0) (edge X 1 3) (edge X 1 6) (edge X 4 0) (edge X 4 3) (edge X 4 6) (edge X 0 3) (edge X 0 6) (edge X 3 6) = 2320
      rw [symmetry X 1 2,symmetry X 0 2,symmetry X 1 5,symmetry X 4 5,symmetry X 0 5,symmetry X 3 5,symmetry X 0 1,symmetry X 0 4,symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))))) pm
    change sqDist X 2 5 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_15 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7))))))) = 2320 := by
      change code (edge X 3 4) (edge X 3 0) (edge X 3 5) (edge X 3 1) (edge X 3 2) (edge X 3 6) (edge X 4 0) (edge X 4 5) (edge X 4 1) (edge X 4 2) (edge X 4 6) (edge X 0 5) (edge X 0 1) (edge X 0 2) (edge X 0 6) (edge X 5 1) (edge X 5 2) (edge X 5 6) (edge X 1 2) (edge X 1 6) (edge X 2 6) = 2320
      rw [symmetry X 0 3,symmetry X 1 3,symmetry X 2 3,symmetry X 0 4,symmetry X 1 4,symmetry X 2 4,symmetry X 1 5,symmetry X 2 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 3 4 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_16 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7))))))) = 2320 := by
      change code (edge X 3 5) (edge X 3 1) (edge X 3 4) (edge X 3 0) (edge X 3 2) (edge X 3 6) (edge X 5 1) (edge X 5 4) (edge X 5 0) (edge X 5 2) (edge X 5 6) (edge X 1 4) (edge X 1 0) (edge X 1 2) (edge X 1 6) (edge X 4 0) (edge X 4 2) (edge X 4 6) (edge X 0 2) (edge X 0 6) (edge X 2 6) = 2320
      rw [symmetry X 1 3,symmetry X 0 3,symmetry X 2 3,symmetry X 1 5,symmetry X 4 5,symmetry X 0 5,symmetry X 2 5,symmetry X 0 1,symmetry X 0 4,symmetry X 2 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 3 5 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_18 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 5).trans ((Equiv.swap 0 4).trans (Equiv.refl (Fin 7))))) = 2320 := by
      change code (edge X 4 5) (edge X 4 2) (edge X 4 3) (edge X 4 0) (edge X 4 1) (edge X 4 6) (edge X 5 2) (edge X 5 3) (edge X 5 0) (edge X 5 1) (edge X 5 6) (edge X 2 3) (edge X 2 0) (edge X 2 1) (edge X 2 6) (edge X 3 0) (edge X 3 1) (edge X 3 6) (edge X 0 1) (edge X 0 6) (edge X 1 6) = 2320
      rw [symmetry X 2 4,symmetry X 3 4,symmetry X 0 4,symmetry X 1 4,symmetry X 2 5,symmetry X 3 5,symmetry X 0 5,symmetry X 1 5,symmetry X 0 2,symmetry X 1 2,symmetry X 0 3,symmetry X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 5).trans ((Equiv.swap 0 4).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 4 5 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))) = 2320 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 2320
      rw [symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))) pm rfl
    change sqDist X 0 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) = 2320 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 2320
      rw [symmetry X 0 1,symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 4 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) pm (sym X 0 1)
    change sqDist X 1 2 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_7 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))) = 2320 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 2320
      rw [symmetry X 0 1,symmetry X 2 3,symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) pm (sym X 0 1)
    change sqDist X 1 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  exact leaf2320_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_13 ord0_15 ord0_16 ord0_18 ord0_3 ord0_9 ord1_2 ord1_6 ord1_7

end
end MorseAnd2DLJ.Seven.Replay
