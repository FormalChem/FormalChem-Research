module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells1_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells1_1

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude1 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 1) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3,_⟩ := choose Y hy 1 hm 0 2 0 3 0 4 0 5 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w0 : -1/10 ≤ ljPair (sqDist X 0 1) := by
    have l := e0.symm.trans (show bit 1 0 = true by decide)
    simpa [edge] using l
  have b0 := big ⟨(lj7_global_minimizer_bounds X h 0 1 (by decide)).1,
    diameter_bound X h 0 1 (by decide)⟩ w0
  have b1 := small (lj7_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 1 1 = false by decide)
        simpa [edge] using l)
  have b2 := small (lj7_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 1 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj7_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 1 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj7_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 1 4 = false by decide)
        simpa [edge] using l)
  have b5 := small (lj7_global_minimizer_bounds X h 0 6 (by decide)).1
    (by have l := e5.symm.trans (show bit 1 5 = false by decide)
        simpa [edge] using l)
  have b6 := small (lj7_global_minimizer_bounds X h 1 2 (by decide)).1
    (by have l := e6.symm.trans (show bit 1 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj7_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e7.symm.trans (show bit 1 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj7_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e8.symm.trans (show bit 1 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 1 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj7_global_minimizer_bounds X h 1 6 (by decide)).1
    (by have l := e10.symm.trans (show bit 1 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj7_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e11.symm.trans (show bit 1 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 1 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj7_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 1 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 1 14 = false by decide)
        simpa [edge] using l)
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 1 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 1 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 1 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 1 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 1 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 1 20 = false by decide)
        simpa [edge] using l)
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))) = 1 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 1
      rw [symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 0 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_3 : 0 ≤ eval X ⟨0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.refl (Fin 7))))) = 1 := by
      change code (edge X 0 1) (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 4 2) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 1
      rw [symmetry X 2 4,symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 0 4 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_4 : 0 ≤ eval X ⟨0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.refl (Fin 7)))))) = 1 := by
      change code (edge X 0 1) (edge X 0 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 1 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 5 2) (edge X 5 3) (edge X 5 4) (edge X 5 6) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 3 4) (edge X 3 6) (edge X 4 6) = 1
      rw [symmetry X 2 5,symmetry X 3 5,symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.refl (Fin 7))))) pm
    change sqDist X 0 5 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_5 : 0 ≤ eval X ⟨0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans (Equiv.refl (Fin 7))))))) = 1 := by
      change code (edge X 0 1) (edge X 0 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 1 6) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 6 2) (edge X 6 3) (edge X 6 4) (edge X 6 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 1
      rw [symmetry X 2 6,symmetry X 3 6,symmetry X 4 6,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 0 6 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) = 1 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 1
      rw [symmetry X 0 1,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 1 2 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_7 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) = 1 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 1
      rw [symmetry X 0 1,symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 1 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_8 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))) = 1 := by
      change code (edge X 1 0) (edge X 1 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 4 2) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 1
      rw [symmetry X 0 1,symmetry X 2 4,symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) pm
    change sqDist X 1 4 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_9 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))))) = 1 := by
      change code (edge X 1 0) (edge X 1 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 0 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 5 2) (edge X 5 3) (edge X 5 4) (edge X 5 6) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 3 4) (edge X 3 6) (edge X 4 6) = 1
      rw [symmetry X 0 1,symmetry X 2 5,symmetry X 3 5,symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 1 5 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_10 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))))) = 1 := by
      change code (edge X 1 0) (edge X 1 6) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 0 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 6 2) (edge X 6 3) (edge X 6 4) (edge X 6 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 1
      rw [symmetry X 0 1,symmetry X 2 6,symmetry X 3 6,symmetry X 4 6,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))))) pm
    change sqDist X 1 6 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord2_3 : 0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 1
      rw [symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))) pm rfl
    change sqDist X 0 4 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord2_4 : 0 ≤ eval X ⟨0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.refl (Fin 7))))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 5) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 2 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 5 3) (edge X 5 4) (edge X 5 6) (edge X 3 4) (edge X 3 6) (edge X 4 6) = 1
      rw [symmetry X 3 5,symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.refl (Fin 7)))) pm rfl
    change sqDist X 0 5 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord2_5 : 0 ≤ eval X ⟨0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans (Equiv.refl (Fin 7)))))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 2 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 6 3) (edge X 6 4) (edge X 6 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 1
      rw [symmetry X 3 6,symmetry X 4 6,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans (Equiv.refl (Fin 7))))) pm rfl
    change sqDist X 0 6 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 1
      rw [symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7))) pm rfl rfl
    change sqDist X 0 5 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  have ord3_5 : 0 ≤ eval X ⟨0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7))))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) = 1
      rw [symmetry X 4 6,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7)))) pm rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  have ord4_5 : 0 ≤ eval X ⟨0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7)))) = 1 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) = 1
      rw [symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l3 ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7))) pm rfl rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 5 at t
    norm_num [eval]
    linarith only [t]
  rcases cut 143417 b16 with b16|b16
  · rcases cut 140628 b15 with b15|b15
    · exact leaf1_7 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord1_10 ord1_2 ord1_3 ord1_4 ord1_5 ord1_6 ord1_7 ord1_8 ord1_9 ord2_3 ord2_4 ord2_5 ord3_4 ord3_5 ord4_5
    · exact leaf1_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord1_10 ord1_2 ord1_3 ord1_4 ord1_5 ord1_6 ord1_7 ord1_8 ord1_9 ord2_3 ord2_4 ord2_5 ord3_4 ord3_5 ord4_5
  · rcases cut 143848 b12 with b12|b12
    · exact leaf1_3 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord1_10 ord1_2 ord1_3 ord1_4 ord1_5 ord1_6 ord1_7 ord1_8 ord1_9 ord2_3 ord2_4 ord2_5 ord3_4 ord3_5 ord4_5
    · exact leaf1_4 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord1_10 ord1_2 ord1_3 ord1_4 ord1_5 ord1_6 ord1_7 ord1_8 ord1_9 ord2_3 ord2_4 ord2_5 ord3_4 ord3_5 ord4_5

end
end MorseAnd2DLJ.Seven.Replay
