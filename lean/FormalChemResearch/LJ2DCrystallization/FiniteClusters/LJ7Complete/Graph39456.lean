module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells393283_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude39456 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 39456) : False := by
  have p0 : mask (Y ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))))) = 393283 := by
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask Y hm
    change code (edge Y 2 3) (edge Y 2 4) (edge Y 2 0) (edge Y 2 1) (edge Y 2 5) (edge Y 2 6) (edge Y 3 4) (edge Y 3 0) (edge Y 3 1) (edge Y 3 5) (edge Y 3 6) (edge Y 4 0) (edge Y 4 1) (edge Y 4 5) (edge Y 4 6) (edge Y 0 1) (edge Y 0 5) (edge Y 0 6) (edge Y 1 5) (edge Y 1 6) (edge Y 5 6) = 393283
    rw [symmetry Y 0 2,symmetry Y 1 2,symmetry Y 0 3,symmetry Y 1 3,symmetry Y 0 4,symmetry Y 1 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
    decide
  have h0 := permute Y hy ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))))
  obtain ⟨X,h,p,l0,l1,l2,l3,_⟩ := choose _ h0 393283 p0 0 1 0 2 0 3 0 4 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w0 : -1/10 ≤ ljPair (sqDist X 0 1) := by
    have l := e0.symm.trans (show bit 393283 0 = true by decide)
    simpa [edge] using l
  have w1 : -1/10 ≤ ljPair (sqDist X 0 2) := by
    have l := e1.symm.trans (show bit 393283 1 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 393283 6 = true by decide)
    simpa [edge] using l
  have w17 : -1/10 ≤ ljPair (sqDist X 3 6) := by
    have l := e17.symm.trans (show bit 393283 17 = true by decide)
    simpa [edge] using l
  have w18 : -1/10 ≤ ljPair (sqDist X 4 5) := by
    have l := e18.symm.trans (show bit 393283 18 = true by decide)
    simpa [edge] using l
  have b0 := big ⟨(lj7_global_minimizer_bounds X h 0 1 (by decide)).1,
    diameter_bound X h 0 1 (by decide)⟩ w0
  have b1 := big ⟨(lj7_global_minimizer_bounds X h 0 2 (by decide)).1,
    diameter_bound X h 0 2 (by decide)⟩ w1
  have b2 := small (lj7_global_minimizer_bounds X h 0 3 (by decide)).1
    (by have l := e2.symm.trans (show bit 393283 2 = false by decide)
        simpa [edge] using l)
  have b3 := small (lj7_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 393283 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj7_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 393283 4 = false by decide)
        simpa [edge] using l)
  have b5 := small (lj7_global_minimizer_bounds X h 0 6 (by decide)).1
    (by have l := e5.symm.trans (show bit 393283 5 = false by decide)
        simpa [edge] using l)
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := small (lj7_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e7.symm.trans (show bit 393283 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj7_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e8.symm.trans (show bit 393283 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 393283 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj7_global_minimizer_bounds X h 1 6 (by decide)).1
    (by have l := e10.symm.trans (show bit 393283 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj7_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e11.symm.trans (show bit 393283 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 393283 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj7_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 393283 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 393283 14 = false by decide)
        simpa [edge] using l)
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 393283 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 393283 16 = false by decide)
        simpa [edge] using l)
  have b17 := big ⟨(lj7_global_minimizer_bounds X h 3 6 (by decide)).1,
    diameter_bound X h 3 6 (by decide)⟩ w17
  have b18 := big ⟨(lj7_global_minimizer_bounds X h 4 5 (by decide)).1,
    diameter_bound X h 4 5 (by decide)⟩ w18
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 393283 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 393283 20 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))) = 393283 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 393283
      rw [symmetry X 1 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 0 2 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_6 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 2).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) = 393283 := by
      change code (edge X 1 2) (edge X 1 0) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 2 0) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 393283
      rw [symmetry X 0 1,symmetry X 0 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 2).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 1 2 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) = 393283 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 393283
      rw [symmetry X 0 1,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))) pm (sym X 0 1)
    change sqDist X 1 2 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord2_3 : 0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))))) = 393283 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) = 393283
      rw [symmetry X 3 4,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))) pm rfl rfl
    change sqDist X 0 4 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord2_4 : 0 ≤ eval X ⟨0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.refl (Fin 7)))))) = 393283 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 5) (edge X 0 3) (edge X 0 6) (edge X 0 4) (edge X 1 2) (edge X 1 5) (edge X 1 3) (edge X 1 6) (edge X 1 4) (edge X 2 5) (edge X 2 3) (edge X 2 6) (edge X 2 4) (edge X 5 3) (edge X 5 6) (edge X 5 4) (edge X 3 6) (edge X 3 4) (edge X 6 4) = 393283
      rw [symmetry X 3 5,symmetry X 4 5,symmetry X 4 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.refl (Fin 7))))) pm rfl rfl
    change sqDist X 0 5 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord2_5 : 0 ≤ eval X ⟨0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 6).trans (Equiv.refl (Fin 7)))) = 393283 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 0 3) (edge X 1 2) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 1 3) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 2 3) (edge X 6 4) (edge X 6 5) (edge X 6 3) (edge X 4 5) (edge X 4 3) (edge X 5 3) = 393283
      rw [symmetry X 4 6,symmetry X 5 6,symmetry X 3 6,symmetry X 3 4,symmetry X 3 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 3 6).trans (Equiv.refl (Fin 7))) pm rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))) = 393283 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 393283
      rw [symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l3 ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7))) pm rfl rfl rfl
    change sqDist X 0 5 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  exact leaf393283_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_6 ord1_6 ord2_3 ord2_4 ord2_5 ord3_4

end
end MorseAnd2DLJ.Seven.Replay
