module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells42076_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude39536 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 39536) : False := by
  have p0 : mask (Y ∘ ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))) = 42076 := by
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask Y hm
    change code (edge Y 2 0) (edge Y 2 5) (edge Y 2 3) (edge Y 2 4) (edge Y 2 1) (edge Y 2 6) (edge Y 0 5) (edge Y 0 3) (edge Y 0 4) (edge Y 0 1) (edge Y 0 6) (edge Y 5 3) (edge Y 5 4) (edge Y 5 1) (edge Y 5 6) (edge Y 3 4) (edge Y 3 1) (edge Y 3 6) (edge Y 4 1) (edge Y 4 6) (edge Y 1 6) = 42076
    rw [symmetry Y 0 2,symmetry Y 1 2,symmetry Y 3 5,symmetry Y 4 5,symmetry Y 1 5,symmetry Y 1 3,symmetry Y 1 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
    decide
  have h0 := permute Y hy ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
  obtain ⟨X,h,p,l0,_,_,_,_⟩ := choose _ h0 42076 p0 0 3 0 1 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w2 : -1/10 ≤ ljPair (sqDist X 0 3) := by
    have l := e2.symm.trans (show bit 42076 2 = true by decide)
    simpa [edge] using l
  have w3 : -1/10 ≤ ljPair (sqDist X 0 4) := by
    have l := e3.symm.trans (show bit 42076 3 = true by decide)
    simpa [edge] using l
  have w4 : -1/10 ≤ ljPair (sqDist X 0 5) := by
    have l := e4.symm.trans (show bit 42076 4 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 42076 6 = true by decide)
    simpa [edge] using l
  have w10 : -1/10 ≤ ljPair (sqDist X 1 6) := by
    have l := e10.symm.trans (show bit 42076 10 = true by decide)
    simpa [edge] using l
  have w13 : -1/10 ≤ ljPair (sqDist X 2 5) := by
    have l := e13.symm.trans (show bit 42076 13 = true by decide)
    simpa [edge] using l
  have w15 : -1/10 ≤ ljPair (sqDist X 3 4) := by
    have l := e15.symm.trans (show bit 42076 15 = true by decide)
    simpa [edge] using l
  have b0 := tight (h.1 0 1 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 2),w2,w3,w4,ljPair_ge_neg_one (sqDist X 0 6)])
  have b1 := tight (h.1 0 2 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),w2,w3,w4,ljPair_ge_neg_one (sqDist X 0 6)])
  have b2 := big ⟨(lj7_global_minimizer_bounds X h 0 3 (by decide)).1,
    diameter_bound X h 0 3 (by decide)⟩ w2
  have b3 := big ⟨(lj7_global_minimizer_bounds X h 0 4 (by decide)).1,
    diameter_bound X h 0 4 (by decide)⟩ w3
  have b4 := big ⟨(lj7_global_minimizer_bounds X h 0 5 (by decide)).1,
    diameter_bound X h 0 5 (by decide)⟩ w4
  have b5 := tight (h.1 0 6 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),w2,w3,w4])
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := small (lj7_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e7.symm.trans (show bit 42076 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj7_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e8.symm.trans (show bit 42076 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 42076 9 = false by decide)
        simpa [edge] using l)
  have b10 := big ⟨(lj7_global_minimizer_bounds X h 1 6 (by decide)).1,
    diameter_bound X h 1 6 (by decide)⟩ w10
  have b11 := small (lj7_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e11.symm.trans (show bit 42076 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 42076 12 = false by decide)
        simpa [edge] using l)
  have b13 := big ⟨(lj7_global_minimizer_bounds X h 2 5 (by decide)).1,
    diameter_bound X h 2 5 (by decide)⟩ w13
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 42076 14 = false by decide)
        simpa [edge] using l)
  have b15 := big ⟨(lj7_global_minimizer_bounds X h 3 4 (by decide)).1,
    diameter_bound X h 3 4 (by decide)⟩ w15
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 42076 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 42076 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 42076 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 42076 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 42076 20 = false by decide)
        simpa [edge] using l)
  have ord2_3 : 0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))) = 42076 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 42076
      rw [symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 0 4 ≤ sqDist X 0 3 at t
    norm_num [eval]
    linarith only [t]
  exact leaf42076_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord2_3

end
end MorseAnd2DLJ.Seven.Replay
