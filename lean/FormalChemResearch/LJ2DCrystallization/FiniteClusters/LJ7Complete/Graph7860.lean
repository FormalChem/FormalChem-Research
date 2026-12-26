module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells133978_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude7860 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 7860) : False := by
  have p0 : mask (Y ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))))) = 133978 := by
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask Y hm
    change code (edge Y 0 1) (edge Y 0 3) (edge Y 0 2) (edge Y 0 5) (edge Y 0 6) (edge Y 0 4) (edge Y 1 3) (edge Y 1 2) (edge Y 1 5) (edge Y 1 6) (edge Y 1 4) (edge Y 3 2) (edge Y 3 5) (edge Y 3 6) (edge Y 3 4) (edge Y 2 5) (edge Y 2 6) (edge Y 2 4) (edge Y 5 6) (edge Y 5 4) (edge Y 6 4) = 133978
    rw [symmetry Y 2 3,symmetry Y 4 5,symmetry Y 4 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
    decide
  have h0 := permute Y hy ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))))
  obtain ⟨X,h,p,l0,l1,_,_,_⟩ := choose _ h0 133978 p0 0 2 0 4 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w1 : -1/10 ≤ ljPair (sqDist X 0 2) := by
    have l := e1.symm.trans (show bit 133978 1 = true by decide)
    simpa [edge] using l
  have w3 : -1/10 ≤ ljPair (sqDist X 0 4) := by
    have l := e3.symm.trans (show bit 133978 3 = true by decide)
    simpa [edge] using l
  have w4 : -1/10 ≤ ljPair (sqDist X 0 5) := by
    have l := e4.symm.trans (show bit 133978 4 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 133978 6 = true by decide)
    simpa [edge] using l
  have w8 : -1/10 ≤ ljPair (sqDist X 1 4) := by
    have l := e8.symm.trans (show bit 133978 8 = true by decide)
    simpa [edge] using l
  have w9 : -1/10 ≤ ljPair (sqDist X 1 5) := by
    have l := e9.symm.trans (show bit 133978 9 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 133978 11 = true by decide)
    simpa [edge] using l
  have w17 : -1/10 ≤ ljPair (sqDist X 3 6) := by
    have l := e17.symm.trans (show bit 133978 17 = true by decide)
    simpa [edge] using l
  have b0 := tight (h.1 0 1 (by decide))
    (by linarith only [star0 X h,w1,ljPair_ge_neg_one (sqDist X 0 3),w3,w4,ljPair_ge_neg_one (sqDist X 0 6)])
  have b1 := big ⟨(lj7_global_minimizer_bounds X h 0 2 (by decide)).1,
    diameter_bound X h 0 2 (by decide)⟩ w1
  have b2 := tight (h.1 0 3 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),w1,w3,w4,ljPair_ge_neg_one (sqDist X 0 6)])
  have b3 := big ⟨(lj7_global_minimizer_bounds X h 0 4 (by decide)).1,
    diameter_bound X h 0 4 (by decide)⟩ w3
  have b4 := big ⟨(lj7_global_minimizer_bounds X h 0 5 (by decide)).1,
    diameter_bound X h 0 5 (by decide)⟩ w4
  have b5 := tight (h.1 0 6 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),w1,ljPair_ge_neg_one (sqDist X 0 3),w3,w4])
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := tight (h.1 1 3 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,w8,w9,ljPair_ge_neg_one (sqDist X 1 6)])
  have b8 := big ⟨(lj7_global_minimizer_bounds X h 1 4 (by decide)).1,
    diameter_bound X h 1 4 (by decide)⟩ w8
  have b9 := big ⟨(lj7_global_minimizer_bounds X h 1 5 (by decide)).1,
    diameter_bound X h 1 5 (by decide)⟩ w9
  have b10 := tight (h.1 1 6 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,ljPair_ge_neg_one (sqDist X 1 3),w8,w9])
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := tight (h.1 2 4 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 2 6)])
  have b13 := tight (h.1 2 5 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 6)])
  have b14 := tight (h.1 2 6 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5)])
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 133978 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 133978 16 = false by decide)
        simpa [edge] using l)
  have b17 := big ⟨(lj7_global_minimizer_bounds X h 3 6 (by decide)).1,
    diameter_bound X h 3 6 (by decide)⟩ w17
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 133978 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 133978 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 133978 20 = false by decide)
        simpa [edge] using l)
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) = 133978 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 133978
      rw [symmetry X 0 1,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))) pm
    change sqDist X 1 2 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))) = 133978 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 133978
      rw [symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7))) pm rfl
    change sqDist X 0 5 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  exact leaf133978_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord1_6 ord3_4

end
end MorseAnd2DLJ.Seven.Replay
