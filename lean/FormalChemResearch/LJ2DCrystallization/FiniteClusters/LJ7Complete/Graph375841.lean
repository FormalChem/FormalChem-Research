module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells1837255_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude375841 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 375841) : False := by
  have p0 : mask (Y ∘ ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))))) = 1837255 := by
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask Y hm
    change code (edge Y 2 3) (edge Y 2 4) (edge Y 2 5) (edge Y 2 0) (edge Y 2 1) (edge Y 2 6) (edge Y 3 4) (edge Y 3 5) (edge Y 3 0) (edge Y 3 1) (edge Y 3 6) (edge Y 4 5) (edge Y 4 0) (edge Y 4 1) (edge Y 4 6) (edge Y 5 0) (edge Y 5 1) (edge Y 5 6) (edge Y 0 1) (edge Y 0 6) (edge Y 1 6) = 1837255
    rw [symmetry Y 0 2,symmetry Y 1 2,symmetry Y 0 3,symmetry Y 1 3,symmetry Y 0 4,symmetry Y 1 4,symmetry Y 0 5,symmetry Y 1 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
    decide
  have h0 := permute Y hy ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))))
  obtain ⟨X,h,p,l0,l1,l2,l3,_⟩ := choose _ h0 1837255 p0 0 1 0 2 0 4 0 5 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w0 : -1/10 ≤ ljPair (sqDist X 0 1) := by
    have l := e0.symm.trans (show bit 1837255 0 = true by decide)
    simpa [edge] using l
  have w1 : -1/10 ≤ ljPair (sqDist X 0 2) := by
    have l := e1.symm.trans (show bit 1837255 1 = true by decide)
    simpa [edge] using l
  have w2 : -1/10 ≤ ljPair (sqDist X 0 3) := by
    have l := e2.symm.trans (show bit 1837255 2 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 1837255 6 = true by decide)
    simpa [edge] using l
  have w7 : -1/10 ≤ ljPair (sqDist X 1 3) := by
    have l := e7.symm.trans (show bit 1837255 7 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 1837255 11 = true by decide)
    simpa [edge] using l
  have w18 : -1/10 ≤ ljPair (sqDist X 4 5) := by
    have l := e18.symm.trans (show bit 1837255 18 = true by decide)
    simpa [edge] using l
  have w19 : -1/10 ≤ ljPair (sqDist X 4 6) := by
    have l := e19.symm.trans (show bit 1837255 19 = true by decide)
    simpa [edge] using l
  have w20 : -1/10 ≤ ljPair (sqDist X 5 6) := by
    have l := e20.symm.trans (show bit 1837255 20 = true by decide)
    simpa [edge] using l
  have b0 := big ⟨(lj7_global_minimizer_bounds X h 0 1 (by decide)).1,
    diameter_bound X h 0 1 (by decide)⟩ w0
  have b1 := big ⟨(lj7_global_minimizer_bounds X h 0 2 (by decide)).1,
    diameter_bound X h 0 2 (by decide)⟩ w1
  have b2 := big ⟨(lj7_global_minimizer_bounds X h 0 3 (by decide)).1,
    diameter_bound X h 0 3 (by decide)⟩ w2
  have b3 := tight (h.1 0 4 (by decide))
    (by linarith only [star0 X h,w0,w1,w2,ljPair_ge_neg_one (sqDist X 0 5),ljPair_ge_neg_one (sqDist X 0 6)])
  have b4 := tight (h.1 0 5 (by decide))
    (by linarith only [star0 X h,w0,w1,w2,ljPair_ge_neg_one (sqDist X 0 4),ljPair_ge_neg_one (sqDist X 0 6)])
  have b5 := tight (h.1 0 6 (by decide))
    (by linarith only [star0 X h,w0,w1,w2,ljPair_ge_neg_one (sqDist X 0 4),ljPair_ge_neg_one (sqDist X 0 5)])
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := big ⟨(lj7_global_minimizer_bounds X h 1 3 (by decide)).1,
    diameter_bound X h 1 3 (by decide)⟩ w7
  have b8 := tight (h.1 1 4 (by decide))
    (by linarith only [star1 X h,w0,w6,w7,ljPair_ge_neg_one (sqDist X 1 5),ljPair_ge_neg_one (sqDist X 1 6)])
  have b9 := tight (h.1 1 5 (by decide))
    (by linarith only [star1 X h,w0,w6,w7,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 6)])
  have b10 := tight (h.1 1 6 (by decide))
    (by linarith only [star1 X h,w0,w6,w7,ljPair_ge_neg_one (sqDist X 1 4),ljPair_ge_neg_one (sqDist X 1 5)])
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := tight (h.1 2 4 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 2 6)])
  have b13 := tight (h.1 2 5 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 6)])
  have b14 := tight (h.1 2 6 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5)])
  have b15 := tight (h.1 3 4 (by decide))
    (by linarith only [star3 X h,w2,w7,w11,ljPair_ge_neg_one (sqDist X 3 5),ljPair_ge_neg_one (sqDist X 3 6)])
  have b16 := tight (h.1 3 5 (by decide))
    (by linarith only [star3 X h,w2,w7,w11,ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 6)])
  have b17 := tight (h.1 3 6 (by decide))
    (by linarith only [star3 X h,w2,w7,w11,ljPair_ge_neg_one (sqDist X 3 4),ljPair_ge_neg_one (sqDist X 3 5)])
  have b18 := big ⟨(lj7_global_minimizer_bounds X h 4 5 (by decide)).1,
    diameter_bound X h 4 5 (by decide)⟩ w18
  have b19 := big ⟨(lj7_global_minimizer_bounds X h 4 6 (by decide)).1,
    diameter_bound X h 4 6 (by decide)⟩ w19
  have b20 := big ⟨(lj7_global_minimizer_bounds X h 5 6 (by decide)).1,
    diameter_bound X h 5 6 (by decide)⟩ w20
  exact leaf1837255_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20

end
end MorseAnd2DLJ.Seven.Replay
