module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells44404_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude44404 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 44404) : False := by
  obtain ⟨X,h,p,l0,_,_,_,_⟩ := choose Y hy 44404 hm 0 2 0 1 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w2 : -1/10 ≤ ljPair (sqDist X 0 3) := by
    have l := e2.symm.trans (show bit 44404 2 = true by decide)
    simpa [edge] using l
  have w4 : -1/10 ≤ ljPair (sqDist X 0 5) := by
    have l := e4.symm.trans (show bit 44404 4 = true by decide)
    simpa [edge] using l
  have w5 : -1/10 ≤ ljPair (sqDist X 0 6) := by
    have l := e5.symm.trans (show bit 44404 5 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 44404 6 = true by decide)
    simpa [edge] using l
  have w8 : -1/10 ≤ ljPair (sqDist X 1 4) := by
    have l := e8.symm.trans (show bit 44404 8 = true by decide)
    simpa [edge] using l
  have w10 : -1/10 ≤ ljPair (sqDist X 1 6) := by
    have l := e10.symm.trans (show bit 44404 10 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 44404 11 = true by decide)
    simpa [edge] using l
  have w13 : -1/10 ≤ ljPair (sqDist X 2 5) := by
    have l := e13.symm.trans (show bit 44404 13 = true by decide)
    simpa [edge] using l
  have w15 : -1/10 ≤ ljPair (sqDist X 3 4) := by
    have l := e15.symm.trans (show bit 44404 15 = true by decide)
    simpa [edge] using l
  have b0 := tight (h.1 0 1 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 2),w2,ljPair_ge_neg_one (sqDist X 0 4),w4,w5])
  have b1 := tight (h.1 0 2 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),w2,ljPair_ge_neg_one (sqDist X 0 4),w4,w5])
  have b2 := big ⟨(lj7_global_minimizer_bounds X h 0 3 (by decide)).1,
    diameter_bound X h 0 3 (by decide)⟩ w2
  have b3 := tight (h.1 0 4 (by decide))
    (by linarith only [star0 X h,ljPair_ge_neg_one (sqDist X 0 1),ljPair_ge_neg_one (sqDist X 0 2),w2,w4,w5])
  have b4 := big ⟨(lj7_global_minimizer_bounds X h 0 5 (by decide)).1,
    diameter_bound X h 0 5 (by decide)⟩ w4
  have b5 := big ⟨(lj7_global_minimizer_bounds X h 0 6 (by decide)).1,
    diameter_bound X h 0 6 (by decide)⟩ w5
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := tight (h.1 1 3 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,w8,ljPair_ge_neg_one (sqDist X 1 5),w10])
  have b8 := big ⟨(lj7_global_minimizer_bounds X h 1 4 (by decide)).1,
    diameter_bound X h 1 4 (by decide)⟩ w8
  have b9 := tight (h.1 1 5 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,ljPair_ge_neg_one (sqDist X 1 3),w8,w10])
  have b10 := big ⟨(lj7_global_minimizer_bounds X h 1 6 (by decide)).1,
    diameter_bound X h 1 6 (by decide)⟩ w10
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := tight (h.1 2 4 (by decide))
    (by linarith only [star2 X h,ljPair_ge_neg_one (sqDist X 0 2),w6,w11,w13,ljPair_ge_neg_one (sqDist X 2 6)])
  have b13 := big ⟨(lj7_global_minimizer_bounds X h 2 5 (by decide)).1,
    diameter_bound X h 2 5 (by decide)⟩ w13
  have b14 := tight (h.1 2 6 (by decide))
    (by linarith only [star2 X h,ljPair_ge_neg_one (sqDist X 0 2),w6,w11,ljPair_ge_neg_one (sqDist X 2 4),w13])
  have b15 := big ⟨(lj7_global_minimizer_bounds X h 3 4 (by decide)).1,
    diameter_bound X h 3 4 (by decide)⟩ w15
  have b16 := tight (h.1 3 5 (by decide))
    (by linarith only [star3 X h,w2,ljPair_ge_neg_one (sqDist X 1 3),w11,w15,ljPair_ge_neg_one (sqDist X 3 6)])
  have b17 := tight (h.1 3 6 (by decide))
    (by linarith only [star3 X h,w2,ljPair_ge_neg_one (sqDist X 1 3),w11,w15,ljPair_ge_neg_one (sqDist X 3 5)])
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 44404 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 44404 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 44404 20 = false by decide)
        simpa [edge] using l)
  exact leaf44404_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20

end
end MorseAnd2DLJ.Seven.Replay
