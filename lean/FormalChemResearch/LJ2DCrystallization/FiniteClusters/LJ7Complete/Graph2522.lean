module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2522_0

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude2522 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 2522) : False := by
  obtain ⟨X,h,p,_,_,_,_,_⟩ := choose Y hy 2522 hm 0 1 0 1 0 1 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w1 : -1/10 ≤ ljPair (sqDist X 0 2) := by
    have l := e1.symm.trans (show bit 2522 1 = true by decide)
    simpa [edge] using l
  have w3 : -1/10 ≤ ljPair (sqDist X 0 4) := by
    have l := e3.symm.trans (show bit 2522 3 = true by decide)
    simpa [edge] using l
  have w4 : -1/10 ≤ ljPair (sqDist X 0 5) := by
    have l := e4.symm.trans (show bit 2522 4 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 2522 6 = true by decide)
    simpa [edge] using l
  have w7 : -1/10 ≤ ljPair (sqDist X 1 3) := by
    have l := e7.symm.trans (show bit 2522 7 = true by decide)
    simpa [edge] using l
  have w8 : -1/10 ≤ ljPair (sqDist X 1 4) := by
    have l := e8.symm.trans (show bit 2522 8 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 2522 11 = true by decide)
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
  have b7 := big ⟨(lj7_global_minimizer_bounds X h 1 3 (by decide)).1,
    diameter_bound X h 1 3 (by decide)⟩ w7
  have b8 := big ⟨(lj7_global_minimizer_bounds X h 1 4 (by decide)).1,
    diameter_bound X h 1 4 (by decide)⟩ w8
  have b9 := tight (h.1 1 5 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,w7,w8,ljPair_ge_neg_one (sqDist X 1 6)])
  have b10 := tight (h.1 1 6 (by decide))
    (by linarith only [star1 X h,ljPair_ge_neg_one (sqDist X 0 1),w6,w7,w8,ljPair_ge_neg_one (sqDist X 1 5)])
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := tight (h.1 2 4 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 5),ljPair_ge_neg_one (sqDist X 2 6)])
  have b13 := tight (h.1 2 5 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 6)])
  have b14 := tight (h.1 2 6 (by decide))
    (by linarith only [star2 X h,w1,w6,w11,ljPair_ge_neg_one (sqDist X 2 4),ljPair_ge_neg_one (sqDist X 2 5)])
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 2522 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 2522 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 2522 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 2522 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 2522 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 2522 20 = false by decide)
        simpa [edge] using l)
  exact leaf2522_0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20

end
end MorseAnd2DLJ.Seven.Replay
