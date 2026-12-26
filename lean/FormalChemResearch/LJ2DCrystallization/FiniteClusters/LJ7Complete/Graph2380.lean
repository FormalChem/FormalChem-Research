module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells2380_8

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude2380 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 2380) : False := by
  obtain ⟨X,h,p,l0,l1,l2,_,_⟩ := choose Y hy 2380 hm 0 1 0 2 0 5 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w2 : -1/10 ≤ ljPair (sqDist X 0 3) := by
    have l := e2.symm.trans (show bit 2380 2 = true by decide)
    simpa [edge] using l
  have w3 : -1/10 ≤ ljPair (sqDist X 0 4) := by
    have l := e3.symm.trans (show bit 2380 3 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 2380 6 = true by decide)
    simpa [edge] using l
  have w8 : -1/10 ≤ ljPair (sqDist X 1 4) := by
    have l := e8.symm.trans (show bit 2380 8 = true by decide)
    simpa [edge] using l
  have w11 : -1/10 ≤ ljPair (sqDist X 2 3) := by
    have l := e11.symm.trans (show bit 2380 11 = true by decide)
    simpa [edge] using l
  have b0 := small (lj7_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 2380 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj7_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 2380 1 = false by decide)
        simpa [edge] using l)
  have b2 := big ⟨(lj7_global_minimizer_bounds X h 0 3 (by decide)).1,
    diameter_bound X h 0 3 (by decide)⟩ w2
  have b3 := big ⟨(lj7_global_minimizer_bounds X h 0 4 (by decide)).1,
    diameter_bound X h 0 4 (by decide)⟩ w3
  have b4 := small (lj7_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 2380 4 = false by decide)
        simpa [edge] using l)
  have b5 := small (lj7_global_minimizer_bounds X h 0 6 (by decide)).1
    (by have l := e5.symm.trans (show bit 2380 5 = false by decide)
        simpa [edge] using l)
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := small (lj7_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e7.symm.trans (show bit 2380 7 = false by decide)
        simpa [edge] using l)
  have b8 := big ⟨(lj7_global_minimizer_bounds X h 1 4 (by decide)).1,
    diameter_bound X h 1 4 (by decide)⟩ w8
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 2380 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj7_global_minimizer_bounds X h 1 6 (by decide)).1
    (by have l := e10.symm.trans (show bit 2380 10 = false by decide)
        simpa [edge] using l)
  have b11 := big ⟨(lj7_global_minimizer_bounds X h 2 3 (by decide)).1,
    diameter_bound X h 2 3 (by decide)⟩ w11
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 2380 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj7_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 2380 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 2380 14 = false by decide)
        simpa [edge] using l)
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 2380 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 2380 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 2380 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 2380 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 2380 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 2380 20 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))) = 2380 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) = 2380
      rw [symmetry X 1 2,symmetry X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 0 2 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_7 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))))) = 2380 := by
      change code (edge X 1 3) (edge X 1 0) (edge X 1 4) (edge X 1 2) (edge X 1 5) (edge X 1 6) (edge X 3 0) (edge X 3 4) (edge X 3 2) (edge X 3 5) (edge X 3 6) (edge X 0 4) (edge X 0 2) (edge X 0 5) (edge X 0 6) (edge X 4 2) (edge X 4 5) (edge X 4 6) (edge X 2 5) (edge X 2 6) (edge X 5 6) = 2380
      rw [symmetry X 0 1,symmetry X 0 3,symmetry X 2 3,symmetry X 2 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 1 3 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_12 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))) = 2380 := by
      change code (edge X 2 4) (edge X 2 0) (edge X 2 3) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 4 0) (edge X 4 3) (edge X 4 1) (edge X 4 5) (edge X 4 6) (edge X 0 3) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 3 1) (edge X 3 5) (edge X 3 6) (edge X 1 5) (edge X 1 6) (edge X 5 6) = 2380
      rw [symmetry X 0 2,symmetry X 1 2,symmetry X 0 4,symmetry X 3 4,symmetry X 1 4,symmetry X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 2 4 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord0_15 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7))))))) = 2380 := by
      change code (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 3 0) (edge X 3 5) (edge X 3 6) (edge X 4 1) (edge X 4 2) (edge X 4 0) (edge X 4 5) (edge X 4 6) (edge X 1 2) (edge X 1 0) (edge X 1 5) (edge X 1 6) (edge X 2 0) (edge X 2 5) (edge X 2 6) (edge X 0 5) (edge X 0 6) (edge X 5 6) = 2380
      rw [symmetry X 1 3,symmetry X 2 3,symmetry X 0 3,symmetry X 1 4,symmetry X 2 4,symmetry X 0 4,symmetry X 0 1,symmetry X 0 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))) pm
    change sqDist X 3 4 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord1_7 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) = 2380 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 2380
      rw [symmetry X 0 1,symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) pm (sym X 0 1)
    change sqDist X 1 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord4_5 : 0 ≤ eval X ⟨0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7)))) = 2380 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) = 2380
      rw [symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7))) pm rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 5 at t
    norm_num [eval]
    linarith only [t]
  rcases cut 147103 b9 with b9|b9
  · rcases cut 153132 b19 with b19|b19
    · rcases cut 151150 b4 with b4|b4
      · rcases cut 351156 b6 with b6|b6
        · exact leaf2380_7 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
        · exact leaf2380_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
      · rcases cut 154038 b13 with b13|b13
        · exact leaf2380_L6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
        · rcases cut 196433 b0 with b0|b0
          · exact leaf2380_LR6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
          · exact leaf2380_RR6 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
    · rcases cut 354256 b2 with b2|b2
      · rcases cut 143921 b10 with b10|b10
        · exact leaf2380_L9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
        · exact leaf2380_R9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
      · rcases cut 327341 b6 with b6|b6
        · exact leaf2380_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
        · rcases cut 335255 b3 with b3|b3
          · exact leaf2380_17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
          · exact leaf2380_18 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
  · rcases cut 159277 b4 with b4|b4
    · rcases cut 166827 b19 with b19|b19
      · exact leaf2380_LL2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
      · exact leaf2380_RL2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
    · rcases cut 174657 b0 with b0|b0
      · exact leaf2380_LR2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
      · rcases cut 133608 b19 with b19|b19
        · rcases cut 139687 b13 with b13|b13
          · exact leaf2380_LLRR2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord1_7 ord4_5
          · exact leaf2380_RLRR2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord0_7 ord1_7 ord4_5
        · rcases cut 138211 b12 with b12|b12
          · exact leaf2380_LRRR2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_15 ord1_7 ord4_5
          · exact leaf2380_RRRR2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_1 ord0_12 ord0_15 ord1_7 ord4_5

end
end MorseAnd2DLJ.Seven.Replay
