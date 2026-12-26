module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_8
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_9
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_10
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Cells198_11

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 55000000
set_option maxRecDepth 32768

theorem exclude198 (Y : Config 2 7) (hy : GlobalMinimizer (ljEnergy 2 7) Y)
    (hm : mask Y = 198) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3,_⟩ := choose Y hy 198 hm 0 1 0 2 0 4 0 5 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X p
  have w1 : -1/10 ≤ ljPair (sqDist X 0 2) := by
    have l := e1.symm.trans (show bit 198 1 = true by decide)
    simpa [edge] using l
  have w2 : -1/10 ≤ ljPair (sqDist X 0 3) := by
    have l := e2.symm.trans (show bit 198 2 = true by decide)
    simpa [edge] using l
  have w6 : -1/10 ≤ ljPair (sqDist X 1 2) := by
    have l := e6.symm.trans (show bit 198 6 = true by decide)
    simpa [edge] using l
  have w7 : -1/10 ≤ ljPair (sqDist X 1 3) := by
    have l := e7.symm.trans (show bit 198 7 = true by decide)
    simpa [edge] using l
  have b0 := small (lj7_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 198 0 = false by decide)
        simpa [edge] using l)
  have b1 := big ⟨(lj7_global_minimizer_bounds X h 0 2 (by decide)).1,
    diameter_bound X h 0 2 (by decide)⟩ w1
  have b2 := big ⟨(lj7_global_minimizer_bounds X h 0 3 (by decide)).1,
    diameter_bound X h 0 3 (by decide)⟩ w2
  have b3 := small (lj7_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 198 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj7_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 198 4 = false by decide)
        simpa [edge] using l)
  have b5 := small (lj7_global_minimizer_bounds X h 0 6 (by decide)).1
    (by have l := e5.symm.trans (show bit 198 5 = false by decide)
        simpa [edge] using l)
  have b6 := big ⟨(lj7_global_minimizer_bounds X h 1 2 (by decide)).1,
    diameter_bound X h 1 2 (by decide)⟩ w6
  have b7 := big ⟨(lj7_global_minimizer_bounds X h 1 3 (by decide)).1,
    diameter_bound X h 1 3 (by decide)⟩ w7
  have b8 := small (lj7_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e8.symm.trans (show bit 198 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj7_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e9.symm.trans (show bit 198 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj7_global_minimizer_bounds X h 1 6 (by decide)).1
    (by have l := e10.symm.trans (show bit 198 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj7_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e11.symm.trans (show bit 198 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj7_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 198 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj7_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 198 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj7_global_minimizer_bounds X h 2 6 (by decide)).1
    (by have l := e14.symm.trans (show bit 198 14 = false by decide)
        simpa [edge] using l)
  have b15 := small (lj7_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e15.symm.trans (show bit 198 15 = false by decide)
        simpa [edge] using l)
  have b16 := small (lj7_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e16.symm.trans (show bit 198 16 = false by decide)
        simpa [edge] using l)
  have b17 := small (lj7_global_minimizer_bounds X h 3 6 (by decide)).1
    (by have l := e17.symm.trans (show bit 198 17 = false by decide)
        simpa [edge] using l)
  have b18 := small (lj7_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e18.symm.trans (show bit 198 18 = false by decide)
        simpa [edge] using l)
  have b19 := small (lj7_global_minimizer_bounds X h 4 6 (by decide)).1
    (by have l := e19.symm.trans (show bit 198 19 = false by decide)
        simpa [edge] using l)
  have b20 := small (lj7_global_minimizer_bounds X h 5 6 (by decide)).1
    (by have l := e20.symm.trans (show bit 198 20 = false by decide)
        simpa [edge] using l)
  have ord0_11 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7))))) = 198 := by
      change code (edge X 2 3) (edge X 2 0) (edge X 2 1) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 0) (edge X 3 1) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 0 1) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 198
      rw [symmetry X 0 2,symmetry X 1 2,symmetry X 0 3,symmetry X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l0 ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))) pm
    change sqDist X 2 3 ≤ sqDist X 0 1 at t
    norm_num [eval]
    linarith only [t]
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))) = 198 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 198
      rw [symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))) pm rfl
    change sqDist X 0 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) = 198 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 198
      rw [symmetry X 0 1,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))) pm (sym X 0 1)
    change sqDist X 1 2 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord1_7 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))) = 198 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) = 198
      rw [symmetry X 0 1,symmetry X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l1 ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))) pm (sym X 0 1)
    change sqDist X 1 3 ≤ sqDist X 0 2 at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))) = 198 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) = 198
      rw [symmetry X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7))) pm rfl rfl
    change sqDist X 0 5 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  have ord3_5 : 0 ≤ eval X ⟨0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7))))) = 198 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) = 198
      rw [symmetry X 4 6,symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l2 ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7)))) pm rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 4 at t
    norm_num [eval]
    linarith only [t]
  have ord4_5 : 0 ≤ eval X ⟨0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7)))) = 198 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) = 198
      rw [symmetry X 5 6,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14,← e15,← e16,← e17,← e18,← e19,← e20]
      decide
    have t := l3 ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7))) pm rfl rfl rfl
    change sqDist X 0 6 ≤ sqDist X 0 5 at t
    norm_num [eval]
    linarith only [t]
  rcases cut 326844 b1 with b1|b1
  · exact leaf198_1 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
  · rcases cut 131643 b9 with b9|b9
    · rcases cut 134953 b8 with b8|b8
      · rcases cut 152362 b15 with b15|b15
        · rcases cut 139073 b17 with b17|b17
          · exact leaf198_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · exact leaf198_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
        · rcases cut 174722 b19 with b19|b19
          · exact leaf198_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · exact leaf198_30 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
      · rcases cut 159175 b16 with b16|b16
        · rcases cut 353707 b2 with b2|b2
          · rcases cut 324584 b7 with b7|b7
            · exact leaf198_43 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_6 ord3_4 ord3_5 ord4_5
            · exact leaf198_44 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · rcases cut 159741 b13 with b13|b13
            · exact leaf198_39 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_7 ord3_4 ord3_5 ord4_5
            · exact leaf198_40 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord3_4 ord3_5 ord4_5
        · rcases cut 144643 b12 with b12|b12
          · rcases cut 176070 b13 with b13|b13
            · exact leaf198_L41 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_7 ord3_4 ord3_5 ord4_5
            · exact leaf198_R41 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · exact leaf198_42 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
    · rcases cut 157006 b15 with b15|b15
      · rcases cut 160175 b17 with b17|b17
        · rcases cut 151680 b16 with b16|b16
          · exact leaf198_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · rcases cut 153511 b18 with b18|b18
            · exact leaf198_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
            · exact leaf198_36 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
        · rcases cut 338845 b6 with b6|b6
          · rcases cut 142772 b12 with b12|b12
            · exact leaf198_31 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_7 ord3_4 ord3_5 ord4_5
            · exact leaf198_32 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · rcases cut 155211 b12 with b12|b12
            · exact leaf198_37 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
            · rcases cut 176907 b14 with b14|b14
              · exact leaf198_L38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
              · exact leaf198_R38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
      · rcases cut 155784 b18 with b18|b18
        · rcases cut 191143 b14 with b14|b14
          · exact leaf198_L21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
          · rcases cut 145521 b19 with b19|b19
            · exact leaf198_LR21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
            · exact leaf198_RR21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_6 ord1_7 ord3_4 ord3_5 ord4_5
        · exact leaf198_22 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 ord0_11 ord1_2 ord1_7 ord3_4 ord3_5 ord4_5

end
end MorseAnd2DLJ.Seven.Replay
