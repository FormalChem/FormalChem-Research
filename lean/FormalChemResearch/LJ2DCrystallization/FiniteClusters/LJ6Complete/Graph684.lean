module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_8
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_9
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_10
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_11
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_12
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_13
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_14
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_15
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells684_16

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude684 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 684) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 684 hm 0 1 0 2 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 684 0 = false by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 684 1 = false by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 684 2 = true by decide)
        simpa [edge] using l)
  have b3 := big (lj6_global_minimizer_bounds X h 0 4 (by decide))
    (by have l := e3.symm.trans (show bit 684 3 = true by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 684 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 684 5 = true by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 684 6 = false by decide)
        simpa [edge] using l)
  have b7 := big (lj6_global_minimizer_bounds X h 1 4 (by decide))
    (by have l := e7.symm.trans (show bit 684 7 = true by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 684 8 = false by decide)
        simpa [edge] using l)
  have b9 := big (lj6_global_minimizer_bounds X h 2 3 (by decide))
    (by have l := e9.symm.trans (show bit 684 9 = true by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 684 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 684 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 684 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 684 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 684 14 = false by decide)
        simpa [edge] using l)
  have ord0_1 : 0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans (Equiv.swap 1 2))) = 684 := by
      change code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 4 3) (edge X 4 5) (edge X 3 5) = 684
      rw [flip X 1 2,flip X 3 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans (Equiv.swap 1 2)) pm
    change (sqDist X 0 2) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_6 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1))))) = 684 := by
      change code (edge X 1 3) (edge X 1 0) (edge X 1 4) (edge X 1 2) (edge X 1 5) (edge X 3 0) (edge X 3 4) (edge X 3 2) (edge X 3 5) (edge X 0 4) (edge X 0 2) (edge X 0 5) (edge X 4 2) (edge X 4 5) (edge X 2 5) = 684
      rw [flip X 0 1,flip X 0 3,flip X 2 3,flip X 2 4,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))) pm
    change (sqDist X 1 3) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_10 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 4).trans (Equiv.swap 0 2))) = 684 := by
      change code (edge X 2 4) (edge X 2 0) (edge X 2 3) (edge X 2 1) (edge X 2 5) (edge X 4 0) (edge X 4 3) (edge X 4 1) (edge X 4 5) (edge X 0 3) (edge X 0 1) (edge X 0 5) (edge X 3 1) (edge X 3 5) (edge X 1 5) = 684
      rw [flip X 0 2,flip X 1 2,flip X 0 4,flip X 3 4,flip X 1 4,flip X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 1 4).trans (Equiv.swap 0 2)) pm
    change (sqDist X 2 4) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord0_12 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3))))) = 684 := by
      change code (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 3 0) (edge X 3 5) (edge X 4 1) (edge X 4 2) (edge X 4 0) (edge X 4 5) (edge X 1 2) (edge X 1 0) (edge X 1 5) (edge X 2 0) (edge X 2 5) (edge X 0 5) = 684
      rw [flip X 1 3,flip X 2 3,flip X 0 3,flip X 1 4,flip X 2 4,flip X 0 4,flip X 0 1,flip X 0 2,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3)))) pm
    change (sqDist X 3 4) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.swap 0 1))) = 684 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 684
      rw [flip X 0 1,flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 ((Equiv.swap 2 3).trans (Equiv.swap 0 1)) pm (Six.sym X 0 1)
    change (sqDist X 1 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 115890 b0 with b0|b0
  · exact leaf684_2 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
  · rcases cut 112375 b12 with b12|b12
    · rcases cut 116481 b10 with b10|b10
      · rcases cut 121334 b1 with b1|b1
        · rcases cut 186061 b0 with b0|b0
          · rcases cut 300240 b2 with b2|b2
            · exact leaf684_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord1_6
            · exact leaf684_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord1_6
          · rcases cut 346678 b2 with b2|b2
            · rcases cut 105393 b14 with b14|b14
              · exact leaf684_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
              · exact leaf684_13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
            · rcases cut 350842 b5 with b5|b5
              · exact leaf684_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
              · rcases cut 280844 b3 with b3|b3
                · exact leaf684_17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                · rcases cut 282698 b7 with b7|b7
                  · exact leaf684_19 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                  · rcases cut 282640 b9 with b9|b9
                    · exact leaf684_21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                    · rcases cut 289323 b3 with b3|b3
                      · exact leaf684_23 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                      · rcases cut 290426 b7 with b7|b7
                        · exact leaf684_25 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                        · rcases cut 290075 b9 with b9|b9
                          · exact leaf684_27 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                          · rcases cut 294559 b3 with b3|b3
                            · exact leaf684_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord0_12 ord1_6
                            · rcases cut 295215 b7 with b7|b7
                              · exact leaf684_31 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                              · rcases cut 294740 b9 with b9|b9
                                · exact leaf684_33 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                                · rcases cut 297791 b3 with b3|b3
                                  · exact leaf684_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                                  · exact leaf684_36 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
        · rcases cut 114630 b6 with b6|b6
          · rcases cut 152832 b0 with b0|b0
            · exact leaf684_39 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
            · rcases cut 312516 b2 with b2|b2
              · exact leaf684_41 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
              · rcases cut 295493 b3 with b3|b3
                · exact leaf684_43 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                · rcases cut 190842 b0 with b0|b0
                  · exact leaf684_45 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                  · exact leaf684_46 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
          · rcases cut 293101 b3 with b3|b3
            · rcases cut 162996 b0 with b0|b0
              · exact leaf684_49 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord1_6
              · exact leaf684_50 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · rcases cut 314794 b5 with b5|b5
              · exact leaf684_52 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord1_6
              · rcases cut 148125 b0 with b0|b0
                · exact leaf684_54 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord1_6
                · rcases cut 290433 b7 with b7|b7
                  · exact leaf684_56 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                  · exact leaf684_57 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord1_6
      · rcases cut 297711 b3 with b3|b3
        · rcases cut 166452 b0 with b0|b0
          · exact leaf684_60 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord1_6
          · rcases cut 342326 b5 with b5|b5
            · exact leaf684_62 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord1_6
            · exact leaf684_63 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord1_6
        · rcases cut 115220 b1 with b1|b1
          · rcases cut 149749 b0 with b0|b0
            · exact leaf684_66 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord1_6
            · rcases cut 131454 b10 with b10|b10
              · rcases cut 326836 b5 with b5|b5
                · exact leaf684_69 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord1_6
                · rcases cut 285483 b9 with b9|b9
                  · exact leaf684_71 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                  · rcases cut 280767 b7 with b7|b7
                    · exact leaf684_73 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                    · exact leaf684_74 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
              · rcases cut 307664 b2 with b2|b2
                · exact leaf684_76 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord1_6
                · rcases cut 293824 b9 with b9|b9
                  · exact leaf684_78 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                  · exact leaf684_79 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord1_6
          · rcases cut 301407 b2 with b2|b2
            · rcases cut 321697 b5 with b5|b5
              · exact leaf684_82 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10
              · exact leaf684_83 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
            · rcases cut 112468 b6 with b6|b6
              · rcases cut 147793 b0 with b0|b0
                · exact leaf684_86 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10
                · rcases cut 289308 b9 with b9|b9
                  · exact leaf684_88 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10
                  · rcases cut 125711 b10 with b10|b10
                    · exact leaf684_90 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                    · exact leaf684_91 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10
              · rcases cut 300962 b5 with b5|b5
                · exact leaf684_93 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord0_10 ord1_6
                · rcases cut 132468 b0 with b0|b0
                  · exact leaf684_95 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord1_6
                  · rcases cut 292470 b9 with b9|b9
                    · exact leaf684_97 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
                    · rcases cut 286042 b7 with b7|b7
                      · exact leaf684_99 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord1_6
                      · rcases cut 316071 b3 with b3|b3
                        · exact leaf684_101 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
                        · exact leaf684_102 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
    · rcases cut 295450 b5 with b5|b5
      · rcases cut 120099 b10 with b10|b10
        · rcases cut 121382 b1 with b1|b1
          · rcases cut 115396 b4 with b4|b4
            · exact leaf684_107 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord0_12 ord1_6
            · exact leaf684_108 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord0_12 ord1_6
          · rcases cut 114455 b4 with b4|b4
            · exact leaf684_110 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12 ord1_6
            · exact leaf684_111 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12 ord1_6
        · rcases cut 309990 b3 with b3|b3
          · exact leaf684_113 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
          · rcases cut 312696 b2 with b2|b2
            · exact leaf684_115 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
            · exact leaf684_116 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
      · rcases cut 109579 b10 with b10|b10
        · rcases cut 117885 b1 with b1|b1
          · rcases cut 167264 b0 with b0|b0
            · rcases cut 297444 b2 with b2|b2
              · exact leaf684_121 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord0_12 ord1_6
              · exact leaf684_122 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
            · rcases cut 323111 b5 with b5|b5
              · exact leaf684_124 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
              · rcases cut 287165 b9 with b9|b9
                · rcases cut 293360 b7 with b7|b7
                  · exact leaf684_127 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                  · exact leaf684_128 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
                · rcases cut 288656 b7 with b7|b7
                  · exact leaf684_130 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
                  · rcases cut 119783 b12 with b12|b12
                    · rcases cut 281282 b3 with b3|b3
                      · exact leaf684_133 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                      · rcases cut 296034 b9 with b9|b9
                        · exact leaf684_135 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
                        · exact leaf684_136 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                    · rcases cut 338709 b2 with b2|b2
                      · exact leaf684_138 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                      · exact leaf684_139 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
          · rcases cut 295502 b7 with b7|b7
            · rcases cut 145186 b0 with b0|b0
              · exact leaf684_142 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12 ord1_6
              · rcases cut 310373 b2 with b2|b2
                · exact leaf684_144 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                · rcases cut 290595 b9 with b9|b9
                  · exact leaf684_146 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                  · exact leaf684_147 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12 ord1_6
            · rcases cut 293109 b2 with b2|b2
              · rcases cut 111561 b8 with b8|b8
                · exact leaf684_150 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12 ord1_6
                · exact leaf684_151 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12 ord1_6
              · rcases cut 111649 b6 with b6|b6
                · rcases cut 148802 b0 with b0|b0
                  · exact leaf684_154 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12
                  · rcases cut 122222 b12 with b12|b12
                    · rcases cut 290353 b3 with b3|b3
                      · exact leaf684_157 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                      · exact leaf684_158 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                    · exact leaf684_159 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                · rcases cut 129899 b0 with b0|b0
                  · exact leaf684_161 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12
                  · rcases cut 318542 b5 with b5|b5
                    · exact leaf684_163 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_6 ord0_12 ord1_6
                    · rcases cut 289082 b3 with b3|b3
                      · exact leaf684_165 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12 ord1_6
                      · rcases cut 146570 b0 with b0|b0
                        · exact leaf684_167 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12
                        · exact leaf684_168 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12 ord1_6
        · rcases cut 293740 b2 with b2|b2
          · rcases cut 306068 b7 with b7|b7
            · rcases cut 112725 b8 with b8|b8
              · exact leaf684_172 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
              · exact leaf684_173 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord0_12 ord1_6
            · rcases cut 111879 b8 with b8|b8
              · exact leaf684_175 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
              · rcases cut 135476 b12 with b12|b12
                · exact leaf684_177 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord1_6
                · exact leaf684_178 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12
          · rcases cut 135017 b0 with b0|b0
            · exact leaf684_180 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_10 ord0_12 ord1_6
            · rcases cut 291542 b7 with b7|b7
              · rcases cut 303440 b9 with b9|b9
                · exact leaf684_183 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
                · rcases cut 123276 b10 with b10|b10
                  · rcases cut 120211 b1 with b1|b1
                    · rcases cut 205298 b0 with b0|b0
                      · exact leaf684_187 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                      · exact leaf684_188 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                    · exact leaf684_189 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
                  · rcases cut 325490 b2 with b2|b2
                    · exact leaf684_191 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
                    · exact leaf684_192 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord0_12 ord1_6
              · rcases cut 300958 b9 with b9|b9
                · rcases cut 301343 b3 with b3|b3
                  · exact leaf684_195 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord0_12 ord1_6
                  · rcases cut 116087 b1 with b1|b1
                    · exact leaf684_197 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord0_12 ord1_6
                    · exact leaf684_198 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord0_12 ord1_6
                · rcases cut 292984 b3 with b3|b3
                  · rcases cut 132036 b12 with b12|b12
                    · exact leaf684_201 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
                    · exact leaf684_202 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord0_12 ord1_6
                  · rcases cut 109982 b1 with b1|b1
                    · rcases cut 127159 b10 with b10|b10
                      · rcases cut 134003 b12 with b12|b12
                        · exact leaf684_206 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                        · exact leaf684_207 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12 ord1_6
                      · rcases cut 124165 b12 with b12|b12
                        · exact leaf684_209 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord1_6
                        · exact leaf684_210 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
                    · rcases cut 105225 b6 with b6|b6
                      · rcases cut 124486 b12 with b12|b12
                        · rcases cut 123608 b10 with b10|b10
                          · exact leaf684_214 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1
                          · exact leaf684_215 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10
                        · rcases cut 116192 b1 with b1|b1
                          · rcases cut 120244 b10 with b10|b10
                            · exact leaf684_218 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                            · exact leaf684_219 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                          · exact leaf684_220 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_10 ord0_12
                      · rcases cut 116047 b10 with b10|b10
                        · rcases cut 123759 b12 with b12|b12
                          · exact leaf684_223 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord1_6
                          · exact leaf684_224 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_12
                        · rcases cut 314932 b2 with b2|b2
                          · exact leaf684_226 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_12 ord1_6
                          · rcases cut 119234 b12 with b12|b12
                            · exact leaf684_228 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_10 ord1_6
                            · exact leaf684_229 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_1 ord0_6 ord0_12 ord1_6

end
end MorseAnd2DLJ.Six.Replay
