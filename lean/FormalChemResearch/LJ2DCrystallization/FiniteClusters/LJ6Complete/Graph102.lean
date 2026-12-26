module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells102_7

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude102 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 102) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 102 hm 0 1 0 2 0 4 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := small (lj6_global_minimizer_bounds X h 0 1 (by decide)).1
    (by have l := e0.symm.trans (show bit 102 0 = false by decide)
        simpa [edge] using l)
  have b1 := big (lj6_global_minimizer_bounds X h 0 2 (by decide))
    (by have l := e1.symm.trans (show bit 102 1 = true by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 102 2 = true by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 102 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 102 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 102 5 = true by decide)
        simpa [edge] using l)
  have b6 := big (lj6_global_minimizer_bounds X h 1 3 (by decide))
    (by have l := e6.symm.trans (show bit 102 6 = true by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 102 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 102 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 102 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 102 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 102 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 102 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 102 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 102 14 = false by decide)
        simpa [edge] using l)
  have ord0_9 : 0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 1 3).trans (Equiv.swap 0 2))) = 102 := by
      change code (edge X 2 3) (edge X 2 0) (edge X 2 1) (edge X 2 4) (edge X 2 5) (edge X 3 0) (edge X 3 1) (edge X 3 4) (edge X 3 5) (edge X 0 1) (edge X 0 4) (edge X 0 5) (edge X 1 4) (edge X 1 5) (edge X 4 5) = 102
      rw [flip X 0 2,flip X 1 2,flip X 0 3,flip X 1 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 1 3).trans (Equiv.swap 0 2)) pm
    change (sqDist X 2 3) ≤ (sqDist X 0 1) at t
    norm_num [eval]
    linarith only [t]
  have ord1_2 : 0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 2 3)) = 102 := by
      change code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 102
      rw [flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 2 3) pm rfl
    change (sqDist X 0 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_5 : 0 ≤ eval X ⟨0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 0 1)) = 102 := by
      change code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 3 4) (edge X 3 5) (edge X 4 5) = 102
      rw [flip X 0 1,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 0 1) pm (Six.sym X 0 1)
    change (sqDist X 1 2) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.swap 0 1))) = 102 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 102
      rw [flip X 0 1,flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 ((Equiv.swap 2 3).trans (Equiv.swap 0 1)) pm (Six.sym X 0 1)
    change (sqDist X 1 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 4 5)) = 102 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) = 102
      rw [flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l2 (Equiv.swap 4 5) pm rfl rfl
    change (sqDist X 0 5) ≤ (sqDist X 0 4) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 132416 b8 with b8|b8
  · rcases cut 133109 b7 with b7|b7
    · rcases cut 121718 b12 with b12|b12
      · rcases cut 142514 b10 with b10|b10
        · rcases cut 130368 b13 with b13|b13
          · rcases cut 479790 b1 with b1|b1
            · exact leaf102_7 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord3_4
            · exact leaf102_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord3_4
          · exact leaf102_9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
        · rcases cut 363013 b1 with b1|b1
          · exact leaf102_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord3_4
          · rcases cut 137632 b11 with b11|b11
            · exact leaf102_13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord3_4
            · exact leaf102_14 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord3_4
      · rcases cut 130380 b11 with b11|b11
        · rcases cut 133713 b10 with b10|b10
          · rcases cut 110117 b13 with b13|b13
            · rcases cut 307999 b2 with b2|b2
              · exact leaf102_19 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
              · exact leaf102_20 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
            · exact leaf102_21 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
          · rcases cut 350729 b1 with b1|b1
            · exact leaf102_23 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord1_6
            · exact leaf102_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
        · rcases cut 371174 b1 with b1|b1
          · exact leaf102_26 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord1_6 ord3_4
          · rcases cut 303939 b5 with b5|b5
            · rcases cut 106624 b14 with b14|b14
              · exact leaf102_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
              · exact leaf102_30 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_6 ord3_4
            · rcases cut 301303 b6 with b6|b6
              · rcases cut 343832 b2 with b2|b2
                · exact leaf102_33 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                · exact leaf102_34 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord3_4
              · rcases cut 149202 b12 with b12|b12
                · exact leaf102_36 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_6 ord3_4
                · exact leaf102_37 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_6 ord3_4
    · rcases cut 346043 b1 with b1|b1
      · exact leaf102_39 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord1_6 ord3_4
      · rcases cut 130194 b10 with b10|b10
        · rcases cut 145632 b11 with b11|b11
          · exact leaf102_42 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
          · rcases cut 127771 b12 with b12|b12
            · exact leaf102_44 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5 ord1_6 ord3_4
            · exact leaf102_45 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_5 ord3_4
        · rcases cut 135970 b3 with b3|b3
          · exact leaf102_47 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_5 ord1_6 ord3_4
          · exact leaf102_48 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
  · rcases cut 134664 b3 with b3|b3
    · rcases cut 139816 b11 with b11|b11
      · rcases cut 144381 b10 with b10|b10
        · exact leaf102_52 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
        · exact leaf102_53 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
      · rcases cut 340710 b6 with b6|b6
        · rcases cut 118926 b13 with b13|b13
          · exact leaf102_56 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
          · exact leaf102_57 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord1_6 ord3_4
        · rcases cut 114682 b12 with b12|b12
          · rcases cut 115012 b10 with b10|b10
            · exact leaf102_60 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_5 ord1_6 ord3_4
            · exact leaf102_61 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_5 ord1_6 ord3_4
          · rcases cut 305124 b5 with b5|b5
            · exact leaf102_63 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_6 ord3_4
            · rcases cut 299893 b2 with b2|b2
              · exact leaf102_65 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_5 ord1_6 ord3_4
              · exact leaf102_66 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
    · rcases cut 331534 b1 with b1|b1
      · exact leaf102_68 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_5 ord1_6
      · rcases cut 124609 b11 with b11|b11
        · rcases cut 136211 b10 with b10|b10
          · rcases cut 134738 b13 with b13|b13
            · exact leaf102_72 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6
            · exact leaf102_73 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2 ord1_6
          · rcases cut 123445 b13 with b13|b13
            · exact leaf102_75 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_5 ord1_6 ord3_4
            · exact leaf102_76 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6 ord3_4
        · rcases cut 122286 b12 with b12|b12
          · rcases cut 122200 b10 with b10|b10
            · rcases cut 312669 b5 with b5|b5
              · exact leaf102_80 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
              · rcases cut 306650 b6 with b6|b6
                · exact leaf102_82 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5
                · exact leaf102_83 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5 ord1_6
            · rcases cut 129918 b13 with b13|b13
              · exact leaf102_85 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
              · exact leaf102_86 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · rcases cut 333578 b6 with b6|b6
            · rcases cut 312623 b5 with b5|b5
              · exact leaf102_89 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_2
              · rcases cut 310840 b2 with b2|b2
                · exact leaf102_91 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                · exact leaf102_92 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_5
            · rcases cut 308251 b5 with b5|b5
              · rcases cut 317394 b2 with b2|b2
                · exact leaf102_95 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_6 ord3_4
                · exact leaf102_96 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6 ord3_4
              · rcases cut 308293 b2 with b2|b2
                · rcases cut 160437 b11 with b11|b11
                  · exact leaf102_99 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                  · exact leaf102_100 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
                · rcases cut 151568 b12 with b12|b12
                  · exact leaf102_102 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord0_9 ord1_2 ord1_6
                  · exact leaf102_103 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14

end
end MorseAnd2DLJ.Six.Replay
