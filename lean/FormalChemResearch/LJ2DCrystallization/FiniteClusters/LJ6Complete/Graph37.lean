module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Cells37_8

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 32768


theorem exclude37 (Y : Config 2 6) (hy : GlobalMinimizer (ljEnergy 2 6) Y)
    (hm : mask Y = 37) : False := by
  obtain ⟨X,h,p,l0,l1,l2,l3⟩ := choose Y hy 37 hm 0 2 0 4 0 1 0 1
  have c := context X h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩ := readMask X p
  have b0 := big (lj6_global_minimizer_bounds X h 0 1 (by decide))
    (by have l := e0.symm.trans (show bit 37 0 = true by decide)
        simpa [edge] using l)
  have b1 := small (lj6_global_minimizer_bounds X h 0 2 (by decide)).1
    (by have l := e1.symm.trans (show bit 37 1 = false by decide)
        simpa [edge] using l)
  have b2 := big (lj6_global_minimizer_bounds X h 0 3 (by decide))
    (by have l := e2.symm.trans (show bit 37 2 = true by decide)
        simpa [edge] using l)
  have b3 := small (lj6_global_minimizer_bounds X h 0 4 (by decide)).1
    (by have l := e3.symm.trans (show bit 37 3 = false by decide)
        simpa [edge] using l)
  have b4 := small (lj6_global_minimizer_bounds X h 0 5 (by decide)).1
    (by have l := e4.symm.trans (show bit 37 4 = false by decide)
        simpa [edge] using l)
  have b5 := big (lj6_global_minimizer_bounds X h 1 2 (by decide))
    (by have l := e5.symm.trans (show bit 37 5 = true by decide)
        simpa [edge] using l)
  have b6 := small (lj6_global_minimizer_bounds X h 1 3 (by decide)).1
    (by have l := e6.symm.trans (show bit 37 6 = false by decide)
        simpa [edge] using l)
  have b7 := small (lj6_global_minimizer_bounds X h 1 4 (by decide)).1
    (by have l := e7.symm.trans (show bit 37 7 = false by decide)
        simpa [edge] using l)
  have b8 := small (lj6_global_minimizer_bounds X h 1 5 (by decide)).1
    (by have l := e8.symm.trans (show bit 37 8 = false by decide)
        simpa [edge] using l)
  have b9 := small (lj6_global_minimizer_bounds X h 2 3 (by decide)).1
    (by have l := e9.symm.trans (show bit 37 9 = false by decide)
        simpa [edge] using l)
  have b10 := small (lj6_global_minimizer_bounds X h 2 4 (by decide)).1
    (by have l := e10.symm.trans (show bit 37 10 = false by decide)
        simpa [edge] using l)
  have b11 := small (lj6_global_minimizer_bounds X h 2 5 (by decide)).1
    (by have l := e11.symm.trans (show bit 37 11 = false by decide)
        simpa [edge] using l)
  have b12 := small (lj6_global_minimizer_bounds X h 3 4 (by decide)).1
    (by have l := e12.symm.trans (show bit 37 12 = false by decide)
        simpa [edge] using l)
  have b13 := small (lj6_global_minimizer_bounds X h 3 5 (by decide)).1
    (by have l := e13.symm.trans (show bit 37 13 = false by decide)
        simpa [edge] using l)
  have b14 := small (lj6_global_minimizer_bounds X h 4 5 (by decide)).1
    (by have l := e14.symm.trans (show bit 37 14 = false by decide)
        simpa [edge] using l)
  have ord1_6 : 0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ ((Equiv.swap 2 3).trans (Equiv.swap 0 1))) = 37 := by
      change code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 2 4) (edge X 2 5) (edge X 4 5) = 37
      rw [flip X 0 1,flip X 2 3,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l0 ((Equiv.swap 2 3).trans (Equiv.swap 0 1)) pm
    change (sqDist X 1 3) ≤ (sqDist X 0 2) at t
    norm_num [eval]
    linarith only [t]
  have ord3_4 : 0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
    have pm : mask (X ∘ (Equiv.swap 4 5)) = 37 := by
      change code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 3 5) (edge X 3 4) (edge X 5 4) = 37
      rw [flip X 4 5,← e0,← e1,← e2,← e3,← e4,← e5,← e6,← e7,← e8,← e9,← e10,← e11,← e12,← e13,← e14]
      decide
    have t := l1 (Equiv.swap 4 5) pm rfl
    change (sqDist X 0 5) ≤ (sqDist X 0 4) at t
    norm_num [eval]
    linarith only [t]
  rcases cut 125677 b13 with b13|b13
  · rcases cut 126394 b10 with b10|b10
    · rcases cut 127975 b11 with b11|b11
      · rcases cut 125779 b14 with b14|b14
        · exact leaf37_5 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
        · rcases cut 124052 b1 with b1|b1
          · exact leaf37_7 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · exact leaf37_8 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
      · rcases cut 155845 b3 with b3|b3
        · rcases cut 155513 b1 with b1|b1
          · exact leaf37_11 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · exact leaf37_12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 120366 b14 with b14|b14
          · rcases cut 127444 b12 with b12|b12
            · exact leaf37_15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
            · exact leaf37_16 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · rcases cut 142624 b8 with b8|b8
            · exact leaf37_18 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_19 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
    · rcases cut 135100 b12 with b12|b12
      · rcases cut 121973 b14 with b14|b14
        · exact leaf37_22 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 132188 b7 with b7|b7
          · exact leaf37_24 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · exact leaf37_25 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
      · rcases cut 148761 b9 with b9|b9
        · rcases cut 120151 b11 with b11|b11
          · exact leaf37_28 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · exact leaf37_29 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 123060 b8 with b8|b8
          · rcases cut 120133 b7 with b7|b7
            · exact leaf37_32 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_33 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · rcases cut 329542 b5 with b5|b5
            · exact leaf37_35 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · rcases cut 109783 b14 with b14|b14
              · exact leaf37_37 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
              · exact leaf37_38 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
  · rcases cut 129525 b11 with b11|b11
    · rcases cut 126753 b10 with b10|b10
      · rcases cut 122558 b14 with b14|b14
        · exact leaf37_42 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 128889 b1 with b1|b1
          · exact leaf37_44 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · exact leaf37_45 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
      · rcases cut 133854 b1 with b1|b1
        · rcases cut 138578 b12 with b12|b12
          · rcases cut 137642 b7 with b7|b7
            · exact leaf37_49 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_50 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · rcases cut 145010 b8 with b8|b8
            · exact leaf37_52 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_53 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 157662 b8 with b8|b8
          · rcases cut 130997 b7 with b7|b7
            · exact leaf37_56 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_57 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · rcases cut 127594 b3 with b3|b3
            · exact leaf37_59 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_60 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
    · rcases cut 138291 b9 with b9|b9
      · rcases cut 123680 b10 with b10|b10
        · rcases cut 125121 b12 with b12|b12
          · exact leaf37_64 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · rcases cut 174330 b1 with b1|b1
            · exact leaf37_66 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_67 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
        · rcases cut 134768 b8 with b8|b8
          · rcases cut 125353 b12 with b12|b12
            · exact leaf37_70 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_71 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
          · rcases cut 155905 b3 with b3|b3
            · exact leaf37_73 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_74 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
      · rcases cut 126176 b3 with b3|b3
        · rcases cut 112015 b10 with b10|b10
          · rcases cut 122488 b1 with b1|b1
            · exact leaf37_78 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_79 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
          · rcases cut 118717 b1 with b1|b1
            · exact leaf37_81 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · exact leaf37_82 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
        · rcases cut 321446 b2 with b2|b2
          · rcases cut 114615 b14 with b14|b14
            · exact leaf37_85 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · rcases cut 138378 b7 with b7|b7
              · exact leaf37_87 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
              · exact leaf37_88 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
          · rcases cut 113645 b7 with b7|b7
            · rcases cut 117713 b8 with b8|b8
              · rcases cut 112579 b12 with b12|b12
                · exact leaf37_92 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                · exact leaf37_93 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6
              · rcases cut 336058 b0 with b0|b0
                · exact leaf37_95 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                · rcases cut 110223 b12 with b12|b12
                  · exact leaf37_97 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                  · exact leaf37_98 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
            · rcases cut 317520 b0 with b0|b0
              · rcases cut 110187 b14 with b14|b14
                · exact leaf37_101 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                · exact leaf37_102 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
              · rcases cut 317614 b5 with b5|b5
                · rcases cut 114592 b14 with b14|b14
                  · exact leaf37_105 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord3_4
                  · exact leaf37_106 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                · rcases cut 139496 b7 with b7|b7
                  · rcases cut 118530 b8 with b8|b8
                    · exact leaf37_109 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                    · exact leaf37_110 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                  · rcases cut 107713 b14 with b14|b14
                    · exact leaf37_112 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4
                    · exact leaf37_113 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 ord1_6 ord3_4

end
end MorseAnd2DLJ.Six.Replay
