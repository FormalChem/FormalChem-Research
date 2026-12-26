module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_8
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_9
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_10
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_11
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_12
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_13
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_14
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf3_15

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem graph3 {X : Config 2 5} (h : Context X)
    (b0 : Range 269100 529400 (sqDist X 0 1))
    (b1 : Range 269100 529400 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 269101 (sqDist X 1 4))
    (b7 : Range 80066 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 80066 269101 (sqDist X 3 4))
    (o01 : (sqDist X 0 2) ≤ (sqDist X 0 1))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  rcases cut 125234 b6 with b6|b6
  · rcases cut 129846 b8 with b8|b8
    · rcases cut 159974 b5 with b5|b5
      · exact leaf3_0 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
      · exact leaf3_1 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    · rcases cut 160414 b8 with b8|b8
      · rcases cut 171170 b5 with b5|b5
        · exact leaf3_2 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
        · exact leaf3_3 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      · rcases cut 321922 b1 with b1|b1
        · exact leaf3_4 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
        · exact leaf3_5 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
  · rcases cut 330321 b0 with b0|b0
    · rcases cut 123224 b7 with b7|b7
      · exact leaf3_6 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
      · rcases cut 155052 b7 with b7|b7
        · exact leaf3_7 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
        · exact leaf3_8 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
    · rcases cut 156485 b6 with b6|b6
      · rcases cut 119175 b8 with b8|b8
        · exact leaf3_9 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
        · exact leaf3_10 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
      · rcases cut 315947 b1 with b1|b1
        · rcases cut 195443 b6 with b6|b6
          · exact leaf3_11 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o23
          · rcases cut 366274 b0 with b0|b0
            · exact leaf3_12 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
            · exact leaf3_13 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o23
        · rcases cut 189787 b6 with b6|b6
          · exact leaf3_14 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o01 o23
          · exact leaf3_15 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

end
end MorseAnd2DLJ.Five.Replay
