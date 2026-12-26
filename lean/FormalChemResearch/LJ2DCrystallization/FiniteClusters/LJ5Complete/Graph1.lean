module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_0
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_1
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_2
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_3
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_4
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_5
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_6
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_7
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_8
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_9
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_10
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Leaf1_11

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem graph1 {X : Config 2 5} (h : Context X)
    (b0 : Range 269100 529400 (sqDist X 0 1))
    (b1 : Range 80066 269101 (sqDist X 0 2))
    (b2 : Range 80066 269101 (sqDist X 0 3))
    (b3 : Range 80066 269101 (sqDist X 0 4))
    (b4 : Range 80066 269101 (sqDist X 1 2))
    (b5 : Range 80066 269101 (sqDist X 1 3))
    (b6 : Range 80066 269101 (sqDist X 1 4))
    (b7 : Range 80066 269101 (sqDist X 2 3))
    (b8 : Range 80066 269101 (sqDist X 2 4))
    (b9 : Range 80066 269101 (sqDist X 3 4))
    (o12 : (sqDist X 0 3) ≤ (sqDist X 0 2))
    (o13 : (sqDist X 0 4) ≤ (sqDist X 0 2))
    (o14 : (sqDist X 1 2) ≤ (sqDist X 0 2))
    (o15 : (sqDist X 1 3) ≤ (sqDist X 0 2))
    (o16 : (sqDist X 1 4) ≤ (sqDist X 0 2))
    (o23 : (sqDist X 0 4) ≤ (sqDist X 0 3)) : False := by
  rcases cut 114093 b9 with b9|b9
  · rcases cut 114093 b7 with b7|b7
    · rcases cut 137713 b5 with b5|b5
      · exact leaf1_0 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o14 o16 o23
      · exact leaf1_1 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o14 o15 o23
    · rcases cut 203384 b1 with b1|b1
      · exact leaf1_2 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o13 o14 o15 o16 o23
      · rcases cut 136210 b6 with b6|b6
        · exact leaf1_3 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o23
        · exact leaf1_4 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o23
  · rcases cut 162048 b1 with b1|b1
    · exact leaf1_5 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o13 o14 o15 o16 o23
    · rcases cut 114093 b7 with b7|b7
      · rcases cut 148044 b5 with b5|b5
        · exact leaf1_6 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o14 o16 o23
        · rcases cut 115184 b8 with b8|b8
          · exact leaf1_7 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
          · exact leaf1_8 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
      · rcases cut 151721 b6 with b6|b6
        · rcases cut 158875 b5 with b5|b5
          · exact leaf1_9 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 o12 o14 o23
          · exact leaf1_10 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
        · exact leaf1_11 h b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

end
end MorseAnd2DLJ.Five.Replay
