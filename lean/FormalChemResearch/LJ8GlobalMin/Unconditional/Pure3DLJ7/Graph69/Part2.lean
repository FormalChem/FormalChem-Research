module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Tensor
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Check
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Units
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph69.Part1

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters MorseAnd2DLJ.Pilot
namespace Pure3DLJ7.Replay
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000 in
theorem exclude69 {X : Config 7} (c : Context X (-1650538416801))
    (b0 : Range 196000 600000 (sqDist X 0 1))
    (b1 : Range 73000 196000 (sqDist X 0 2))
    (b2 : Range 196000 600000 (sqDist X 0 3))
    (b3 : Range 73000 196000 (sqDist X 0 4))
    (b4 : Range 73000 196000 (sqDist X 0 5))
    (b5 : Range 73000 196000 (sqDist X 0 6))
    (b6 : Range 196000 600000 (sqDist X 1 2))
    (b7 : Range 73000 196000 (sqDist X 1 3))
    (b8 : Range 73000 196000 (sqDist X 1 4))
    (b9 : Range 73000 196000 (sqDist X 1 5))
    (b10 : Range 73000 196000 (sqDist X 1 6))
    (b11 : Range 73000 196000 (sqDist X 2 3))
    (b12 : Range 73000 196000 (sqDist X 2 4))
    (b13 : Range 73000 196000 (sqDist X 2 5))
    (b14 : Range 73000 196000 (sqDist X 2 6))
    (b15 : Range 73000 196000 (sqDist X 3 4))
    (b16 : Range 73000 196000 (sqDist X 3 5))
    (b17 : Range 73000 196000 (sqDist X 3 6))
    (b18 : Range 73000 196000 (sqDist X 4 5))
    (b19 : Range 73000 196000 (sqDist X 4 6))
    (b20 : Range 73000 196000 (sqDist X 5 6))
    : False := by
  rcases cut 276000 b0 with b0|b0
  · rcases cut 134500 b18 with b18|b18
    · rcases cut 134500 b19 with b19|b19
      · rcases cut 134500 b20 with b20|b20
        · exact leaf69aaaa c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
        · exact leaf69aaab c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
      · exact leaf69aab c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
    · exact leaf69ab c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  · rcases cut 134500 b18 with b18|b18
    · rcases cut 134500 b15 with b15|b15
      · rcases cut 134500 b16 with b16|b16
        · exact leaf69baaa c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
        · exact leaf69baab c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
      · exact leaf69bab c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
    · exact leaf69bb c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
end
end Pure3DLJ7.Replay

