module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.StationarySeparation

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay
noncomputable section
set_option maxRecDepth 32768

-- Upper triangular part of (1,q)(1,q)ᵀ, with lexicographically ordered edges.
def lift (X : Config 8) : List ℝ := [
    1*1, 1*(sqDist X 0 1), 1*(sqDist X 0 2), 1*(sqDist X 0 3), 1*(sqDist X 0 4),
    1*(sqDist X 0 5), 1*(sqDist X 0 6), 1*(sqDist X 0 7), 1*(sqDist X 1 2), 1*(sqDist X 1 3),
    1*(sqDist X 1 4), 1*(sqDist X 1 5), 1*(sqDist X 1 6), 1*(sqDist X 1 7), 1*(sqDist X 2 3),
    1*(sqDist X 2 4), 1*(sqDist X 2 5), 1*(sqDist X 2 6), 1*(sqDist X 2 7), 1*(sqDist X 3 4),
    1*(sqDist X 3 5), 1*(sqDist X 3 6), 1*(sqDist X 3 7), 1*(sqDist X 4 5), 1*(sqDist X 4 6),
    1*(sqDist X 4 7), 1*(sqDist X 5 6), 1*(sqDist X 5 7), 1*(sqDist X 6 7), (sqDist X 0 1)*(sqDist X 0 1),
    (sqDist X 0 1)*(sqDist X 0 2), (sqDist X 0 1)*(sqDist X 0 3), (sqDist X 0 1)*(sqDist X 0 4), (sqDist X 0 1)*(sqDist X 0 5), (sqDist X 0 1)*(sqDist X 0 6),
    (sqDist X 0 1)*(sqDist X 0 7), (sqDist X 0 1)*(sqDist X 1 2), (sqDist X 0 1)*(sqDist X 1 3), (sqDist X 0 1)*(sqDist X 1 4), (sqDist X 0 1)*(sqDist X 1 5),
    (sqDist X 0 1)*(sqDist X 1 6), (sqDist X 0 1)*(sqDist X 1 7), (sqDist X 0 1)*(sqDist X 2 3), (sqDist X 0 1)*(sqDist X 2 4), (sqDist X 0 1)*(sqDist X 2 5),
    (sqDist X 0 1)*(sqDist X 2 6), (sqDist X 0 1)*(sqDist X 2 7), (sqDist X 0 1)*(sqDist X 3 4), (sqDist X 0 1)*(sqDist X 3 5), (sqDist X 0 1)*(sqDist X 3 6),
    (sqDist X 0 1)*(sqDist X 3 7), (sqDist X 0 1)*(sqDist X 4 5), (sqDist X 0 1)*(sqDist X 4 6), (sqDist X 0 1)*(sqDist X 4 7), (sqDist X 0 1)*(sqDist X 5 6),
    (sqDist X 0 1)*(sqDist X 5 7), (sqDist X 0 1)*(sqDist X 6 7), (sqDist X 0 2)*(sqDist X 0 2), (sqDist X 0 2)*(sqDist X 0 3), (sqDist X 0 2)*(sqDist X 0 4),
    (sqDist X 0 2)*(sqDist X 0 5), (sqDist X 0 2)*(sqDist X 0 6), (sqDist X 0 2)*(sqDist X 0 7), (sqDist X 0 2)*(sqDist X 1 2), (sqDist X 0 2)*(sqDist X 1 3),
    (sqDist X 0 2)*(sqDist X 1 4), (sqDist X 0 2)*(sqDist X 1 5), (sqDist X 0 2)*(sqDist X 1 6), (sqDist X 0 2)*(sqDist X 1 7), (sqDist X 0 2)*(sqDist X 2 3),
    (sqDist X 0 2)*(sqDist X 2 4), (sqDist X 0 2)*(sqDist X 2 5), (sqDist X 0 2)*(sqDist X 2 6), (sqDist X 0 2)*(sqDist X 2 7), (sqDist X 0 2)*(sqDist X 3 4),
    (sqDist X 0 2)*(sqDist X 3 5), (sqDist X 0 2)*(sqDist X 3 6), (sqDist X 0 2)*(sqDist X 3 7), (sqDist X 0 2)*(sqDist X 4 5), (sqDist X 0 2)*(sqDist X 4 6),
    (sqDist X 0 2)*(sqDist X 4 7), (sqDist X 0 2)*(sqDist X 5 6), (sqDist X 0 2)*(sqDist X 5 7), (sqDist X 0 2)*(sqDist X 6 7), (sqDist X 0 3)*(sqDist X 0 3),
    (sqDist X 0 3)*(sqDist X 0 4), (sqDist X 0 3)*(sqDist X 0 5), (sqDist X 0 3)*(sqDist X 0 6), (sqDist X 0 3)*(sqDist X 0 7), (sqDist X 0 3)*(sqDist X 1 2),
    (sqDist X 0 3)*(sqDist X 1 3), (sqDist X 0 3)*(sqDist X 1 4), (sqDist X 0 3)*(sqDist X 1 5), (sqDist X 0 3)*(sqDist X 1 6), (sqDist X 0 3)*(sqDist X 1 7),
    (sqDist X 0 3)*(sqDist X 2 3), (sqDist X 0 3)*(sqDist X 2 4), (sqDist X 0 3)*(sqDist X 2 5), (sqDist X 0 3)*(sqDist X 2 6), (sqDist X 0 3)*(sqDist X 2 7),
    (sqDist X 0 3)*(sqDist X 3 4), (sqDist X 0 3)*(sqDist X 3 5), (sqDist X 0 3)*(sqDist X 3 6), (sqDist X 0 3)*(sqDist X 3 7), (sqDist X 0 3)*(sqDist X 4 5),
    (sqDist X 0 3)*(sqDist X 4 6), (sqDist X 0 3)*(sqDist X 4 7), (sqDist X 0 3)*(sqDist X 5 6), (sqDist X 0 3)*(sqDist X 5 7), (sqDist X 0 3)*(sqDist X 6 7),
    (sqDist X 0 4)*(sqDist X 0 4), (sqDist X 0 4)*(sqDist X 0 5), (sqDist X 0 4)*(sqDist X 0 6), (sqDist X 0 4)*(sqDist X 0 7), (sqDist X 0 4)*(sqDist X 1 2),
    (sqDist X 0 4)*(sqDist X 1 3), (sqDist X 0 4)*(sqDist X 1 4), (sqDist X 0 4)*(sqDist X 1 5), (sqDist X 0 4)*(sqDist X 1 6), (sqDist X 0 4)*(sqDist X 1 7),
    (sqDist X 0 4)*(sqDist X 2 3), (sqDist X 0 4)*(sqDist X 2 4), (sqDist X 0 4)*(sqDist X 2 5), (sqDist X 0 4)*(sqDist X 2 6), (sqDist X 0 4)*(sqDist X 2 7),
    (sqDist X 0 4)*(sqDist X 3 4), (sqDist X 0 4)*(sqDist X 3 5), (sqDist X 0 4)*(sqDist X 3 6), (sqDist X 0 4)*(sqDist X 3 7), (sqDist X 0 4)*(sqDist X 4 5),
    (sqDist X 0 4)*(sqDist X 4 6), (sqDist X 0 4)*(sqDist X 4 7), (sqDist X 0 4)*(sqDist X 5 6), (sqDist X 0 4)*(sqDist X 5 7), (sqDist X 0 4)*(sqDist X 6 7),
    (sqDist X 0 5)*(sqDist X 0 5), (sqDist X 0 5)*(sqDist X 0 6), (sqDist X 0 5)*(sqDist X 0 7), (sqDist X 0 5)*(sqDist X 1 2), (sqDist X 0 5)*(sqDist X 1 3),
    (sqDist X 0 5)*(sqDist X 1 4), (sqDist X 0 5)*(sqDist X 1 5), (sqDist X 0 5)*(sqDist X 1 6), (sqDist X 0 5)*(sqDist X 1 7), (sqDist X 0 5)*(sqDist X 2 3),
    (sqDist X 0 5)*(sqDist X 2 4), (sqDist X 0 5)*(sqDist X 2 5), (sqDist X 0 5)*(sqDist X 2 6), (sqDist X 0 5)*(sqDist X 2 7), (sqDist X 0 5)*(sqDist X 3 4),
    (sqDist X 0 5)*(sqDist X 3 5), (sqDist X 0 5)*(sqDist X 3 6), (sqDist X 0 5)*(sqDist X 3 7), (sqDist X 0 5)*(sqDist X 4 5), (sqDist X 0 5)*(sqDist X 4 6),
    (sqDist X 0 5)*(sqDist X 4 7), (sqDist X 0 5)*(sqDist X 5 6), (sqDist X 0 5)*(sqDist X 5 7), (sqDist X 0 5)*(sqDist X 6 7), (sqDist X 0 6)*(sqDist X 0 6),
    (sqDist X 0 6)*(sqDist X 0 7), (sqDist X 0 6)*(sqDist X 1 2), (sqDist X 0 6)*(sqDist X 1 3), (sqDist X 0 6)*(sqDist X 1 4), (sqDist X 0 6)*(sqDist X 1 5),
    (sqDist X 0 6)*(sqDist X 1 6), (sqDist X 0 6)*(sqDist X 1 7), (sqDist X 0 6)*(sqDist X 2 3), (sqDist X 0 6)*(sqDist X 2 4), (sqDist X 0 6)*(sqDist X 2 5),
    (sqDist X 0 6)*(sqDist X 2 6), (sqDist X 0 6)*(sqDist X 2 7), (sqDist X 0 6)*(sqDist X 3 4), (sqDist X 0 6)*(sqDist X 3 5), (sqDist X 0 6)*(sqDist X 3 6),
    (sqDist X 0 6)*(sqDist X 3 7), (sqDist X 0 6)*(sqDist X 4 5), (sqDist X 0 6)*(sqDist X 4 6), (sqDist X 0 6)*(sqDist X 4 7), (sqDist X 0 6)*(sqDist X 5 6),
    (sqDist X 0 6)*(sqDist X 5 7), (sqDist X 0 6)*(sqDist X 6 7), (sqDist X 0 7)*(sqDist X 0 7), (sqDist X 0 7)*(sqDist X 1 2), (sqDist X 0 7)*(sqDist X 1 3),
    (sqDist X 0 7)*(sqDist X 1 4), (sqDist X 0 7)*(sqDist X 1 5), (sqDist X 0 7)*(sqDist X 1 6), (sqDist X 0 7)*(sqDist X 1 7), (sqDist X 0 7)*(sqDist X 2 3),
    (sqDist X 0 7)*(sqDist X 2 4), (sqDist X 0 7)*(sqDist X 2 5), (sqDist X 0 7)*(sqDist X 2 6), (sqDist X 0 7)*(sqDist X 2 7), (sqDist X 0 7)*(sqDist X 3 4),
    (sqDist X 0 7)*(sqDist X 3 5), (sqDist X 0 7)*(sqDist X 3 6), (sqDist X 0 7)*(sqDist X 3 7), (sqDist X 0 7)*(sqDist X 4 5), (sqDist X 0 7)*(sqDist X 4 6),
    (sqDist X 0 7)*(sqDist X 4 7), (sqDist X 0 7)*(sqDist X 5 6), (sqDist X 0 7)*(sqDist X 5 7), (sqDist X 0 7)*(sqDist X 6 7), (sqDist X 1 2)*(sqDist X 1 2),
    (sqDist X 1 2)*(sqDist X 1 3), (sqDist X 1 2)*(sqDist X 1 4), (sqDist X 1 2)*(sqDist X 1 5), (sqDist X 1 2)*(sqDist X 1 6), (sqDist X 1 2)*(sqDist X 1 7),
    (sqDist X 1 2)*(sqDist X 2 3), (sqDist X 1 2)*(sqDist X 2 4), (sqDist X 1 2)*(sqDist X 2 5), (sqDist X 1 2)*(sqDist X 2 6), (sqDist X 1 2)*(sqDist X 2 7),
    (sqDist X 1 2)*(sqDist X 3 4), (sqDist X 1 2)*(sqDist X 3 5), (sqDist X 1 2)*(sqDist X 3 6), (sqDist X 1 2)*(sqDist X 3 7), (sqDist X 1 2)*(sqDist X 4 5),
    (sqDist X 1 2)*(sqDist X 4 6), (sqDist X 1 2)*(sqDist X 4 7), (sqDist X 1 2)*(sqDist X 5 6), (sqDist X 1 2)*(sqDist X 5 7), (sqDist X 1 2)*(sqDist X 6 7),
    (sqDist X 1 3)*(sqDist X 1 3), (sqDist X 1 3)*(sqDist X 1 4), (sqDist X 1 3)*(sqDist X 1 5), (sqDist X 1 3)*(sqDist X 1 6), (sqDist X 1 3)*(sqDist X 1 7),
    (sqDist X 1 3)*(sqDist X 2 3), (sqDist X 1 3)*(sqDist X 2 4), (sqDist X 1 3)*(sqDist X 2 5), (sqDist X 1 3)*(sqDist X 2 6), (sqDist X 1 3)*(sqDist X 2 7),
    (sqDist X 1 3)*(sqDist X 3 4), (sqDist X 1 3)*(sqDist X 3 5), (sqDist X 1 3)*(sqDist X 3 6), (sqDist X 1 3)*(sqDist X 3 7), (sqDist X 1 3)*(sqDist X 4 5),
    (sqDist X 1 3)*(sqDist X 4 6), (sqDist X 1 3)*(sqDist X 4 7), (sqDist X 1 3)*(sqDist X 5 6), (sqDist X 1 3)*(sqDist X 5 7), (sqDist X 1 3)*(sqDist X 6 7),
    (sqDist X 1 4)*(sqDist X 1 4), (sqDist X 1 4)*(sqDist X 1 5), (sqDist X 1 4)*(sqDist X 1 6), (sqDist X 1 4)*(sqDist X 1 7), (sqDist X 1 4)*(sqDist X 2 3),
    (sqDist X 1 4)*(sqDist X 2 4), (sqDist X 1 4)*(sqDist X 2 5), (sqDist X 1 4)*(sqDist X 2 6), (sqDist X 1 4)*(sqDist X 2 7), (sqDist X 1 4)*(sqDist X 3 4),
    (sqDist X 1 4)*(sqDist X 3 5), (sqDist X 1 4)*(sqDist X 3 6), (sqDist X 1 4)*(sqDist X 3 7), (sqDist X 1 4)*(sqDist X 4 5), (sqDist X 1 4)*(sqDist X 4 6),
    (sqDist X 1 4)*(sqDist X 4 7), (sqDist X 1 4)*(sqDist X 5 6), (sqDist X 1 4)*(sqDist X 5 7), (sqDist X 1 4)*(sqDist X 6 7), (sqDist X 1 5)*(sqDist X 1 5),
    (sqDist X 1 5)*(sqDist X 1 6), (sqDist X 1 5)*(sqDist X 1 7), (sqDist X 1 5)*(sqDist X 2 3), (sqDist X 1 5)*(sqDist X 2 4), (sqDist X 1 5)*(sqDist X 2 5),
    (sqDist X 1 5)*(sqDist X 2 6), (sqDist X 1 5)*(sqDist X 2 7), (sqDist X 1 5)*(sqDist X 3 4), (sqDist X 1 5)*(sqDist X 3 5), (sqDist X 1 5)*(sqDist X 3 6),
    (sqDist X 1 5)*(sqDist X 3 7), (sqDist X 1 5)*(sqDist X 4 5), (sqDist X 1 5)*(sqDist X 4 6), (sqDist X 1 5)*(sqDist X 4 7), (sqDist X 1 5)*(sqDist X 5 6),
    (sqDist X 1 5)*(sqDist X 5 7), (sqDist X 1 5)*(sqDist X 6 7), (sqDist X 1 6)*(sqDist X 1 6), (sqDist X 1 6)*(sqDist X 1 7), (sqDist X 1 6)*(sqDist X 2 3),
    (sqDist X 1 6)*(sqDist X 2 4), (sqDist X 1 6)*(sqDist X 2 5), (sqDist X 1 6)*(sqDist X 2 6), (sqDist X 1 6)*(sqDist X 2 7), (sqDist X 1 6)*(sqDist X 3 4),
    (sqDist X 1 6)*(sqDist X 3 5), (sqDist X 1 6)*(sqDist X 3 6), (sqDist X 1 6)*(sqDist X 3 7), (sqDist X 1 6)*(sqDist X 4 5), (sqDist X 1 6)*(sqDist X 4 6),
    (sqDist X 1 6)*(sqDist X 4 7), (sqDist X 1 6)*(sqDist X 5 6), (sqDist X 1 6)*(sqDist X 5 7), (sqDist X 1 6)*(sqDist X 6 7), (sqDist X 1 7)*(sqDist X 1 7),
    (sqDist X 1 7)*(sqDist X 2 3), (sqDist X 1 7)*(sqDist X 2 4), (sqDist X 1 7)*(sqDist X 2 5), (sqDist X 1 7)*(sqDist X 2 6), (sqDist X 1 7)*(sqDist X 2 7),
    (sqDist X 1 7)*(sqDist X 3 4), (sqDist X 1 7)*(sqDist X 3 5), (sqDist X 1 7)*(sqDist X 3 6), (sqDist X 1 7)*(sqDist X 3 7), (sqDist X 1 7)*(sqDist X 4 5),
    (sqDist X 1 7)*(sqDist X 4 6), (sqDist X 1 7)*(sqDist X 4 7), (sqDist X 1 7)*(sqDist X 5 6), (sqDist X 1 7)*(sqDist X 5 7), (sqDist X 1 7)*(sqDist X 6 7),
    (sqDist X 2 3)*(sqDist X 2 3), (sqDist X 2 3)*(sqDist X 2 4), (sqDist X 2 3)*(sqDist X 2 5), (sqDist X 2 3)*(sqDist X 2 6), (sqDist X 2 3)*(sqDist X 2 7),
    (sqDist X 2 3)*(sqDist X 3 4), (sqDist X 2 3)*(sqDist X 3 5), (sqDist X 2 3)*(sqDist X 3 6), (sqDist X 2 3)*(sqDist X 3 7), (sqDist X 2 3)*(sqDist X 4 5),
    (sqDist X 2 3)*(sqDist X 4 6), (sqDist X 2 3)*(sqDist X 4 7), (sqDist X 2 3)*(sqDist X 5 6), (sqDist X 2 3)*(sqDist X 5 7), (sqDist X 2 3)*(sqDist X 6 7),
    (sqDist X 2 4)*(sqDist X 2 4), (sqDist X 2 4)*(sqDist X 2 5), (sqDist X 2 4)*(sqDist X 2 6), (sqDist X 2 4)*(sqDist X 2 7), (sqDist X 2 4)*(sqDist X 3 4),
    (sqDist X 2 4)*(sqDist X 3 5), (sqDist X 2 4)*(sqDist X 3 6), (sqDist X 2 4)*(sqDist X 3 7), (sqDist X 2 4)*(sqDist X 4 5), (sqDist X 2 4)*(sqDist X 4 6),
    (sqDist X 2 4)*(sqDist X 4 7), (sqDist X 2 4)*(sqDist X 5 6), (sqDist X 2 4)*(sqDist X 5 7), (sqDist X 2 4)*(sqDist X 6 7), (sqDist X 2 5)*(sqDist X 2 5),
    (sqDist X 2 5)*(sqDist X 2 6), (sqDist X 2 5)*(sqDist X 2 7), (sqDist X 2 5)*(sqDist X 3 4), (sqDist X 2 5)*(sqDist X 3 5), (sqDist X 2 5)*(sqDist X 3 6),
    (sqDist X 2 5)*(sqDist X 3 7), (sqDist X 2 5)*(sqDist X 4 5), (sqDist X 2 5)*(sqDist X 4 6), (sqDist X 2 5)*(sqDist X 4 7), (sqDist X 2 5)*(sqDist X 5 6),
    (sqDist X 2 5)*(sqDist X 5 7), (sqDist X 2 5)*(sqDist X 6 7), (sqDist X 2 6)*(sqDist X 2 6), (sqDist X 2 6)*(sqDist X 2 7), (sqDist X 2 6)*(sqDist X 3 4),
    (sqDist X 2 6)*(sqDist X 3 5), (sqDist X 2 6)*(sqDist X 3 6), (sqDist X 2 6)*(sqDist X 3 7), (sqDist X 2 6)*(sqDist X 4 5), (sqDist X 2 6)*(sqDist X 4 6),
    (sqDist X 2 6)*(sqDist X 4 7), (sqDist X 2 6)*(sqDist X 5 6), (sqDist X 2 6)*(sqDist X 5 7), (sqDist X 2 6)*(sqDist X 6 7), (sqDist X 2 7)*(sqDist X 2 7),
    (sqDist X 2 7)*(sqDist X 3 4), (sqDist X 2 7)*(sqDist X 3 5), (sqDist X 2 7)*(sqDist X 3 6), (sqDist X 2 7)*(sqDist X 3 7), (sqDist X 2 7)*(sqDist X 4 5),
    (sqDist X 2 7)*(sqDist X 4 6), (sqDist X 2 7)*(sqDist X 4 7), (sqDist X 2 7)*(sqDist X 5 6), (sqDist X 2 7)*(sqDist X 5 7), (sqDist X 2 7)*(sqDist X 6 7),
    (sqDist X 3 4)*(sqDist X 3 4), (sqDist X 3 4)*(sqDist X 3 5), (sqDist X 3 4)*(sqDist X 3 6), (sqDist X 3 4)*(sqDist X 3 7), (sqDist X 3 4)*(sqDist X 4 5),
    (sqDist X 3 4)*(sqDist X 4 6), (sqDist X 3 4)*(sqDist X 4 7), (sqDist X 3 4)*(sqDist X 5 6), (sqDist X 3 4)*(sqDist X 5 7), (sqDist X 3 4)*(sqDist X 6 7),
    (sqDist X 3 5)*(sqDist X 3 5), (sqDist X 3 5)*(sqDist X 3 6), (sqDist X 3 5)*(sqDist X 3 7), (sqDist X 3 5)*(sqDist X 4 5), (sqDist X 3 5)*(sqDist X 4 6),
    (sqDist X 3 5)*(sqDist X 4 7), (sqDist X 3 5)*(sqDist X 5 6), (sqDist X 3 5)*(sqDist X 5 7), (sqDist X 3 5)*(sqDist X 6 7), (sqDist X 3 6)*(sqDist X 3 6),
    (sqDist X 3 6)*(sqDist X 3 7), (sqDist X 3 6)*(sqDist X 4 5), (sqDist X 3 6)*(sqDist X 4 6), (sqDist X 3 6)*(sqDist X 4 7), (sqDist X 3 6)*(sqDist X 5 6),
    (sqDist X 3 6)*(sqDist X 5 7), (sqDist X 3 6)*(sqDist X 6 7), (sqDist X 3 7)*(sqDist X 3 7), (sqDist X 3 7)*(sqDist X 4 5), (sqDist X 3 7)*(sqDist X 4 6),
    (sqDist X 3 7)*(sqDist X 4 7), (sqDist X 3 7)*(sqDist X 5 6), (sqDist X 3 7)*(sqDist X 5 7), (sqDist X 3 7)*(sqDist X 6 7), (sqDist X 4 5)*(sqDist X 4 5),
    (sqDist X 4 5)*(sqDist X 4 6), (sqDist X 4 5)*(sqDist X 4 7), (sqDist X 4 5)*(sqDist X 5 6), (sqDist X 4 5)*(sqDist X 5 7), (sqDist X 4 5)*(sqDist X 6 7),
    (sqDist X 4 6)*(sqDist X 4 6), (sqDist X 4 6)*(sqDist X 4 7), (sqDist X 4 6)*(sqDist X 5 6), (sqDist X 4 6)*(sqDist X 5 7), (sqDist X 4 6)*(sqDist X 6 7),
    (sqDist X 4 7)*(sqDist X 4 7), (sqDist X 4 7)*(sqDist X 5 6), (sqDist X 4 7)*(sqDist X 5 7), (sqDist X 4 7)*(sqDist X 6 7), (sqDist X 5 6)*(sqDist X 5 6),
    (sqDist X 5 6)*(sqDist X 5 7), (sqDist X 5 6)*(sqDist X 6 7), (sqDist X 5 7)*(sqDist X 5 7), (sqDist X 5 7)*(sqDist X 6 7), (sqDist X 6 7)*(sqDist X 6 7)]

structure Form where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ
  v8 : ℤ
  v9 : ℤ
  v10 : ℤ
  v11 : ℤ
  v12 : ℤ
  v13 : ℤ
  v14 : ℤ
  v15 : ℤ
  v16 : ℤ
  v17 : ℤ
  v18 : ℤ
  v19 : ℤ
  v20 : ℤ
  v21 : ℤ
  v22 : ℤ
  v23 : ℤ
  v24 : ℤ
  v25 : ℤ
  v26 : ℤ
  v27 : ℤ
  v28 : ℤ

def eval (X : Config 8) (u : Form) : ℝ :=
  u.v0*1 +
  u.v1*(sqDist X 0 1) +
  u.v2*(sqDist X 0 2) +
  u.v3*(sqDist X 0 3) +
  u.v4*(sqDist X 0 4) +
  u.v5*(sqDist X 0 5) +
  u.v6*(sqDist X 0 6) +
  u.v7*(sqDist X 0 7) +
  u.v8*(sqDist X 1 2) +
  u.v9*(sqDist X 1 3) +
  u.v10*(sqDist X 1 4) +
  u.v11*(sqDist X 1 5) +
  u.v12*(sqDist X 1 6) +
  u.v13*(sqDist X 1 7) +
  u.v14*(sqDist X 2 3) +
  u.v15*(sqDist X 2 4) +
  u.v16*(sqDist X 2 5) +
  u.v17*(sqDist X 2 6) +
  u.v18*(sqDist X 2 7) +
  u.v19*(sqDist X 3 4) +
  u.v20*(sqDist X 3 5) +
  u.v21*(sqDist X 3 6) +
  u.v22*(sqDist X 3 7) +
  u.v23*(sqDist X 4 5) +
  u.v24*(sqDist X 4 6) +
  u.v25*(sqDist X 4 7) +
  u.v26*(sqDist X 5 6) +
  u.v27*(sqDist X 5 7) +
  u.v28*(sqDist X 6 7)

def prod (u v : Form) : Row := [
    u.v0*v.v0, u.v0*v.v1+u.v1*v.v0, u.v0*v.v2+u.v2*v.v0, u.v0*v.v3+u.v3*v.v0, u.v0*v.v4+u.v4*v.v0,
    u.v0*v.v5+u.v5*v.v0, u.v0*v.v6+u.v6*v.v0, u.v0*v.v7+u.v7*v.v0, u.v0*v.v8+u.v8*v.v0, u.v0*v.v9+u.v9*v.v0,
    u.v0*v.v10+u.v10*v.v0, u.v0*v.v11+u.v11*v.v0, u.v0*v.v12+u.v12*v.v0, u.v0*v.v13+u.v13*v.v0, u.v0*v.v14+u.v14*v.v0,
    u.v0*v.v15+u.v15*v.v0, u.v0*v.v16+u.v16*v.v0, u.v0*v.v17+u.v17*v.v0, u.v0*v.v18+u.v18*v.v0, u.v0*v.v19+u.v19*v.v0,
    u.v0*v.v20+u.v20*v.v0, u.v0*v.v21+u.v21*v.v0, u.v0*v.v22+u.v22*v.v0, u.v0*v.v23+u.v23*v.v0, u.v0*v.v24+u.v24*v.v0,
    u.v0*v.v25+u.v25*v.v0, u.v0*v.v26+u.v26*v.v0, u.v0*v.v27+u.v27*v.v0, u.v0*v.v28+u.v28*v.v0, u.v1*v.v1,
    u.v1*v.v2+u.v2*v.v1, u.v1*v.v3+u.v3*v.v1, u.v1*v.v4+u.v4*v.v1, u.v1*v.v5+u.v5*v.v1, u.v1*v.v6+u.v6*v.v1,
    u.v1*v.v7+u.v7*v.v1, u.v1*v.v8+u.v8*v.v1, u.v1*v.v9+u.v9*v.v1, u.v1*v.v10+u.v10*v.v1, u.v1*v.v11+u.v11*v.v1,
    u.v1*v.v12+u.v12*v.v1, u.v1*v.v13+u.v13*v.v1, u.v1*v.v14+u.v14*v.v1, u.v1*v.v15+u.v15*v.v1, u.v1*v.v16+u.v16*v.v1,
    u.v1*v.v17+u.v17*v.v1, u.v1*v.v18+u.v18*v.v1, u.v1*v.v19+u.v19*v.v1, u.v1*v.v20+u.v20*v.v1, u.v1*v.v21+u.v21*v.v1,
    u.v1*v.v22+u.v22*v.v1, u.v1*v.v23+u.v23*v.v1, u.v1*v.v24+u.v24*v.v1, u.v1*v.v25+u.v25*v.v1, u.v1*v.v26+u.v26*v.v1,
    u.v1*v.v27+u.v27*v.v1, u.v1*v.v28+u.v28*v.v1, u.v2*v.v2, u.v2*v.v3+u.v3*v.v2, u.v2*v.v4+u.v4*v.v2,
    u.v2*v.v5+u.v5*v.v2, u.v2*v.v6+u.v6*v.v2, u.v2*v.v7+u.v7*v.v2, u.v2*v.v8+u.v8*v.v2, u.v2*v.v9+u.v9*v.v2,
    u.v2*v.v10+u.v10*v.v2, u.v2*v.v11+u.v11*v.v2, u.v2*v.v12+u.v12*v.v2, u.v2*v.v13+u.v13*v.v2, u.v2*v.v14+u.v14*v.v2,
    u.v2*v.v15+u.v15*v.v2, u.v2*v.v16+u.v16*v.v2, u.v2*v.v17+u.v17*v.v2, u.v2*v.v18+u.v18*v.v2, u.v2*v.v19+u.v19*v.v2,
    u.v2*v.v20+u.v20*v.v2, u.v2*v.v21+u.v21*v.v2, u.v2*v.v22+u.v22*v.v2, u.v2*v.v23+u.v23*v.v2, u.v2*v.v24+u.v24*v.v2,
    u.v2*v.v25+u.v25*v.v2, u.v2*v.v26+u.v26*v.v2, u.v2*v.v27+u.v27*v.v2, u.v2*v.v28+u.v28*v.v2, u.v3*v.v3,
    u.v3*v.v4+u.v4*v.v3, u.v3*v.v5+u.v5*v.v3, u.v3*v.v6+u.v6*v.v3, u.v3*v.v7+u.v7*v.v3, u.v3*v.v8+u.v8*v.v3,
    u.v3*v.v9+u.v9*v.v3, u.v3*v.v10+u.v10*v.v3, u.v3*v.v11+u.v11*v.v3, u.v3*v.v12+u.v12*v.v3, u.v3*v.v13+u.v13*v.v3,
    u.v3*v.v14+u.v14*v.v3, u.v3*v.v15+u.v15*v.v3, u.v3*v.v16+u.v16*v.v3, u.v3*v.v17+u.v17*v.v3, u.v3*v.v18+u.v18*v.v3,
    u.v3*v.v19+u.v19*v.v3, u.v3*v.v20+u.v20*v.v3, u.v3*v.v21+u.v21*v.v3, u.v3*v.v22+u.v22*v.v3, u.v3*v.v23+u.v23*v.v3,
    u.v3*v.v24+u.v24*v.v3, u.v3*v.v25+u.v25*v.v3, u.v3*v.v26+u.v26*v.v3, u.v3*v.v27+u.v27*v.v3, u.v3*v.v28+u.v28*v.v3,
    u.v4*v.v4, u.v4*v.v5+u.v5*v.v4, u.v4*v.v6+u.v6*v.v4, u.v4*v.v7+u.v7*v.v4, u.v4*v.v8+u.v8*v.v4,
    u.v4*v.v9+u.v9*v.v4, u.v4*v.v10+u.v10*v.v4, u.v4*v.v11+u.v11*v.v4, u.v4*v.v12+u.v12*v.v4, u.v4*v.v13+u.v13*v.v4,
    u.v4*v.v14+u.v14*v.v4, u.v4*v.v15+u.v15*v.v4, u.v4*v.v16+u.v16*v.v4, u.v4*v.v17+u.v17*v.v4, u.v4*v.v18+u.v18*v.v4,
    u.v4*v.v19+u.v19*v.v4, u.v4*v.v20+u.v20*v.v4, u.v4*v.v21+u.v21*v.v4, u.v4*v.v22+u.v22*v.v4, u.v4*v.v23+u.v23*v.v4,
    u.v4*v.v24+u.v24*v.v4, u.v4*v.v25+u.v25*v.v4, u.v4*v.v26+u.v26*v.v4, u.v4*v.v27+u.v27*v.v4, u.v4*v.v28+u.v28*v.v4,
    u.v5*v.v5, u.v5*v.v6+u.v6*v.v5, u.v5*v.v7+u.v7*v.v5, u.v5*v.v8+u.v8*v.v5, u.v5*v.v9+u.v9*v.v5,
    u.v5*v.v10+u.v10*v.v5, u.v5*v.v11+u.v11*v.v5, u.v5*v.v12+u.v12*v.v5, u.v5*v.v13+u.v13*v.v5, u.v5*v.v14+u.v14*v.v5,
    u.v5*v.v15+u.v15*v.v5, u.v5*v.v16+u.v16*v.v5, u.v5*v.v17+u.v17*v.v5, u.v5*v.v18+u.v18*v.v5, u.v5*v.v19+u.v19*v.v5,
    u.v5*v.v20+u.v20*v.v5, u.v5*v.v21+u.v21*v.v5, u.v5*v.v22+u.v22*v.v5, u.v5*v.v23+u.v23*v.v5, u.v5*v.v24+u.v24*v.v5,
    u.v5*v.v25+u.v25*v.v5, u.v5*v.v26+u.v26*v.v5, u.v5*v.v27+u.v27*v.v5, u.v5*v.v28+u.v28*v.v5, u.v6*v.v6,
    u.v6*v.v7+u.v7*v.v6, u.v6*v.v8+u.v8*v.v6, u.v6*v.v9+u.v9*v.v6, u.v6*v.v10+u.v10*v.v6, u.v6*v.v11+u.v11*v.v6,
    u.v6*v.v12+u.v12*v.v6, u.v6*v.v13+u.v13*v.v6, u.v6*v.v14+u.v14*v.v6, u.v6*v.v15+u.v15*v.v6, u.v6*v.v16+u.v16*v.v6,
    u.v6*v.v17+u.v17*v.v6, u.v6*v.v18+u.v18*v.v6, u.v6*v.v19+u.v19*v.v6, u.v6*v.v20+u.v20*v.v6, u.v6*v.v21+u.v21*v.v6,
    u.v6*v.v22+u.v22*v.v6, u.v6*v.v23+u.v23*v.v6, u.v6*v.v24+u.v24*v.v6, u.v6*v.v25+u.v25*v.v6, u.v6*v.v26+u.v26*v.v6,
    u.v6*v.v27+u.v27*v.v6, u.v6*v.v28+u.v28*v.v6, u.v7*v.v7, u.v7*v.v8+u.v8*v.v7, u.v7*v.v9+u.v9*v.v7,
    u.v7*v.v10+u.v10*v.v7, u.v7*v.v11+u.v11*v.v7, u.v7*v.v12+u.v12*v.v7, u.v7*v.v13+u.v13*v.v7, u.v7*v.v14+u.v14*v.v7,
    u.v7*v.v15+u.v15*v.v7, u.v7*v.v16+u.v16*v.v7, u.v7*v.v17+u.v17*v.v7, u.v7*v.v18+u.v18*v.v7, u.v7*v.v19+u.v19*v.v7,
    u.v7*v.v20+u.v20*v.v7, u.v7*v.v21+u.v21*v.v7, u.v7*v.v22+u.v22*v.v7, u.v7*v.v23+u.v23*v.v7, u.v7*v.v24+u.v24*v.v7,
    u.v7*v.v25+u.v25*v.v7, u.v7*v.v26+u.v26*v.v7, u.v7*v.v27+u.v27*v.v7, u.v7*v.v28+u.v28*v.v7, u.v8*v.v8,
    u.v8*v.v9+u.v9*v.v8, u.v8*v.v10+u.v10*v.v8, u.v8*v.v11+u.v11*v.v8, u.v8*v.v12+u.v12*v.v8, u.v8*v.v13+u.v13*v.v8,
    u.v8*v.v14+u.v14*v.v8, u.v8*v.v15+u.v15*v.v8, u.v8*v.v16+u.v16*v.v8, u.v8*v.v17+u.v17*v.v8, u.v8*v.v18+u.v18*v.v8,
    u.v8*v.v19+u.v19*v.v8, u.v8*v.v20+u.v20*v.v8, u.v8*v.v21+u.v21*v.v8, u.v8*v.v22+u.v22*v.v8, u.v8*v.v23+u.v23*v.v8,
    u.v8*v.v24+u.v24*v.v8, u.v8*v.v25+u.v25*v.v8, u.v8*v.v26+u.v26*v.v8, u.v8*v.v27+u.v27*v.v8, u.v8*v.v28+u.v28*v.v8,
    u.v9*v.v9, u.v9*v.v10+u.v10*v.v9, u.v9*v.v11+u.v11*v.v9, u.v9*v.v12+u.v12*v.v9, u.v9*v.v13+u.v13*v.v9,
    u.v9*v.v14+u.v14*v.v9, u.v9*v.v15+u.v15*v.v9, u.v9*v.v16+u.v16*v.v9, u.v9*v.v17+u.v17*v.v9, u.v9*v.v18+u.v18*v.v9,
    u.v9*v.v19+u.v19*v.v9, u.v9*v.v20+u.v20*v.v9, u.v9*v.v21+u.v21*v.v9, u.v9*v.v22+u.v22*v.v9, u.v9*v.v23+u.v23*v.v9,
    u.v9*v.v24+u.v24*v.v9, u.v9*v.v25+u.v25*v.v9, u.v9*v.v26+u.v26*v.v9, u.v9*v.v27+u.v27*v.v9, u.v9*v.v28+u.v28*v.v9,
    u.v10*v.v10, u.v10*v.v11+u.v11*v.v10, u.v10*v.v12+u.v12*v.v10, u.v10*v.v13+u.v13*v.v10, u.v10*v.v14+u.v14*v.v10,
    u.v10*v.v15+u.v15*v.v10, u.v10*v.v16+u.v16*v.v10, u.v10*v.v17+u.v17*v.v10, u.v10*v.v18+u.v18*v.v10, u.v10*v.v19+u.v19*v.v10,
    u.v10*v.v20+u.v20*v.v10, u.v10*v.v21+u.v21*v.v10, u.v10*v.v22+u.v22*v.v10, u.v10*v.v23+u.v23*v.v10, u.v10*v.v24+u.v24*v.v10,
    u.v10*v.v25+u.v25*v.v10, u.v10*v.v26+u.v26*v.v10, u.v10*v.v27+u.v27*v.v10, u.v10*v.v28+u.v28*v.v10, u.v11*v.v11,
    u.v11*v.v12+u.v12*v.v11, u.v11*v.v13+u.v13*v.v11, u.v11*v.v14+u.v14*v.v11, u.v11*v.v15+u.v15*v.v11, u.v11*v.v16+u.v16*v.v11,
    u.v11*v.v17+u.v17*v.v11, u.v11*v.v18+u.v18*v.v11, u.v11*v.v19+u.v19*v.v11, u.v11*v.v20+u.v20*v.v11, u.v11*v.v21+u.v21*v.v11,
    u.v11*v.v22+u.v22*v.v11, u.v11*v.v23+u.v23*v.v11, u.v11*v.v24+u.v24*v.v11, u.v11*v.v25+u.v25*v.v11, u.v11*v.v26+u.v26*v.v11,
    u.v11*v.v27+u.v27*v.v11, u.v11*v.v28+u.v28*v.v11, u.v12*v.v12, u.v12*v.v13+u.v13*v.v12, u.v12*v.v14+u.v14*v.v12,
    u.v12*v.v15+u.v15*v.v12, u.v12*v.v16+u.v16*v.v12, u.v12*v.v17+u.v17*v.v12, u.v12*v.v18+u.v18*v.v12, u.v12*v.v19+u.v19*v.v12,
    u.v12*v.v20+u.v20*v.v12, u.v12*v.v21+u.v21*v.v12, u.v12*v.v22+u.v22*v.v12, u.v12*v.v23+u.v23*v.v12, u.v12*v.v24+u.v24*v.v12,
    u.v12*v.v25+u.v25*v.v12, u.v12*v.v26+u.v26*v.v12, u.v12*v.v27+u.v27*v.v12, u.v12*v.v28+u.v28*v.v12, u.v13*v.v13,
    u.v13*v.v14+u.v14*v.v13, u.v13*v.v15+u.v15*v.v13, u.v13*v.v16+u.v16*v.v13, u.v13*v.v17+u.v17*v.v13, u.v13*v.v18+u.v18*v.v13,
    u.v13*v.v19+u.v19*v.v13, u.v13*v.v20+u.v20*v.v13, u.v13*v.v21+u.v21*v.v13, u.v13*v.v22+u.v22*v.v13, u.v13*v.v23+u.v23*v.v13,
    u.v13*v.v24+u.v24*v.v13, u.v13*v.v25+u.v25*v.v13, u.v13*v.v26+u.v26*v.v13, u.v13*v.v27+u.v27*v.v13, u.v13*v.v28+u.v28*v.v13,
    u.v14*v.v14, u.v14*v.v15+u.v15*v.v14, u.v14*v.v16+u.v16*v.v14, u.v14*v.v17+u.v17*v.v14, u.v14*v.v18+u.v18*v.v14,
    u.v14*v.v19+u.v19*v.v14, u.v14*v.v20+u.v20*v.v14, u.v14*v.v21+u.v21*v.v14, u.v14*v.v22+u.v22*v.v14, u.v14*v.v23+u.v23*v.v14,
    u.v14*v.v24+u.v24*v.v14, u.v14*v.v25+u.v25*v.v14, u.v14*v.v26+u.v26*v.v14, u.v14*v.v27+u.v27*v.v14, u.v14*v.v28+u.v28*v.v14,
    u.v15*v.v15, u.v15*v.v16+u.v16*v.v15, u.v15*v.v17+u.v17*v.v15, u.v15*v.v18+u.v18*v.v15, u.v15*v.v19+u.v19*v.v15,
    u.v15*v.v20+u.v20*v.v15, u.v15*v.v21+u.v21*v.v15, u.v15*v.v22+u.v22*v.v15, u.v15*v.v23+u.v23*v.v15, u.v15*v.v24+u.v24*v.v15,
    u.v15*v.v25+u.v25*v.v15, u.v15*v.v26+u.v26*v.v15, u.v15*v.v27+u.v27*v.v15, u.v15*v.v28+u.v28*v.v15, u.v16*v.v16,
    u.v16*v.v17+u.v17*v.v16, u.v16*v.v18+u.v18*v.v16, u.v16*v.v19+u.v19*v.v16, u.v16*v.v20+u.v20*v.v16, u.v16*v.v21+u.v21*v.v16,
    u.v16*v.v22+u.v22*v.v16, u.v16*v.v23+u.v23*v.v16, u.v16*v.v24+u.v24*v.v16, u.v16*v.v25+u.v25*v.v16, u.v16*v.v26+u.v26*v.v16,
    u.v16*v.v27+u.v27*v.v16, u.v16*v.v28+u.v28*v.v16, u.v17*v.v17, u.v17*v.v18+u.v18*v.v17, u.v17*v.v19+u.v19*v.v17,
    u.v17*v.v20+u.v20*v.v17, u.v17*v.v21+u.v21*v.v17, u.v17*v.v22+u.v22*v.v17, u.v17*v.v23+u.v23*v.v17, u.v17*v.v24+u.v24*v.v17,
    u.v17*v.v25+u.v25*v.v17, u.v17*v.v26+u.v26*v.v17, u.v17*v.v27+u.v27*v.v17, u.v17*v.v28+u.v28*v.v17, u.v18*v.v18,
    u.v18*v.v19+u.v19*v.v18, u.v18*v.v20+u.v20*v.v18, u.v18*v.v21+u.v21*v.v18, u.v18*v.v22+u.v22*v.v18, u.v18*v.v23+u.v23*v.v18,
    u.v18*v.v24+u.v24*v.v18, u.v18*v.v25+u.v25*v.v18, u.v18*v.v26+u.v26*v.v18, u.v18*v.v27+u.v27*v.v18, u.v18*v.v28+u.v28*v.v18,
    u.v19*v.v19, u.v19*v.v20+u.v20*v.v19, u.v19*v.v21+u.v21*v.v19, u.v19*v.v22+u.v22*v.v19, u.v19*v.v23+u.v23*v.v19,
    u.v19*v.v24+u.v24*v.v19, u.v19*v.v25+u.v25*v.v19, u.v19*v.v26+u.v26*v.v19, u.v19*v.v27+u.v27*v.v19, u.v19*v.v28+u.v28*v.v19,
    u.v20*v.v20, u.v20*v.v21+u.v21*v.v20, u.v20*v.v22+u.v22*v.v20, u.v20*v.v23+u.v23*v.v20, u.v20*v.v24+u.v24*v.v20,
    u.v20*v.v25+u.v25*v.v20, u.v20*v.v26+u.v26*v.v20, u.v20*v.v27+u.v27*v.v20, u.v20*v.v28+u.v28*v.v20, u.v21*v.v21,
    u.v21*v.v22+u.v22*v.v21, u.v21*v.v23+u.v23*v.v21, u.v21*v.v24+u.v24*v.v21, u.v21*v.v25+u.v25*v.v21, u.v21*v.v26+u.v26*v.v21,
    u.v21*v.v27+u.v27*v.v21, u.v21*v.v28+u.v28*v.v21, u.v22*v.v22, u.v22*v.v23+u.v23*v.v22, u.v22*v.v24+u.v24*v.v22,
    u.v22*v.v25+u.v25*v.v22, u.v22*v.v26+u.v26*v.v22, u.v22*v.v27+u.v27*v.v22, u.v22*v.v28+u.v28*v.v22, u.v23*v.v23,
    u.v23*v.v24+u.v24*v.v23, u.v23*v.v25+u.v25*v.v23, u.v23*v.v26+u.v26*v.v23, u.v23*v.v27+u.v27*v.v23, u.v23*v.v28+u.v28*v.v23,
    u.v24*v.v24, u.v24*v.v25+u.v25*v.v24, u.v24*v.v26+u.v26*v.v24, u.v24*v.v27+u.v27*v.v24, u.v24*v.v28+u.v28*v.v24,
    u.v25*v.v25, u.v25*v.v26+u.v26*v.v25, u.v25*v.v27+u.v27*v.v25, u.v25*v.v28+u.v28*v.v25, u.v26*v.v26,
    u.v26*v.v27+u.v27*v.v26, u.v26*v.v28+u.v28*v.v26, u.v27*v.v27, u.v27*v.v28+u.v28*v.v27, u.v28*v.v28]

set_option maxHeartbeats 54000000 in
theorem product (X : Config 8) (u v : Form) :
    dot (prod u v) (lift X) = eval X u * eval X v := by
  simp only [dot,prod,lift,eval]
  push_cast
  ring

theorem square (X : Config 8) (u : Form) : Valid (lift X) (prod u u) := by
  unfold Valid
  rw [product]
  exact mul_self_nonneg _

theorem positive {X : Config 8} {u v : Form} (h : 0 ≤ eval X u) (g : 0 ≤ eval X v) :
    Valid (lift X) (prod u v) := by
  unfold Valid
  rw [product]
  exact mul_nonneg h g



end
end Pure3DLJ8.Replay
