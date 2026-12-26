module

public import FormalChemResearch.LJ8GlobalMin.Replay.CompactReplay


@[expose] public section

-- Integer certificates adapted from the LJ8 v2 data (CC BY 4.0).
-- Exact Global Optimality and Uniqueness of the Eight-Particle
-- Three-Dimensional Lennard-Jones Cluster, doi:10.5281/zenodo.25583006.
open LJ8SoundnessKernel Pure3DLJ8 Pure3DLJ8.Replay MorseAnd2DLJ.Pilot
namespace AllNonCandidate
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

theorem ordered_0_1 {X : Config 8} (h : (sqDist X 0 2) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_2 {X : Config 8} (h : (sqDist X 0 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_3 {X : Config 8} (h : (sqDist X 0 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_4 {X : Config 8} (h : (sqDist X 0 5) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_5 {X : Config 8} (h : (sqDist X 0 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_7 {X : Config 8} (h : (sqDist X 1 2) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_8 {X : Config 8} (h : (sqDist X 1 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_9 {X : Config 8} (h : (sqDist X 1 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_10 {X : Config 8} (h : (sqDist X 1 5) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_11 {X : Config 8} (h : (sqDist X 1 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_12 {X : Config 8} (h : (sqDist X 1 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_13 {X : Config 8} (h : (sqDist X 2 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_14 {X : Config 8} (h : (sqDist X 2 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_15 {X : Config 8} (h : (sqDist X 2 5) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_16 {X : Config 8} (h : (sqDist X 2 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_17 {X : Config 8} (h : (sqDist X 2 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_18 {X : Config 8} (h : (sqDist X 3 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_19 {X : Config 8} (h : (sqDist X 3 5) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_20 {X : Config 8} (h : (sqDist X 3 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_21 {X : Config 8} (h : (sqDist X 3 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_22 {X : Config 8} (h : (sqDist X 4 5) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_23 {X : Config 8} (h : (sqDist X 4 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_24 {X : Config 8} (h : (sqDist X 4 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_25 {X : Config 8} (h : (sqDist X 5 6) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_26 {X : Config 8} (h : (sqDist X 5 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_0_27 {X : Config 8} (h : (sqDist X 6 7) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_2 {X : Config 8} (h : (sqDist X 0 3) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_3 {X : Config 8} (h : (sqDist X 0 4) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_4 {X : Config 8} (h : (sqDist X 0 5) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_5 {X : Config 8} (h : (sqDist X 0 6) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_7 {X : Config 8} (h : (sqDist X 1 2) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_8 {X : Config 8} (h : (sqDist X 1 3) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_9 {X : Config 8} (h : (sqDist X 1 4) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_10 {X : Config 8} (h : (sqDist X 1 5) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_11 {X : Config 8} (h : (sqDist X 1 6) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_1_12 {X : Config 8} (h : (sqDist X 1 7) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0,0,1,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_2_3 {X : Config 8} (h : (sqDist X 0 4) ≤ (sqDist X 0 3)) :
    0 ≤ eval X ⟨0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_2_4 {X : Config 8} (h : (sqDist X 0 5) ≤ (sqDist X 0 3)) :
    0 ≤ eval X ⟨0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_2_5 {X : Config 8} (h : (sqDist X 0 6) ≤ (sqDist X 0 3)) :
    0 ≤ eval X ⟨0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_2_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 3)) :
    0 ≤ eval X ⟨0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_3_4 {X : Config 8} (h : (sqDist X 0 5) ≤ (sqDist X 0 4)) :
    0 ≤ eval X ⟨0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_3_5 {X : Config 8} (h : (sqDist X 0 6) ≤ (sqDist X 0 4)) :
    0 ≤ eval X ⟨0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_3_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 4)) :
    0 ≤ eval X ⟨0,0,0,0,1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_4_5 {X : Config 8} (h : (sqDist X 0 6) ≤ (sqDist X 0 5)) :
    0 ≤ eval X ⟨0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_4_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 5)) :
    0 ≤ eval X ⟨0,0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem ordered_5_6 {X : Config 8} (h : (sqDist X 0 7) ≤ (sqDist X 0 6)) :
    0 ≤ eval X ⟨0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h]


end
end AllNonCandidate
