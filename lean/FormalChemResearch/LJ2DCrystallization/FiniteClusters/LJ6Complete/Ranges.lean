module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Six.Replay
open Pilot Five.Replay
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

theorem small {q : ℝ} (l : (2237/2500:ℝ)^2 ≤ q) (h : ljPair q < -1/10) :
    Range 80066 269101 q := by
  have u : q ≤ 269101/100000 := by
    by_contra! t
    have v := ljPair_strictMonoOn (show (1:ℝ) ≤ 269101/100000 by norm_num)
      (show 1 ≤ q by linarith) t
    linarith [show (-1:ℝ)/10 ≤ ljPair (269101/100000) by norm_num [ljPair]]
  unfold Range
  push_cast
  constructor <;> linarith

theorem big {q : ℝ} (l : (2237/2500:ℝ)^2 ≤ q ∧ q ≤ (1373/512:ℝ)^2)
    (h : -1/10 ≤ ljPair q) : Range 269100 720000 q := by
  have u := Five.longEdge l.1 (by linarith only [h])
  have v : 2691/1000 ≤ q := by
    by_contra! t
    have w := ljPair_strictMonoOn (show 1 ≤ q by linarith)
      (show (1:ℝ) ≤ 2691/1000 by norm_num) t
    linarith [show ljPair (2691/1000) < (-1:ℝ)/10 by norm_num [ljPair]]
  unfold Range
  push_cast
  constructor <;> linarith [l.2]

theorem low0 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨-(a),100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high0 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨b,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low1 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨-(a),0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high1 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨b,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low2 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨-(a),0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high2 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨b,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low3 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨-(a),0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high3 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨b,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low4 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high4 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low5 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high5 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low6 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high6 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low7 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high7 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low8 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high8 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low9 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high9 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low10 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high10 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low11 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high11 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low12 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high12 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low13 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high13 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low14 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨-(a),0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high14 {X : Config 2 6} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000⟩ := by
  norm_num [eval]
  linarith only [h.2]


end
end MorseAnd2DLJ.Six.Replay
