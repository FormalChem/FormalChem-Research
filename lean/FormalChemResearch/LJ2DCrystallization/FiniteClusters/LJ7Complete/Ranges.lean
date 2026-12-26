module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Diameter
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven.Replay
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

theorem big {q : ℝ} (l : (2237/2500:ℝ)^2 ≤ q ∧ q ≤ (12/5:ℝ)^2)
    (h : -1/10 ≤ ljPair q) : Range 269100 576000 q := by
  have u := Five.longEdge l.1 (by linarith only [h])
  have v : 2691/1000 ≤ q := by
    by_contra! t
    have w := ljPair_strictMonoOn (show 1 ≤ q by linarith)
      (show (1:ℝ) ≤ 2691/1000 by norm_num) t
    linarith [show ljPair (2691/1000) < (-1:ℝ)/10 by norm_num [ljPair]]
  unfold Range
  push_cast
  constructor <;> linarith [l.2]

theorem tight {x : ℝ} (p : 0 < x) (e : ljPair x ≤ -8765/10000) :
    Range 90400 115600 x := by
  unfold Range
  push_cast
  constructor
  · by_contra! t
    have b := ljPair_strictAntiOn (show x ∈ Set.Ioc (0:ℝ) 1 from ⟨p,by linarith⟩)
      (show (904/1000:ℝ) ∈ Set.Ioc 0 1 by norm_num) (by linarith)
    linarith [show -(8765:ℝ)/10000 < ljPair (904/1000) by norm_num [ljPair]]
  · by_contra! t
    have b := ljPair_strictMonoOn (show (1:ℝ) ≤ 1156/1000 by norm_num)
      (show 1 ≤ x by linarith) (by linarith)
    linarith [show -(8765:ℝ)/10000 < ljPair (1156/1000) by norm_num [ljPair]]

theorem low0 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨-a,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high0 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨b,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low1 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨-a,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high1 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨b,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low2 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨-a,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high2 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨b,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low3 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨-a,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high3 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨b,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low4 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high4 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low5 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high5 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low6 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high6 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low7 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high7 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low8 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high8 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low9 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high9 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low10 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high10 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low11 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high11 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low12 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high12 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low13 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high13 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low14 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high14 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low15 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high15 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low16 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high16 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low17 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high17 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low18 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high18 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low19 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high19 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low20 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high20 {X : Config 2 7} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000⟩ := by
  norm_num [eval]
  linarith only [h.2]

end
end MorseAnd2DLJ.Seven.Replay
