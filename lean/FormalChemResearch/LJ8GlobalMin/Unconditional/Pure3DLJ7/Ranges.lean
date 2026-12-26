module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Rows

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters MorseAnd2DLJ.Pilot
namespace Pure3DLJ7.Replay
noncomputable section
set_option maxRecDepth 32768

def Range (a b : ℤ) (q : ℝ) := (a:ℝ) ≤ 100000*q ∧ 100000*q ≤ b

theorem cut {a b : ℤ} (t : ℤ) {q : ℝ} (h : Range a b q) :
    Range a t q ∨ Range t b q :=
  (le_total (100000*q) (t:ℝ)).imp (fun l => ⟨h.1,l⟩) (fun r => ⟨r,h.2⟩)

def unit : ℤ := den / 100000

theorem convertRange {a b : ℤ} {q : ℝ} (h : Range a b q) :
    Inside (a*unit) (b*unit) q := by
  have e : (den:ℝ) = 100000*(unit:ℝ) := by norm_num [unit,den]
  have p : (0:ℝ) ≤ unit := by norm_num [unit,den]
  unfold Inside
  push_cast
  rw [e]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h.1 p,mul_le_mul_of_nonneg_right h.2 p]

-- A partition need only cover the interval. Each piece is verified in the kernel.
def passes (s : Scalar) (b : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (s.good a b)
  | a, t::ts => decide (s.good a (t*(den / 100000000))) && passes s b (t*(den / 100000000)) ts

theorem sound {s : Scalar} {a b : ℤ} {q : ℝ} (ts : List ℤ) (hp : 0 < q)
    (h : Inside a b q) (ok : passes s b a ts = true) : 0 ≤ s.val q := by
  induction ts generalizing a with
  | nil => exact Scalar.sound (of_decide_eq_true ok) hp h
  | cons t ts ih =>
    rw [passes,Bool.and_eq_true] at ok
    rcases MorseAnd2DLJ.Pilot.split (t*(den / 100000000)) h with l|r
    · exact Scalar.sound (of_decide_eq_true ok.1) hp l
    · exact ih r ok.2

theorem scalar (s : Scalar) (ts : List ℤ) {a b : ℤ} {q : ℝ} (hp : 0 < q)
    (h : Range a b q) (ok : passes s (b*unit) (a*unit) ts = true) : 0 ≤ s.val q :=
  sound ts hp (convertRange h) ok

theorem low0 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨-a,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high0 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨b,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low1 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨-a,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high1 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨b,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low2 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨-a,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high2 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨b,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low3 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨-a,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high3 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨b,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low4 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high4 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low5 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high5 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low6 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high6 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low7 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high7 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low8 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high8 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low9 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high9 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low10 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high10 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low11 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high11 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low12 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high12 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low13 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high13 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low14 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high14 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low15 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high15 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low16 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high16 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low17 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high17 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low18 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high18 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low19 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high19 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low20 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high20 {X : Config 7} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000⟩ := by
  norm_num [eval]
  linarith only [h.2]


/-- Gram matrix on the six differences from vertex zero. -/
def gram (w1 w2 w3 w4 w5 w6 : ℤ) : Form :=
  ⟨0,-(-(w1+w2+w3+w4+w5+w6))*w1,-(-(w1+w2+w3+w4+w5+w6))*w2,-(-(w1+w2+w3+w4+w5+w6))*w3,-(-(w1+w2+w3+w4+w5+w6))*w4,-(-(w1+w2+w3+w4+w5+w6))*w5,-(-(w1+w2+w3+w4+w5+w6))*w6,-w1*w2,-w1*w3,-w1*w4,-w1*w5,-w1*w6,-w2*w3,-w2*w4,-w2*w5,-w2*w6,-w3*w4,-w3*w5,-w3*w6,-w4*w5,-w4*w6,-w5*w6⟩

set_option maxHeartbeats 7000000 in
theorem gram_ok (X : Config 7) (w1 w2 w3 w4 w5 w6 : ℤ) :
    0 ≤ eval X (gram w1 w2 w3 w4 w5 w6) := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun (k : Fin 3) _ =>
    sq_nonneg (w1*(X 1 k - X 0 k)+w2*(X 2 k - X 0 k)+w3*(X 3 k - X 0 k)+w4*(X 4 k - X 0 k)+w5*(X 5 k - X 0 k)+w6*(X 6 k - X 0 k)))
  simp only [eval,gram,sqDist,Fin.sum_univ_three]
  push_cast
  rw [Fin.sum_univ_three] at h
  convert h using 1
  ring

end
end Pure3DLJ7.Replay
