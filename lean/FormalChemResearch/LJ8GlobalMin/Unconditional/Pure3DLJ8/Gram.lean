module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Lift

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay
noncomputable section
set_option maxRecDepth 32768

-- The last coordinate is chosen to make the sum of the eight weights zero.
def gramForm (v0 v1 v2 v3 v4 v5 v6 : ℤ) : Form :=
  ⟨0,-2*v0*v1,-2*v0*v2,-2*v0*v3,-2*v0*v4,-2*v0*v5,-2*v0*v6,-2*v0*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v1*v2,-2*v1*v3,-2*v1*v4,-2*v1*v5,-2*v1*v6,-2*v1*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v2*v3,-2*v2*v4,-2*v2*v5,-2*v2*v6,-2*v2*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v3*v4,-2*v3*v5,-2*v3*v6,-2*v3*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v4*v5,-2*v4*v6,-2*v4*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v5*v6,-2*v5*(-(v0+v1+v2+v3+v4+v5+v6)),-2*v6*(-(v0+v1+v2+v3+v4+v5+v6))⟩

set_option maxHeartbeats 6000000 in
theorem gram_ok (X : Config 8) (v0 v1 v2 v3 v4 v5 v6 : ℤ) :
    0 ≤ eval X (gramForm v0 v1 v2 v3 v4 v5 v6) := by
  have h (a : Fin 3) := sq_nonneg ((v0:ℝ)*(X 0 a-X 7 a) + (v1:ℝ)*(X 1 a-X 7 a) + (v2:ℝ)*(X 2 a-X 7 a) + (v3:ℝ)*(X 3 a-X 7 a) + (v4:ℝ)*(X 4 a-X 7 a) + (v5:ℝ)*(X 5 a-X 7 a) + (v6:ℝ)*(X 6 a-X 7 a))
  simp only [gramForm,eval,sqDist,Fin.sum_univ_three]
  push_cast
  convert mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (add_nonneg (add_nonneg (h 0) (h 1)) (h 2)) using 1
  ring

def Range (a b : ℤ) (q : ℝ) := (a:ℝ) ≤ 100000000*q ∧ 100000000*q ≤ b

theorem cut {a b : ℤ} (t : ℤ) {q : ℝ} (h : Range a b q) :
    Range a t q ∨ Range t b q :=
  (le_total (100000000*q) (t:ℝ)).imp (fun l => ⟨h.1,l⟩) (fun r => ⟨r,h.2⟩)

def unit : ℤ := den / 100000000

theorem convertRange {a b : ℤ} {q : ℝ} (h : Range a b q) :
    Inside (a*unit) (b*unit) q := by
  have e : (den:ℝ) = 100000000*(unit:ℝ) := by norm_num [unit,den]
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

theorem low0 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨-a,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high0 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨b,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low1 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨-a,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high1 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨b,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low2 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨-a,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high2 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨b,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low3 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨-a,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high3 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨b,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low4 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high4 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low5 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high5 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low6 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high6 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 0 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low7 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high7 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low8 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high8 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low9 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high9 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low10 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high10 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low11 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high11 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low12 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high12 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 1 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low13 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high13 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low14 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high14 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low15 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high15 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low16 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high16 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low17 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high17 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 2 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low18 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high18 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low19 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high19 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low20 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high20 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low21 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high21 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 3 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low22 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high22 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 5)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low23 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high23 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low24 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high24 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 4 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low25 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high25 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 5 6)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low26 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 5 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000,0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high26 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 5 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000,0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low27 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 6 7)) :
    0 ≤ eval X ⟨-a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100000000⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high27 {X : Config 8} {a b : ℤ} (h : Range a b (sqDist X 6 7)) :
    0 ≤ eval X ⟨b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-100000000⟩ := by
  norm_num [eval]
  linarith only [h.2]


end
end Pure3DLJ8.Replay
