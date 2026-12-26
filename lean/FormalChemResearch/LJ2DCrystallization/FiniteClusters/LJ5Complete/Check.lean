module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Rows

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Five.Replay
open Pilot
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000


def Range (a b : ℤ) (q : ℝ) := (a:ℝ) ≤ 100000*q ∧ 100000*q ≤ b

theorem cut {a b : ℤ} (t : ℤ) {q : ℝ} (h : Range a b q) :
    Range a t q ∨ Range t b q :=
  (le_total (100000*q) (t:ℝ)).imp (fun l => ⟨h.1,l⟩) (fun r => ⟨r,h.2⟩)

def _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit : ℤ := den / 100000

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_convertRange {a b : ℤ} {q : ℝ} (h : Range a b q) :
    Inside (a*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) (b*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) q := by
  have e : (den:ℝ) = 100000*(_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit:ℝ) := by norm_num [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit,den]
  have p : (0:ℝ) ≤ _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit := by norm_num [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit,den]
  unfold Inside
  push_cast
  rw [e]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h.1 p,mul_le_mul_of_nonneg_right h.2 p]

-- A partition need only cover the interval. Each piece is verified in the kernel.
def passes (s : Scalar) (b : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (s.good a b)
  | a, t::ts => decide (s.good a (t*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit)) && passes s b (t*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) ts

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_sound {s : Scalar} {a b : ℤ} {q : ℝ} (ts : List ℤ) (hp : 0 < q)
    (h : Inside a b q) (ok : passes s b a ts = true) : 0 ≤ s.val q := by
  induction ts generalizing a with
  | nil => exact Scalar.sound (of_decide_eq_true ok) hp h
  | cons t ts ih =>
    rw [passes,Bool.and_eq_true] at ok
    rcases Pilot.split (t*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) h with l|r
    · exact Scalar.sound (of_decide_eq_true ok.1) hp l
    · exact ih r ok.2

theorem scalar (s : Scalar) (ts : List ℤ) {a b : ℤ} {q : ℝ} (hp : 0 < q)
    (h : Range a b q) (ok : passes s (b*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) (a*_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_unit) ts = true) : 0 ≤ s.val q :=
  _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_sound ts hp (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_convertRange h) ok

def bounds : Bounds :=
  (den^2,den^2) :: List.replicate 65 (0,36*den^2)

structure Context (X : Config 2 5) : Prop where
  cover : Covers bounds (point X)
  p0 : 0 < (sqDist X 0 1)
  p1 : 0 < (sqDist X 0 2)
  p2 : 0 < (sqDist X 0 3)
  p3 : 0 < (sqDist X 0 4)
  p4 : 0 < (sqDist X 1 2)
  p5 : 0 < (sqDist X 1 3)
  p6 : 0 < (sqDist X 1 4)
  p7 : 0 < (sqDist X 2 3)
  p8 : 0 < (sqDist X 2 4)
  p9 : 0 < (sqDist X 3 4)
  energy : ljPair (sqDist X 0 1) + ljPair (sqDist X 0 2) + ljPair (sqDist X 0 3) + ljPair (sqDist X 0 4) + ljPair (sqDist X 1 2) + ljPair (sqDist X 1 3) + ljPair (sqDist X 1 4) + ljPair (sqDist X 2 3) + ljPair (sqDist X 2 4) + ljPair (sqDist X 3 4) ≤ -717802375449/100000000000
  virial : tau (sqDist X 0 1) + tau (sqDist X 0 2) + tau (sqDist X 0 3) + tau (sqDist X 0 4) + tau (sqDist X 1 2) + tau (sqDist X 1 3) + tau (sqDist X 1 4) + tau (sqDist X 2 3) + tau (sqDist X 2 4) + tau (sqDist X 3 4) = 0

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 6) (b : 0 ≤ y ∧ y ≤ 6) :
    ((0:ℤ):ℝ) ≤ (den:ℝ)^2*(x*y) ∧ (den:ℝ)^2*(x*y) ≤ ((36*den^2:ℤ):ℝ) := by
  push_cast
  constructor
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg a.1 b.1)
  · rw [mul_comm (36:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul a.2 b.2 b.1 (by norm_num)]) (sq_nonneg _)

theorem context (X : Config 2 5) (h : GlobalMinimizer (ljEnergy 2 5) X) : Context X := by
  have u : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 6 := by norm_num
  have v : ((den^2:ℤ):ℝ) ≤ (den:ℝ)^2*(1*1) ∧ (den:ℝ)^2*(1*1) ≤ ((den^2:ℤ):ℝ) := by simp
  have d1 : 0 ≤ (sqDist X 0 1) ∧ (sqDist X 0 1) ≤ 6 := ⟨(h.1 0 1 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 0 1 (by decide)).2]⟩
  have d2 : 0 ≤ (sqDist X 0 2) ∧ (sqDist X 0 2) ≤ 6 := ⟨(h.1 0 2 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 0 2 (by decide)).2]⟩
  have d3 : 0 ≤ (sqDist X 0 3) ∧ (sqDist X 0 3) ≤ 6 := ⟨(h.1 0 3 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 0 3 (by decide)).2]⟩
  have d4 : 0 ≤ (sqDist X 0 4) ∧ (sqDist X 0 4) ≤ 6 := ⟨(h.1 0 4 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 0 4 (by decide)).2]⟩
  have d5 : 0 ≤ (sqDist X 1 2) ∧ (sqDist X 1 2) ≤ 6 := ⟨(h.1 1 2 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 1 2 (by decide)).2]⟩
  have d6 : 0 ≤ (sqDist X 1 3) ∧ (sqDist X 1 3) ≤ 6 := ⟨(h.1 1 3 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 1 3 (by decide)).2]⟩
  have d7 : 0 ≤ (sqDist X 1 4) ∧ (sqDist X 1 4) ≤ 6 := ⟨(h.1 1 4 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 1 4 (by decide)).2]⟩
  have d8 : 0 ≤ (sqDist X 2 3) ∧ (sqDist X 2 3) ≤ 6 := ⟨(h.1 2 3 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 2 3 (by decide)).2]⟩
  have d9 : 0 ≤ (sqDist X 2 4) ∧ (sqDist X 2 4) ≤ 6 := ⟨(h.1 2 4 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 2 4 (by decide)).2]⟩
  have d10 : 0 ≤ (sqDist X 3 4) ∧ (sqDist X 3 4) ≤ 6 := ⟨(h.1 3 4 (by decide)).le,by linarith [(lj5_global_minimizer_bounds X h 3 4 (by decide)).2]⟩
  refine ⟨?_,h.1 0 1 (by decide), h.1 0 2 (by decide), h.1 0 3 (by decide), h.1 0 4 (by decide), h.1 1 2 (by decide), h.1 1 3 (by decide), h.1 1 4 (by decide), h.1 2 3 (by decide), h.1 2 4 (by decide), h.1 3 4 (by decide),?_,?_⟩
  · exact ⟨v, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul u d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d1 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d2 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d3 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d4 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d5 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d6 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d6 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d6 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d6 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d6 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d7 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d7 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d7 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d7 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d8 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d8 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d8 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d9 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d9 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Check_coverMul d10 d10, trivial⟩
  · have he := lj5_minimum_upper X h
    norm_num [ljEnergy,Five.pairs5] at he
    linarith only [he]
  · have hv := lj2d_stationary_virial_zero X h.1 (lj5_global_minimizer_stationary X h)
    norm_num [Five.pairs5,-inv_pow] at hv
    unfold tau
    linarith only [hv]

theorem low0 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨-(a), 100000, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high0 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 1)) :
    0 ≤ eval X ⟨b, -100000, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low1 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨-(a), 0, 100000, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high1 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 2)) :
    0 ≤ eval X ⟨b, 0, -100000, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low2 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨-(a), 0, 0, 100000, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high2 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 3)) :
    0 ≤ eval X ⟨b, 0, 0, -100000, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low3 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 100000, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high3 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 0 4)) :
    0 ≤ eval X ⟨b, 0, 0, 0, -100000, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low4 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 100000, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high4 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 2)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, -100000, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low5 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 0, 100000, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high5 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 3)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, 0, -100000, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low6 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 0, 0, 100000, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high6 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 1 4)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, 0, 0, -100000, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low7 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 0, 0, 0, 100000, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high7 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 2 3)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, 0, 0, 0, -100000, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low8 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 0, 0, 0, 0, 100000, 0⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high8 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 2 4)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, 0, 0, 0, 0, -100000, 0⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem low9 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨-(a), 0, 0, 0, 0, 0, 0, 0, 0, 0, 100000⟩ := by
  norm_num [eval]
  linarith only [h.1]

theorem high9 {X : Config 2 5} {a b : ℤ} (h : Range a b (sqDist X 3 4)) :
    0 ≤ eval X ⟨b, 0, 0, 0, 0, 0, 0, 0, 0, 0, -100000⟩ := by
  norm_num [eval]
  linarith only [h.2]

theorem order01 {X : Config 2 5} (h : (sqDist X 0 2) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, -100000, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order02 {X : Config 2 5} (h : (sqDist X 0 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, -100000, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order03 {X : Config 2 5} (h : (sqDist X 0 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, -100000, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order04 {X : Config 2 5} (h : (sqDist X 1 2) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, -100000, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order05 {X : Config 2 5} (h : (sqDist X 1 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, 0, -100000, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order06 {X : Config 2 5} (h : (sqDist X 1 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, 0, 0, -100000, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order07 {X : Config 2 5} (h : (sqDist X 2 3) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, 0, 0, 0, -100000, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order08 {X : Config 2 5} (h : (sqDist X 2 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, 0, 0, 0, 0, -100000, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order09 {X : Config 2 5} (h : (sqDist X 3 4) ≤ (sqDist X 0 1)) :
    0 ≤ eval X ⟨0, 100000, 0, 0, 0, 0, 0, 0, 0, 0, -100000⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order12 {X : Config 2 5} (h : (sqDist X 0 3) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0, 0, 100000, -100000, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order13 {X : Config 2 5} (h : (sqDist X 0 4) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0, 0, 100000, 0, -100000, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order14 {X : Config 2 5} (h : (sqDist X 1 2) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0, 0, 100000, 0, 0, -100000, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order15 {X : Config 2 5} (h : (sqDist X 1 3) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0, 0, 100000, 0, 0, 0, -100000, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order16 {X : Config 2 5} (h : (sqDist X 1 4) ≤ (sqDist X 0 2)) :
    0 ≤ eval X ⟨0, 0, 100000, 0, 0, 0, 0, -100000, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

theorem order23 {X : Config 2 5} (h : (sqDist X 0 4) ≤ (sqDist X 0 3)) :
    0 ≤ eval X ⟨0, 0, 0, 100000, -100000, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [eval]
  linarith only [h]

def target (c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 : ℤ) : Row :=
  [71780237544900000000000 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8 - c9, -x0, -x1, -x2, -x3, -x4, -x5, -x6, -x7, -x8, -x9, -y0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -y1, 0, 0, 0, 0, 0, 0, 0, 0, -y2, 0, 0, 0, 0, 0, 0, 0, -y3, 0, 0, 0, 0, 0, 0, -y4, 0, 0, 0, 0, 0, -y5, 0, 0, 0, 0, -y6, 0, 0, 0, -y7, 0, 0, -y8, 0, -y9]

theorem finish {X : Config 2 5} (h : Context X) {g : Row} (hg : Valid (point X) g)
    {v c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 : ℤ}
    (s0 : 0 ≤ (Scalar.mk c0 x0 y0 10000000000000000000000 v).val (sqDist X 0 1))
    (s1 : 0 ≤ (Scalar.mk c1 x1 y1 10000000000000000000000 v).val (sqDist X 0 2))
    (s2 : 0 ≤ (Scalar.mk c2 x2 y2 10000000000000000000000 v).val (sqDist X 0 3))
    (s3 : 0 ≤ (Scalar.mk c3 x3 y3 10000000000000000000000 v).val (sqDist X 0 4))
    (s4 : 0 ≤ (Scalar.mk c4 x4 y4 10000000000000000000000 v).val (sqDist X 1 2))
    (s5 : 0 ≤ (Scalar.mk c5 x5 y5 10000000000000000000000 v).val (sqDist X 1 3))
    (s6 : 0 ≤ (Scalar.mk c6 x6 y6 10000000000000000000000 v).val (sqDist X 1 4))
    (s7 : 0 ≤ (Scalar.mk c7 x7 y7 10000000000000000000000 v).val (sqDist X 2 3))
    (s8 : 0 ≤ (Scalar.mk c8 x8 y8 10000000000000000000000 v).val (sqDist X 2 4))
    (s9 : 0 ≤ (Scalar.mk c9 x9 y9 10000000000000000000000 v).val (sqDist X 3 4))
    (ok : 0 < lower (plus (target c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9) (times (-1) g)) bounds) : False := by
  refine contradiction _ h.cover hg ?_ ok
  simp only [target,dot,point,Scalar.val] at *
  push_cast at *
  linarith only [h.energy,congrArg (fun z : ℝ => (v:ℝ)*z) h.virial,s0, s1, s2, s3, s4, s5, s6, s7, s8, s9]

end
end MorseAnd2DLJ.Five.Replay
