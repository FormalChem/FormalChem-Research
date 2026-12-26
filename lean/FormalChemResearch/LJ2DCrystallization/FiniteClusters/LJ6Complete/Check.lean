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

def bounds : Bounds :=
  (den^2,den^2) :: List.replicate 135 (0,81*den^2)

structure Context (X : Config 2 6) : Prop where
  cover : Covers bounds (point X)
  p0 : 0 < (sqDist X 0 1)
  p1 : 0 < (sqDist X 0 2)
  p2 : 0 < (sqDist X 0 3)
  p3 : 0 < (sqDist X 0 4)
  p4 : 0 < (sqDist X 0 5)
  p5 : 0 < (sqDist X 1 2)
  p6 : 0 < (sqDist X 1 3)
  p7 : 0 < (sqDist X 1 4)
  p8 : 0 < (sqDist X 1 5)
  p9 : 0 < (sqDist X 2 3)
  p10 : 0 < (sqDist X 2 4)
  p11 : 0 < (sqDist X 2 5)
  p12 : 0 < (sqDist X 3 4)
  p13 : 0 < (sqDist X 3 5)
  p14 : 0 < (sqDist X 4 5)
  energy : ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 1 2)+ljPair (sqDist X 1 3)+ljPair (sqDist X 1 4)+ljPair (sqDist X 1 5)+ljPair (sqDist X 2 3)+ljPair (sqDist X 2 4)+ljPair (sqDist X 2 5)+ljPair (sqDist X 3 4)+ljPair (sqDist X 3 5)+ljPair (sqDist X 4 5) ≤ -935827434899/100000000000
  virial : tau (sqDist X 0 1)+tau (sqDist X 0 2)+tau (sqDist X 0 3)+tau (sqDist X 0 4)+tau (sqDist X 0 5)+tau (sqDist X 1 2)+tau (sqDist X 1 3)+tau (sqDist X 1 4)+tau (sqDist X 1 5)+tau (sqDist X 2 3)+tau (sqDist X 2 4)+tau (sqDist X 2 5)+tau (sqDist X 3 4)+tau (sqDist X 3 5)+tau (sqDist X 4 5) = 0

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 9) (b : 0 ≤ y ∧ y ≤ 9) :
    ((0:ℤ):ℝ) ≤ (den:ℝ)^2*(x*y) ∧ (den:ℝ)^2*(x*y) ≤ ((81*den^2:ℤ):ℝ) := by
  push_cast
  constructor
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg a.1 b.1)
  · rw [mul_comm (81:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul a.2 b.2 b.1 (by norm_num)]) (sq_nonneg _)


theorem context (X : Config 2 6) (h : GlobalMinimizer (ljEnergy 2 6) X) : Context X := by
  have d0 : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 9 := by norm_num
  have v : ((den^2:ℤ):ℝ) ≤ (den:ℝ)^2*(1*1) ∧ (den:ℝ)^2*(1*1) ≤ ((den^2:ℤ):ℝ) := by simp
  have d1 : 0 ≤ sqDist X 0 1 ∧ sqDist X 0 1 ≤ 9 :=
    ⟨(h.1 0 1 (by decide)).le,(lj6_preliminary_bounds X h 0 1 (by decide)).2⟩
  have d2 : 0 ≤ sqDist X 0 2 ∧ sqDist X 0 2 ≤ 9 :=
    ⟨(h.1 0 2 (by decide)).le,(lj6_preliminary_bounds X h 0 2 (by decide)).2⟩
  have d3 : 0 ≤ sqDist X 0 3 ∧ sqDist X 0 3 ≤ 9 :=
    ⟨(h.1 0 3 (by decide)).le,(lj6_preliminary_bounds X h 0 3 (by decide)).2⟩
  have d4 : 0 ≤ sqDist X 0 4 ∧ sqDist X 0 4 ≤ 9 :=
    ⟨(h.1 0 4 (by decide)).le,(lj6_preliminary_bounds X h 0 4 (by decide)).2⟩
  have d5 : 0 ≤ sqDist X 0 5 ∧ sqDist X 0 5 ≤ 9 :=
    ⟨(h.1 0 5 (by decide)).le,(lj6_preliminary_bounds X h 0 5 (by decide)).2⟩
  have d6 : 0 ≤ sqDist X 1 2 ∧ sqDist X 1 2 ≤ 9 :=
    ⟨(h.1 1 2 (by decide)).le,(lj6_preliminary_bounds X h 1 2 (by decide)).2⟩
  have d7 : 0 ≤ sqDist X 1 3 ∧ sqDist X 1 3 ≤ 9 :=
    ⟨(h.1 1 3 (by decide)).le,(lj6_preliminary_bounds X h 1 3 (by decide)).2⟩
  have d8 : 0 ≤ sqDist X 1 4 ∧ sqDist X 1 4 ≤ 9 :=
    ⟨(h.1 1 4 (by decide)).le,(lj6_preliminary_bounds X h 1 4 (by decide)).2⟩
  have d9 : 0 ≤ sqDist X 1 5 ∧ sqDist X 1 5 ≤ 9 :=
    ⟨(h.1 1 5 (by decide)).le,(lj6_preliminary_bounds X h 1 5 (by decide)).2⟩
  have d10 : 0 ≤ sqDist X 2 3 ∧ sqDist X 2 3 ≤ 9 :=
    ⟨(h.1 2 3 (by decide)).le,(lj6_preliminary_bounds X h 2 3 (by decide)).2⟩
  have d11 : 0 ≤ sqDist X 2 4 ∧ sqDist X 2 4 ≤ 9 :=
    ⟨(h.1 2 4 (by decide)).le,(lj6_preliminary_bounds X h 2 4 (by decide)).2⟩
  have d12 : 0 ≤ sqDist X 2 5 ∧ sqDist X 2 5 ≤ 9 :=
    ⟨(h.1 2 5 (by decide)).le,(lj6_preliminary_bounds X h 2 5 (by decide)).2⟩
  have d13 : 0 ≤ sqDist X 3 4 ∧ sqDist X 3 4 ≤ 9 :=
    ⟨(h.1 3 4 (by decide)).le,(lj6_preliminary_bounds X h 3 4 (by decide)).2⟩
  have d14 : 0 ≤ sqDist X 3 5 ∧ sqDist X 3 5 ≤ 9 :=
    ⟨(h.1 3 5 (by decide)).le,(lj6_preliminary_bounds X h 3 5 (by decide)).2⟩
  have d15 : 0 ≤ sqDist X 4 5 ∧ sqDist X 4 5 ≤ 9 :=
    ⟨(h.1 4 5 (by decide)).le,(lj6_preliminary_bounds X h 4 5 (by decide)).2⟩
  refine ⟨?_,h.1 0 1 (by decide),h.1 0 2 (by decide),h.1 0 3 (by decide),h.1 0 4 (by decide),h.1 0 5 (by decide),h.1 1 2 (by decide),h.1 1 3 (by decide),h.1 1 4 (by decide),h.1 1 5 (by decide),h.1 2 3 (by decide),h.1 2 4 (by decide),h.1 2 5 (by decide),h.1 3 4 (by decide),h.1 3 5 (by decide),h.1 4 5 (by decide),?_,?_⟩
  · exact ⟨v,_ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d1, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d0 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d1, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d1 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d2, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d2 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d3, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d3 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d4, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d4 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d5, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d5 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d6, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d6 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d7, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d7 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d8, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d8 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d9, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d9 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d10, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d10 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d11 d11, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d11 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d11 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d11 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d11 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d12 d12, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d12 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d12 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d12 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d13 d13, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d13 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d13 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d14 d14, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d14 d15, _ljp_Conjectures_MorseAnd2DLJ_LJ6Complete_Check_coverMul d15 d15,trivial⟩
  · have he := lj6_minimum_upper X h
    norm_num [ljEnergy,Six.pairs6,U6] at he
    linarith only [he]
  · have hv := lj2d_stationary_virial_zero X h.1 (lj6_global_minimizer_stationary X h)
    norm_num [Six.pairs6,-inv_pow] at hv
    unfold tau
    linarith only [hv]

def target (c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 : ℤ) : Row := [
    93582743489900000000000 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8 - c9 - c10 - c11 - c12 - c13 - c14, -x0, -x1, -x2, -x3,
    -x4, -x5, -x6, -x7, -x8,
    -x9, -x10, -x11, -x12, -x13,
    -x14, -y0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, -y1, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    -y2, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y3, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    -y4, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, -y5, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, -y6, 0, 0, 0,
    0, 0, 0, 0, 0,
    -y7, 0, 0, 0, 0,
    0, 0, 0, -y8, 0,
    0, 0, 0, 0, 0,
    -y9, 0, 0, 0, 0,
    0, -y10, 0, 0, 0,
    0, -y11, 0, 0, 0,
    -y12, 0, 0, -y13, 0,
    -y14]

theorem finish {X : Config 2 6} (h : Context X) {g : Row} (hg : Valid (point X) g)
    {v c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 : ℤ}
    (s0 : 0 ≤ (Scalar.mk c0 x0 y0 10000000000000000000000 v).val (sqDist X 0 1))
    (s1 : 0 ≤ (Scalar.mk c1 x1 y1 10000000000000000000000 v).val (sqDist X 0 2))
    (s2 : 0 ≤ (Scalar.mk c2 x2 y2 10000000000000000000000 v).val (sqDist X 0 3))
    (s3 : 0 ≤ (Scalar.mk c3 x3 y3 10000000000000000000000 v).val (sqDist X 0 4))
    (s4 : 0 ≤ (Scalar.mk c4 x4 y4 10000000000000000000000 v).val (sqDist X 0 5))
    (s5 : 0 ≤ (Scalar.mk c5 x5 y5 10000000000000000000000 v).val (sqDist X 1 2))
    (s6 : 0 ≤ (Scalar.mk c6 x6 y6 10000000000000000000000 v).val (sqDist X 1 3))
    (s7 : 0 ≤ (Scalar.mk c7 x7 y7 10000000000000000000000 v).val (sqDist X 1 4))
    (s8 : 0 ≤ (Scalar.mk c8 x8 y8 10000000000000000000000 v).val (sqDist X 1 5))
    (s9 : 0 ≤ (Scalar.mk c9 x9 y9 10000000000000000000000 v).val (sqDist X 2 3))
    (s10 : 0 ≤ (Scalar.mk c10 x10 y10 10000000000000000000000 v).val (sqDist X 2 4))
    (s11 : 0 ≤ (Scalar.mk c11 x11 y11 10000000000000000000000 v).val (sqDist X 2 5))
    (s12 : 0 ≤ (Scalar.mk c12 x12 y12 10000000000000000000000 v).val (sqDist X 3 4))
    (s13 : 0 ≤ (Scalar.mk c13 x13 y13 10000000000000000000000 v).val (sqDist X 3 5))
    (s14 : 0 ≤ (Scalar.mk c14 x14 y14 10000000000000000000000 v).val (sqDist X 4 5))
    (ok : 0 < lower (plus (target c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14) (times (-1) g)) bounds) : False := by
  refine contradiction _ h.cover hg ?_ ok
  simp only [target,dot,point,Scalar.val] at *
  push_cast at *
  linarith only [h.energy,congrArg (fun z : ℝ => (v:ℝ)*z) h.virial,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14]

end
end MorseAnd2DLJ.Six.Replay
