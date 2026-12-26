module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Lift

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot
namespace Pure3DLJ8.Replay
noncomputable section
set_option maxRecDepth 32768

def bounds : Bounds := (den^2,den^2) :: List.replicate 434 (0,81*den^2)

structure Context (X : Config 8) : Prop where
  cover : Covers bounds (lift X)
  free : CollisionFree X
  energy : ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 0 6)+ljPair (sqDist X 0 7)+ljPair (sqDist X 1 2)+ljPair (sqDist X 1 3)+ljPair (sqDist X 1 4)+ljPair (sqDist X 1 5)+ljPair (sqDist X 1 6)+ljPair (sqDist X 1 7)+ljPair (sqDist X 2 3)+ljPair (sqDist X 2 4)+ljPair (sqDist X 2 5)+ljPair (sqDist X 2 6)+ljPair (sqDist X 2 7)+ljPair (sqDist X 3 4)+ljPair (sqDist X 3 5)+ljPair (sqDist X 3 6)+ljPair (sqDist X 3 7)+ljPair (sqDist X 4 5)+ljPair (sqDist X 4 6)+ljPair (sqDist X 4 7)+ljPair (sqDist X 5 6)+ljPair (sqDist X 5 7)+ljPair (sqDist X 6 7) ≤ U8
  virial : tau (sqDist X 0 1)+tau (sqDist X 0 2)+tau (sqDist X 0 3)+tau (sqDist X 0 4)+tau (sqDist X 0 5)+tau (sqDist X 0 6)+tau (sqDist X 0 7)+tau (sqDist X 1 2)+tau (sqDist X 1 3)+tau (sqDist X 1 4)+tau (sqDist X 1 5)+tau (sqDist X 1 6)+tau (sqDist X 1 7)+tau (sqDist X 2 3)+tau (sqDist X 2 4)+tau (sqDist X 2 5)+tau (sqDist X 2 6)+tau (sqDist X 2 7)+tau (sqDist X 3 4)+tau (sqDist X 3 5)+tau (sqDist X 3 6)+tau (sqDist X 3 7)+tau (sqDist X 4 5)+tau (sqDist X 4 6)+tau (sqDist X 4 7)+tau (sqDist X 5 6)+tau (sqDist X 5 7)+tau (sqDist X 6 7) = 0

theorem pairs8 : unorderedPairs 8 =
    {(0,1), (0,2), (0,3), (0,4), (0,5),
    (0,6), (0,7), (1,2), (1,3), (1,4),
    (1,5), (1,6), (1,7), (2,3), (2,4),
    (2,5), (2,6), (2,7), (3,4), (3,5),
    (3,6), (3,7), (4,5), (4,6), (4,7),
    (5,6), (5,7), (6,7)} := by decide +kernel

theorem coverMul {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 9) (b : 0 ≤ y ∧ y ≤ 9) :
    ((0:ℤ):ℝ) ≤ (den:ℝ)^2*(x*y) ∧ (den:ℝ)^2*(x*y) ≤ ((81*den^2:ℤ):ℝ) := by
  push_cast
  constructor
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg a.1 b.1)
  · rw [mul_comm (81:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul a.2 b.2 b.1 (by norm_num)]) (sq_nonneg _)




set_option maxHeartbeats 12000000 in
theorem context (X : Config 8) (hf : CollisionFree X) (hs : Stationary X) (he : ljEnergy X ≤ U8) :
    Context X := by
  have d0 : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 9 := by norm_num
  have v : ((den^2:ℤ):ℝ) ≤ (den:ℝ)^2*(1*1) ∧ (den:ℝ)^2*(1*1) ≤ ((den^2:ℤ):ℝ) := by simp
  have h (i j : Fin 8) (ne : i ≠ j) : 0 ≤ sqDist X i j ∧ sqDist X i j ≤ 9 :=
    ⟨(hf i j ne).le,(lj8_sublevel_diameter_bound X hf he i j).le.trans (by norm_num)⟩
  have d1 := h 0 1 (by decide)
  have d2 := h 0 2 (by decide)
  have d3 := h 0 3 (by decide)
  have d4 := h 0 4 (by decide)
  have d5 := h 0 5 (by decide)
  have d6 := h 0 6 (by decide)
  have d7 := h 0 7 (by decide)
  have d8 := h 1 2 (by decide)
  have d9 := h 1 3 (by decide)
  have d10 := h 1 4 (by decide)
  have d11 := h 1 5 (by decide)
  have d12 := h 1 6 (by decide)
  have d13 := h 1 7 (by decide)
  have d14 := h 2 3 (by decide)
  have d15 := h 2 4 (by decide)
  have d16 := h 2 5 (by decide)
  have d17 := h 2 6 (by decide)
  have d18 := h 2 7 (by decide)
  have d19 := h 3 4 (by decide)
  have d20 := h 3 5 (by decide)
  have d21 := h 3 6 (by decide)
  have d22 := h 3 7 (by decide)
  have d23 := h 4 5 (by decide)
  have d24 := h 4 6 (by decide)
  have d25 := h 4 7 (by decide)
  have d26 := h 5 6 (by decide)
  have d27 := h 5 7 (by decide)
  have d28 := h 6 7 (by decide)
  refine ⟨?_,hf,?_,?_⟩
  · exact ⟨v, coverMul d0 d1, coverMul d0 d2, coverMul d0 d3, coverMul d0 d4, coverMul d0 d5, coverMul d0 d6, coverMul d0 d7,
    coverMul d0 d8, coverMul d0 d9, coverMul d0 d10, coverMul d0 d11, coverMul d0 d12, coverMul d0 d13, coverMul d0 d14,
    coverMul d0 d15, coverMul d0 d16, coverMul d0 d17, coverMul d0 d18, coverMul d0 d19, coverMul d0 d20, coverMul d0 d21,
    coverMul d0 d22, coverMul d0 d23, coverMul d0 d24, coverMul d0 d25, coverMul d0 d26, coverMul d0 d27, coverMul d0 d28,
    coverMul d1 d1, coverMul d1 d2, coverMul d1 d3, coverMul d1 d4, coverMul d1 d5, coverMul d1 d6, coverMul d1 d7,
    coverMul d1 d8, coverMul d1 d9, coverMul d1 d10, coverMul d1 d11, coverMul d1 d12, coverMul d1 d13, coverMul d1 d14,
    coverMul d1 d15, coverMul d1 d16, coverMul d1 d17, coverMul d1 d18, coverMul d1 d19, coverMul d1 d20, coverMul d1 d21,
    coverMul d1 d22, coverMul d1 d23, coverMul d1 d24, coverMul d1 d25, coverMul d1 d26, coverMul d1 d27, coverMul d1 d28,
    coverMul d2 d2, coverMul d2 d3, coverMul d2 d4, coverMul d2 d5, coverMul d2 d6, coverMul d2 d7, coverMul d2 d8,
    coverMul d2 d9, coverMul d2 d10, coverMul d2 d11, coverMul d2 d12, coverMul d2 d13, coverMul d2 d14, coverMul d2 d15,
    coverMul d2 d16, coverMul d2 d17, coverMul d2 d18, coverMul d2 d19, coverMul d2 d20, coverMul d2 d21, coverMul d2 d22,
    coverMul d2 d23, coverMul d2 d24, coverMul d2 d25, coverMul d2 d26, coverMul d2 d27, coverMul d2 d28, coverMul d3 d3,
    coverMul d3 d4, coverMul d3 d5, coverMul d3 d6, coverMul d3 d7, coverMul d3 d8, coverMul d3 d9, coverMul d3 d10,
    coverMul d3 d11, coverMul d3 d12, coverMul d3 d13, coverMul d3 d14, coverMul d3 d15, coverMul d3 d16, coverMul d3 d17,
    coverMul d3 d18, coverMul d3 d19, coverMul d3 d20, coverMul d3 d21, coverMul d3 d22, coverMul d3 d23, coverMul d3 d24,
    coverMul d3 d25, coverMul d3 d26, coverMul d3 d27, coverMul d3 d28, coverMul d4 d4, coverMul d4 d5, coverMul d4 d6,
    coverMul d4 d7, coverMul d4 d8, coverMul d4 d9, coverMul d4 d10, coverMul d4 d11, coverMul d4 d12, coverMul d4 d13,
    coverMul d4 d14, coverMul d4 d15, coverMul d4 d16, coverMul d4 d17, coverMul d4 d18, coverMul d4 d19, coverMul d4 d20,
    coverMul d4 d21, coverMul d4 d22, coverMul d4 d23, coverMul d4 d24, coverMul d4 d25, coverMul d4 d26, coverMul d4 d27,
    coverMul d4 d28, coverMul d5 d5, coverMul d5 d6, coverMul d5 d7, coverMul d5 d8, coverMul d5 d9, coverMul d5 d10,
    coverMul d5 d11, coverMul d5 d12, coverMul d5 d13, coverMul d5 d14, coverMul d5 d15, coverMul d5 d16, coverMul d5 d17,
    coverMul d5 d18, coverMul d5 d19, coverMul d5 d20, coverMul d5 d21, coverMul d5 d22, coverMul d5 d23, coverMul d5 d24,
    coverMul d5 d25, coverMul d5 d26, coverMul d5 d27, coverMul d5 d28, coverMul d6 d6, coverMul d6 d7, coverMul d6 d8,
    coverMul d6 d9, coverMul d6 d10, coverMul d6 d11, coverMul d6 d12, coverMul d6 d13, coverMul d6 d14, coverMul d6 d15,
    coverMul d6 d16, coverMul d6 d17, coverMul d6 d18, coverMul d6 d19, coverMul d6 d20, coverMul d6 d21, coverMul d6 d22,
    coverMul d6 d23, coverMul d6 d24, coverMul d6 d25, coverMul d6 d26, coverMul d6 d27, coverMul d6 d28, coverMul d7 d7,
    coverMul d7 d8, coverMul d7 d9, coverMul d7 d10, coverMul d7 d11, coverMul d7 d12, coverMul d7 d13, coverMul d7 d14,
    coverMul d7 d15, coverMul d7 d16, coverMul d7 d17, coverMul d7 d18, coverMul d7 d19, coverMul d7 d20, coverMul d7 d21,
    coverMul d7 d22, coverMul d7 d23, coverMul d7 d24, coverMul d7 d25, coverMul d7 d26, coverMul d7 d27, coverMul d7 d28,
    coverMul d8 d8, coverMul d8 d9, coverMul d8 d10, coverMul d8 d11, coverMul d8 d12, coverMul d8 d13, coverMul d8 d14,
    coverMul d8 d15, coverMul d8 d16, coverMul d8 d17, coverMul d8 d18, coverMul d8 d19, coverMul d8 d20, coverMul d8 d21,
    coverMul d8 d22, coverMul d8 d23, coverMul d8 d24, coverMul d8 d25, coverMul d8 d26, coverMul d8 d27, coverMul d8 d28,
    coverMul d9 d9, coverMul d9 d10, coverMul d9 d11, coverMul d9 d12, coverMul d9 d13, coverMul d9 d14, coverMul d9 d15,
    coverMul d9 d16, coverMul d9 d17, coverMul d9 d18, coverMul d9 d19, coverMul d9 d20, coverMul d9 d21, coverMul d9 d22,
    coverMul d9 d23, coverMul d9 d24, coverMul d9 d25, coverMul d9 d26, coverMul d9 d27, coverMul d9 d28, coverMul d10 d10,
    coverMul d10 d11, coverMul d10 d12, coverMul d10 d13, coverMul d10 d14, coverMul d10 d15, coverMul d10 d16, coverMul d10 d17,
    coverMul d10 d18, coverMul d10 d19, coverMul d10 d20, coverMul d10 d21, coverMul d10 d22, coverMul d10 d23, coverMul d10 d24,
    coverMul d10 d25, coverMul d10 d26, coverMul d10 d27, coverMul d10 d28, coverMul d11 d11, coverMul d11 d12, coverMul d11 d13,
    coverMul d11 d14, coverMul d11 d15, coverMul d11 d16, coverMul d11 d17, coverMul d11 d18, coverMul d11 d19, coverMul d11 d20,
    coverMul d11 d21, coverMul d11 d22, coverMul d11 d23, coverMul d11 d24, coverMul d11 d25, coverMul d11 d26, coverMul d11 d27,
    coverMul d11 d28, coverMul d12 d12, coverMul d12 d13, coverMul d12 d14, coverMul d12 d15, coverMul d12 d16, coverMul d12 d17,
    coverMul d12 d18, coverMul d12 d19, coverMul d12 d20, coverMul d12 d21, coverMul d12 d22, coverMul d12 d23, coverMul d12 d24,
    coverMul d12 d25, coverMul d12 d26, coverMul d12 d27, coverMul d12 d28, coverMul d13 d13, coverMul d13 d14, coverMul d13 d15,
    coverMul d13 d16, coverMul d13 d17, coverMul d13 d18, coverMul d13 d19, coverMul d13 d20, coverMul d13 d21, coverMul d13 d22,
    coverMul d13 d23, coverMul d13 d24, coverMul d13 d25, coverMul d13 d26, coverMul d13 d27, coverMul d13 d28, coverMul d14 d14,
    coverMul d14 d15, coverMul d14 d16, coverMul d14 d17, coverMul d14 d18, coverMul d14 d19, coverMul d14 d20, coverMul d14 d21,
    coverMul d14 d22, coverMul d14 d23, coverMul d14 d24, coverMul d14 d25, coverMul d14 d26, coverMul d14 d27, coverMul d14 d28,
    coverMul d15 d15, coverMul d15 d16, coverMul d15 d17, coverMul d15 d18, coverMul d15 d19, coverMul d15 d20, coverMul d15 d21,
    coverMul d15 d22, coverMul d15 d23, coverMul d15 d24, coverMul d15 d25, coverMul d15 d26, coverMul d15 d27, coverMul d15 d28,
    coverMul d16 d16, coverMul d16 d17, coverMul d16 d18, coverMul d16 d19, coverMul d16 d20, coverMul d16 d21, coverMul d16 d22,
    coverMul d16 d23, coverMul d16 d24, coverMul d16 d25, coverMul d16 d26, coverMul d16 d27, coverMul d16 d28, coverMul d17 d17,
    coverMul d17 d18, coverMul d17 d19, coverMul d17 d20, coverMul d17 d21, coverMul d17 d22, coverMul d17 d23, coverMul d17 d24,
    coverMul d17 d25, coverMul d17 d26, coverMul d17 d27, coverMul d17 d28, coverMul d18 d18, coverMul d18 d19, coverMul d18 d20,
    coverMul d18 d21, coverMul d18 d22, coverMul d18 d23, coverMul d18 d24, coverMul d18 d25, coverMul d18 d26, coverMul d18 d27,
    coverMul d18 d28, coverMul d19 d19, coverMul d19 d20, coverMul d19 d21, coverMul d19 d22, coverMul d19 d23, coverMul d19 d24,
    coverMul d19 d25, coverMul d19 d26, coverMul d19 d27, coverMul d19 d28, coverMul d20 d20, coverMul d20 d21, coverMul d20 d22,
    coverMul d20 d23, coverMul d20 d24, coverMul d20 d25, coverMul d20 d26, coverMul d20 d27, coverMul d20 d28, coverMul d21 d21,
    coverMul d21 d22, coverMul d21 d23, coverMul d21 d24, coverMul d21 d25, coverMul d21 d26, coverMul d21 d27, coverMul d21 d28,
    coverMul d22 d22, coverMul d22 d23, coverMul d22 d24, coverMul d22 d25, coverMul d22 d26, coverMul d22 d27, coverMul d22 d28,
    coverMul d23 d23, coverMul d23 d24, coverMul d23 d25, coverMul d23 d26, coverMul d23 d27, coverMul d23 d28, coverMul d24 d24,
    coverMul d24 d25, coverMul d24 d26, coverMul d24 d27, coverMul d24 d28, coverMul d25 d25, coverMul d25 d26, coverMul d25 d27,
    coverMul d25 d28, coverMul d26 d26, coverMul d26 d27, coverMul d26 d28, coverMul d27 d27, coverMul d27 d28, coverMul d28 d28, trivial⟩
  · norm_num [ljEnergy,pairs8,U8] at he ⊢
    linarith only [he]
  · have hv := stationary_virial_identity X hs.dilation
    norm_num [pairs8,-inv_pow] at hv
    unfold tau
    linarith only [hv]

def target (c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20 c21 x21 y21 c22 x22 y22 c23 x23 y23 c24 x24 y24 c25 x25 y25 c26 x26 y26 c27 x27 y27 : ℤ) : Row := [
    2378578703058000000000000000000000000000000 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8 - c9 - c10 - c11 - c12 - c13 - c14 - c15 - c16 - c17 - c18 - c19 - c20 - c21 - c22 - c23 - c24 - c25 - c26 - c27, -x0, -x1, -x2, -x3, -x4, -x5, -x6, -x7, -x8,
    -x9, -x10, -x11, -x12, -x13, -x14, -x15, -x16, -x17, -x18,
    -x19, -x20, -x21, -x22, -x23, -x24, -x25, -x26, -x27, -y0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, -y1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, -y2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -y3, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, -y4, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, -y5,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, -y6, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, -y7, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, -y8, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, -y9, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, -y10, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, -y11, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, -y12,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, -y13, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -y14, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, -y15, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, -y16, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, -y17,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -y18, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -y19, 0, 0, 0, 0, 0, 0, 0, 0, -y20,
    0, 0, 0, 0, 0, 0, 0, -y21, 0, 0,
    0, 0, 0, 0, -y22, 0, 0, 0, 0, 0,
    -y23, 0, 0, 0, 0, -y24, 0, 0, 0, -y25,
    0, 0, -y26, 0, -y27]

set_option maxHeartbeats 36000000 in
theorem finish {X : Config 8} (h : Context X) {g : Row} (hg : Valid (lift X) g)
    {v c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20 c21 x21 y21 c22 x22 y22 c23 x23 y23 c24 x24 y24 c25 x25 y25 c26 x26 y26 c27 x27 y27 : ℤ}
    (s0 : 0 ≤ (Scalar.mk c0 x0 y0 120000000000000000000000000000000000000000 v).val (sqDist X 0 1))
    (s1 : 0 ≤ (Scalar.mk c1 x1 y1 120000000000000000000000000000000000000000 v).val (sqDist X 0 2))
    (s2 : 0 ≤ (Scalar.mk c2 x2 y2 120000000000000000000000000000000000000000 v).val (sqDist X 0 3))
    (s3 : 0 ≤ (Scalar.mk c3 x3 y3 120000000000000000000000000000000000000000 v).val (sqDist X 0 4))
    (s4 : 0 ≤ (Scalar.mk c4 x4 y4 120000000000000000000000000000000000000000 v).val (sqDist X 0 5))
    (s5 : 0 ≤ (Scalar.mk c5 x5 y5 120000000000000000000000000000000000000000 v).val (sqDist X 0 6))
    (s6 : 0 ≤ (Scalar.mk c6 x6 y6 120000000000000000000000000000000000000000 v).val (sqDist X 0 7))
    (s7 : 0 ≤ (Scalar.mk c7 x7 y7 120000000000000000000000000000000000000000 v).val (sqDist X 1 2))
    (s8 : 0 ≤ (Scalar.mk c8 x8 y8 120000000000000000000000000000000000000000 v).val (sqDist X 1 3))
    (s9 : 0 ≤ (Scalar.mk c9 x9 y9 120000000000000000000000000000000000000000 v).val (sqDist X 1 4))
    (s10 : 0 ≤ (Scalar.mk c10 x10 y10 120000000000000000000000000000000000000000 v).val (sqDist X 1 5))
    (s11 : 0 ≤ (Scalar.mk c11 x11 y11 120000000000000000000000000000000000000000 v).val (sqDist X 1 6))
    (s12 : 0 ≤ (Scalar.mk c12 x12 y12 120000000000000000000000000000000000000000 v).val (sqDist X 1 7))
    (s13 : 0 ≤ (Scalar.mk c13 x13 y13 120000000000000000000000000000000000000000 v).val (sqDist X 2 3))
    (s14 : 0 ≤ (Scalar.mk c14 x14 y14 120000000000000000000000000000000000000000 v).val (sqDist X 2 4))
    (s15 : 0 ≤ (Scalar.mk c15 x15 y15 120000000000000000000000000000000000000000 v).val (sqDist X 2 5))
    (s16 : 0 ≤ (Scalar.mk c16 x16 y16 120000000000000000000000000000000000000000 v).val (sqDist X 2 6))
    (s17 : 0 ≤ (Scalar.mk c17 x17 y17 120000000000000000000000000000000000000000 v).val (sqDist X 2 7))
    (s18 : 0 ≤ (Scalar.mk c18 x18 y18 120000000000000000000000000000000000000000 v).val (sqDist X 3 4))
    (s19 : 0 ≤ (Scalar.mk c19 x19 y19 120000000000000000000000000000000000000000 v).val (sqDist X 3 5))
    (s20 : 0 ≤ (Scalar.mk c20 x20 y20 120000000000000000000000000000000000000000 v).val (sqDist X 3 6))
    (s21 : 0 ≤ (Scalar.mk c21 x21 y21 120000000000000000000000000000000000000000 v).val (sqDist X 3 7))
    (s22 : 0 ≤ (Scalar.mk c22 x22 y22 120000000000000000000000000000000000000000 v).val (sqDist X 4 5))
    (s23 : 0 ≤ (Scalar.mk c23 x23 y23 120000000000000000000000000000000000000000 v).val (sqDist X 4 6))
    (s24 : 0 ≤ (Scalar.mk c24 x24 y24 120000000000000000000000000000000000000000 v).val (sqDist X 4 7))
    (s25 : 0 ≤ (Scalar.mk c25 x25 y25 120000000000000000000000000000000000000000 v).val (sqDist X 5 6))
    (s26 : 0 ≤ (Scalar.mk c26 x26 y26 120000000000000000000000000000000000000000 v).val (sqDist X 5 7))
    (s27 : 0 ≤ (Scalar.mk c27 x27 y27 120000000000000000000000000000000000000000 v).val (sqDist X 6 7))
    (ok : 0 < lower (plus (target c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20 c21 x21 y21 c22 x22 y22 c23 x23 y23 c24 x24 y24 c25 x25 y25 c26 x26 y26 c27 x27 y27) (times (-1) g)) bounds) : False := by
  refine contradiction _ h.cover hg ?_ ok
  have hc := h.energy
  simp only [target,dot,lift,Scalar.val,LJ2DSeparationAndWitness.ljPair,ljPair,U8] at *
  push_cast at *
  linarith only [hc,congrArg (fun z : ℝ => (v:ℝ)*z) h.virial,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27]

end
end Pure3DLJ8.Replay
