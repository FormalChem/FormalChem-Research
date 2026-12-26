module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Ranges
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Witness

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters MorseAnd2DLJ.Pilot
namespace Pure3DLJ7.Replay
noncomputable section
set_option maxRecDepth 32768

def bounds : Bounds :=
  (den^2,den^2) :: List.replicate 252 (0,81*den^2)

structure Context (X : Config 7) (cap : ℤ) : Prop where
  cover : Covers bounds (point X)
  p0 : 0 < (sqDist X 0 1)
  p1 : 0 < (sqDist X 0 2)
  p2 : 0 < (sqDist X 0 3)
  p3 : 0 < (sqDist X 0 4)
  p4 : 0 < (sqDist X 0 5)
  p5 : 0 < (sqDist X 0 6)
  p6 : 0 < (sqDist X 1 2)
  p7 : 0 < (sqDist X 1 3)
  p8 : 0 < (sqDist X 1 4)
  p9 : 0 < (sqDist X 1 5)
  p10 : 0 < (sqDist X 1 6)
  p11 : 0 < (sqDist X 2 3)
  p12 : 0 < (sqDist X 2 4)
  p13 : 0 < (sqDist X 2 5)
  p14 : 0 < (sqDist X 2 6)
  p15 : 0 < (sqDist X 3 4)
  p16 : 0 < (sqDist X 3 5)
  p17 : 0 < (sqDist X 3 6)
  p18 : 0 < (sqDist X 4 5)
  p19 : 0 < (sqDist X 4 6)
  p20 : 0 < (sqDist X 5 6)
  energy : ljPair (sqDist X 0 1)+ljPair (sqDist X 0 2)+ljPair (sqDist X 0 3)+ljPair (sqDist X 0 4)+ljPair (sqDist X 0 5)+ljPair (sqDist X 0 6)+ljPair (sqDist X 1 2)+ljPair (sqDist X 1 3)+ljPair (sqDist X 1 4)+ljPair (sqDist X 1 5)+ljPair (sqDist X 1 6)+ljPair (sqDist X 2 3)+ljPair (sqDist X 2 4)+ljPair (sqDist X 2 5)+ljPair (sqDist X 2 6)+ljPair (sqDist X 3 4)+ljPair (sqDist X 3 5)+ljPair (sqDist X 3 6)+ljPair (sqDist X 4 5)+ljPair (sqDist X 4 6)+ljPair (sqDist X 5 6) ≤ (cap:ℝ)/100000000000
  virial : tau (sqDist X 0 1)+tau (sqDist X 0 2)+tau (sqDist X 0 3)+tau (sqDist X 0 4)+tau (sqDist X 0 5)+tau (sqDist X 0 6)+tau (sqDist X 1 2)+tau (sqDist X 1 3)+tau (sqDist X 1 4)+tau (sqDist X 1 5)+tau (sqDist X 1 6)+tau (sqDist X 2 3)+tau (sqDist X 2 4)+tau (sqDist X 2 5)+tau (sqDist X 2 6)+tau (sqDist X 3 4)+tau (sqDist X 3 5)+tau (sqDist X 3 6)+tau (sqDist X 4 5)+tau (sqDist X 4 6)+tau (sqDist X 5 6) = 0

theorem coverMul {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 9) (b : 0 ≤ y ∧ y ≤ 9) :
    ((0:ℤ):ℝ) ≤ (den:ℝ)^2*(x*y) ∧ (den:ℝ)^2*(x*y) ≤ ((81*den^2:ℤ):ℝ) := by
  push_cast
  constructor
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg a.1 b.1)
  · rw [mul_comm (81:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul a.2 b.2 b.1 (by norm_num)]) (sq_nonneg _)



theorem virial (X : Config 7) (h : Minimizer X) :
    (∑ p ∈ unorderedPairs 7, ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := by
  apply stationary_virial_identity
  apply dilation_stationary_of_isLocalExtr
  left
  have h1 : dilate 1 X = X := by ext; simp [dilate]
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  change ljEnergy (dilate 1 X) ≤ ljEnergy (dilate t X)
  rw [h1]
  apply h.2
  intro i j hn
  have e : sqDist (dilate t X) i j = t^2*sqDist X i j := by
    simp only [dilate,sqDist,Fin.sum_univ_three]
    ring
  rw [e]
  exact mul_pos (sq_pos_of_pos ht) (h.1 i j hn)

set_option maxHeartbeats 6000000 in
theorem context (X : Config 7) (h : Minimizer X) {cap : ℤ}
    (he : ljEnergy X ≤ (cap:ℝ)/100000000000)
    (hd : ∀ i j, i ≠ j → sqDist X i j ≤ 9) : Context X cap := by
  have d0 : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 9 := by norm_num
  have v : ((den^2:ℤ):ℝ) ≤ (den:ℝ)^2*(1*1) ∧ (den:ℝ)^2*(1*1) ≤ ((den^2:ℤ):ℝ) := by simp
  have d1 : 0 ≤ (sqDist X 0 1) ∧ (sqDist X 0 1) ≤ 9 :=
    ⟨(h.1 0 1 (by decide)).le,(hd 0 1 (by decide))⟩
  have d2 : 0 ≤ (sqDist X 0 2) ∧ (sqDist X 0 2) ≤ 9 :=
    ⟨(h.1 0 2 (by decide)).le,(hd 0 2 (by decide))⟩
  have d3 : 0 ≤ (sqDist X 0 3) ∧ (sqDist X 0 3) ≤ 9 :=
    ⟨(h.1 0 3 (by decide)).le,(hd 0 3 (by decide))⟩
  have d4 : 0 ≤ (sqDist X 0 4) ∧ (sqDist X 0 4) ≤ 9 :=
    ⟨(h.1 0 4 (by decide)).le,(hd 0 4 (by decide))⟩
  have d5 : 0 ≤ (sqDist X 0 5) ∧ (sqDist X 0 5) ≤ 9 :=
    ⟨(h.1 0 5 (by decide)).le,(hd 0 5 (by decide))⟩
  have d6 : 0 ≤ (sqDist X 0 6) ∧ (sqDist X 0 6) ≤ 9 :=
    ⟨(h.1 0 6 (by decide)).le,(hd 0 6 (by decide))⟩
  have d7 : 0 ≤ (sqDist X 1 2) ∧ (sqDist X 1 2) ≤ 9 :=
    ⟨(h.1 1 2 (by decide)).le,(hd 1 2 (by decide))⟩
  have d8 : 0 ≤ (sqDist X 1 3) ∧ (sqDist X 1 3) ≤ 9 :=
    ⟨(h.1 1 3 (by decide)).le,(hd 1 3 (by decide))⟩
  have d9 : 0 ≤ (sqDist X 1 4) ∧ (sqDist X 1 4) ≤ 9 :=
    ⟨(h.1 1 4 (by decide)).le,(hd 1 4 (by decide))⟩
  have d10 : 0 ≤ (sqDist X 1 5) ∧ (sqDist X 1 5) ≤ 9 :=
    ⟨(h.1 1 5 (by decide)).le,(hd 1 5 (by decide))⟩
  have d11 : 0 ≤ (sqDist X 1 6) ∧ (sqDist X 1 6) ≤ 9 :=
    ⟨(h.1 1 6 (by decide)).le,(hd 1 6 (by decide))⟩
  have d12 : 0 ≤ (sqDist X 2 3) ∧ (sqDist X 2 3) ≤ 9 :=
    ⟨(h.1 2 3 (by decide)).le,(hd 2 3 (by decide))⟩
  have d13 : 0 ≤ (sqDist X 2 4) ∧ (sqDist X 2 4) ≤ 9 :=
    ⟨(h.1 2 4 (by decide)).le,(hd 2 4 (by decide))⟩
  have d14 : 0 ≤ (sqDist X 2 5) ∧ (sqDist X 2 5) ≤ 9 :=
    ⟨(h.1 2 5 (by decide)).le,(hd 2 5 (by decide))⟩
  have d15 : 0 ≤ (sqDist X 2 6) ∧ (sqDist X 2 6) ≤ 9 :=
    ⟨(h.1 2 6 (by decide)).le,(hd 2 6 (by decide))⟩
  have d16 : 0 ≤ (sqDist X 3 4) ∧ (sqDist X 3 4) ≤ 9 :=
    ⟨(h.1 3 4 (by decide)).le,(hd 3 4 (by decide))⟩
  have d17 : 0 ≤ (sqDist X 3 5) ∧ (sqDist X 3 5) ≤ 9 :=
    ⟨(h.1 3 5 (by decide)).le,(hd 3 5 (by decide))⟩
  have d18 : 0 ≤ (sqDist X 3 6) ∧ (sqDist X 3 6) ≤ 9 :=
    ⟨(h.1 3 6 (by decide)).le,(hd 3 6 (by decide))⟩
  have d19 : 0 ≤ (sqDist X 4 5) ∧ (sqDist X 4 5) ≤ 9 :=
    ⟨(h.1 4 5 (by decide)).le,(hd 4 5 (by decide))⟩
  have d20 : 0 ≤ (sqDist X 4 6) ∧ (sqDist X 4 6) ≤ 9 :=
    ⟨(h.1 4 6 (by decide)).le,(hd 4 6 (by decide))⟩
  have d21 : 0 ≤ (sqDist X 5 6) ∧ (sqDist X 5 6) ≤ 9 :=
    ⟨(h.1 5 6 (by decide)).le,(hd 5 6 (by decide))⟩
  refine ⟨?_,h.1 0 1 (by decide),h.1 0 2 (by decide),h.1 0 3 (by decide),h.1 0 4 (by decide),h.1 0 5 (by decide),h.1 0 6 (by decide),h.1 1 2 (by decide),h.1 1 3 (by decide),h.1 1 4 (by decide),h.1 1 5 (by decide),h.1 1 6 (by decide),h.1 2 3 (by decide),h.1 2 4 (by decide),h.1 2 5 (by decide),h.1 2 6 (by decide),h.1 3 4 (by decide),h.1 3 5 (by decide),h.1 3 6 (by decide),h.1 4 5 (by decide),h.1 4 6 (by decide),h.1 5 6 (by decide),?_,?_⟩
  · exact ⟨v,coverMul d0 d1, coverMul d0 d2, coverMul d0 d3, coverMul d0 d4, coverMul d0 d5, coverMul d0 d6, coverMul d0 d7, coverMul d0 d8, coverMul d0 d9, coverMul d0 d10, coverMul d0 d11, coverMul d0 d12, coverMul d0 d13, coverMul d0 d14, coverMul d0 d15, coverMul d0 d16, coverMul d0 d17, coverMul d0 d18, coverMul d0 d19, coverMul d0 d20, coverMul d0 d21, coverMul d1 d1, coverMul d1 d2, coverMul d1 d3, coverMul d1 d4, coverMul d1 d5, coverMul d1 d6, coverMul d1 d7, coverMul d1 d8, coverMul d1 d9, coverMul d1 d10, coverMul d1 d11, coverMul d1 d12, coverMul d1 d13, coverMul d1 d14, coverMul d1 d15, coverMul d1 d16, coverMul d1 d17, coverMul d1 d18, coverMul d1 d19, coverMul d1 d20, coverMul d1 d21, coverMul d2 d2, coverMul d2 d3, coverMul d2 d4, coverMul d2 d5, coverMul d2 d6, coverMul d2 d7, coverMul d2 d8, coverMul d2 d9, coverMul d2 d10, coverMul d2 d11, coverMul d2 d12, coverMul d2 d13, coverMul d2 d14, coverMul d2 d15, coverMul d2 d16, coverMul d2 d17, coverMul d2 d18, coverMul d2 d19, coverMul d2 d20, coverMul d2 d21, coverMul d3 d3, coverMul d3 d4, coverMul d3 d5, coverMul d3 d6, coverMul d3 d7, coverMul d3 d8, coverMul d3 d9, coverMul d3 d10, coverMul d3 d11, coverMul d3 d12, coverMul d3 d13, coverMul d3 d14, coverMul d3 d15, coverMul d3 d16, coverMul d3 d17, coverMul d3 d18, coverMul d3 d19, coverMul d3 d20, coverMul d3 d21, coverMul d4 d4, coverMul d4 d5, coverMul d4 d6, coverMul d4 d7, coverMul d4 d8, coverMul d4 d9, coverMul d4 d10, coverMul d4 d11, coverMul d4 d12, coverMul d4 d13, coverMul d4 d14, coverMul d4 d15, coverMul d4 d16, coverMul d4 d17, coverMul d4 d18, coverMul d4 d19, coverMul d4 d20, coverMul d4 d21, coverMul d5 d5, coverMul d5 d6, coverMul d5 d7, coverMul d5 d8, coverMul d5 d9, coverMul d5 d10, coverMul d5 d11, coverMul d5 d12, coverMul d5 d13, coverMul d5 d14, coverMul d5 d15, coverMul d5 d16, coverMul d5 d17, coverMul d5 d18, coverMul d5 d19, coverMul d5 d20, coverMul d5 d21, coverMul d6 d6, coverMul d6 d7, coverMul d6 d8, coverMul d6 d9, coverMul d6 d10, coverMul d6 d11, coverMul d6 d12, coverMul d6 d13, coverMul d6 d14, coverMul d6 d15, coverMul d6 d16, coverMul d6 d17, coverMul d6 d18, coverMul d6 d19, coverMul d6 d20, coverMul d6 d21, coverMul d7 d7, coverMul d7 d8, coverMul d7 d9, coverMul d7 d10, coverMul d7 d11, coverMul d7 d12, coverMul d7 d13, coverMul d7 d14, coverMul d7 d15, coverMul d7 d16, coverMul d7 d17, coverMul d7 d18, coverMul d7 d19, coverMul d7 d20, coverMul d7 d21, coverMul d8 d8, coverMul d8 d9, coverMul d8 d10, coverMul d8 d11, coverMul d8 d12, coverMul d8 d13, coverMul d8 d14, coverMul d8 d15, coverMul d8 d16, coverMul d8 d17, coverMul d8 d18, coverMul d8 d19, coverMul d8 d20, coverMul d8 d21, coverMul d9 d9, coverMul d9 d10, coverMul d9 d11, coverMul d9 d12, coverMul d9 d13, coverMul d9 d14, coverMul d9 d15, coverMul d9 d16, coverMul d9 d17, coverMul d9 d18, coverMul d9 d19, coverMul d9 d20, coverMul d9 d21, coverMul d10 d10, coverMul d10 d11, coverMul d10 d12, coverMul d10 d13, coverMul d10 d14, coverMul d10 d15, coverMul d10 d16, coverMul d10 d17, coverMul d10 d18, coverMul d10 d19, coverMul d10 d20, coverMul d10 d21, coverMul d11 d11, coverMul d11 d12, coverMul d11 d13, coverMul d11 d14, coverMul d11 d15, coverMul d11 d16, coverMul d11 d17, coverMul d11 d18, coverMul d11 d19, coverMul d11 d20, coverMul d11 d21, coverMul d12 d12, coverMul d12 d13, coverMul d12 d14, coverMul d12 d15, coverMul d12 d16, coverMul d12 d17, coverMul d12 d18, coverMul d12 d19, coverMul d12 d20, coverMul d12 d21, coverMul d13 d13, coverMul d13 d14, coverMul d13 d15, coverMul d13 d16, coverMul d13 d17, coverMul d13 d18, coverMul d13 d19, coverMul d13 d20, coverMul d13 d21, coverMul d14 d14, coverMul d14 d15, coverMul d14 d16, coverMul d14 d17, coverMul d14 d18, coverMul d14 d19, coverMul d14 d20, coverMul d14 d21, coverMul d15 d15, coverMul d15 d16, coverMul d15 d17, coverMul d15 d18, coverMul d15 d19, coverMul d15 d20, coverMul d15 d21, coverMul d16 d16, coverMul d16 d17, coverMul d16 d18, coverMul d16 d19, coverMul d16 d20, coverMul d16 d21, coverMul d17 d17, coverMul d17 d18, coverMul d17 d19, coverMul d17 d20, coverMul d17 d21, coverMul d18 d18, coverMul d18 d19, coverMul d18 d20, coverMul d18 d21, coverMul d19 d19, coverMul d19 d20, coverMul d19 d21, coverMul d20 d20, coverMul d20 d21, coverMul d21 d21,trivial⟩
  · norm_num [ljEnergy,pairs7] at he
    linarith only [he]
  · have hv := virial X h
    norm_num [pairs7,-inv_pow] at hv
    unfold tau
    linarith only [hv]

def target (cap : ℤ) (c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20 : ℤ) : Row := [
    -cap*1000000000000000000000000000000000 - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8 - c9 - c10 - c11 - c12 - c13 - c14 - c15 - c16 - c17 - c18 - c19 - c20, -x0, -x1, -x2, -x3,
    -x4, -x5, -x6, -x7, -x8,
    -x9, -x10, -x11, -x12, -x13,
    -x14, -x15, -x16, -x17, -x18,
    -x19, -x20, -y0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y1, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y2, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, -y3, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    -y4, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, -y5, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y6, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y7, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, -y8, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    -y9, 0, 0, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, -y10, 0, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y11, 0,
    0, 0, 0, 0, 0,
    0, 0, 0, -y12, 0,
    0, 0, 0, 0, 0,
    0, 0, -y13, 0, 0,
    0, 0, 0, 0, 0,
    -y14, 0, 0, 0, 0,
    0, 0, -y15, 0, 0,
    0, 0, 0, -y16, 0,
    0, 0, 0, -y17, 0,
    0, 0, -y18, 0, 0,
    -y19, 0, -y20]

set_option maxHeartbeats 16000000 in
theorem finish {X : Config 7} {cap : ℤ} (h : Context X cap) {g : Row} (hg : Valid (point X) g)
    {v c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20 : ℤ}
    (s0 : 0 ≤ (Scalar.mk c0 x0 y0 100000000000000000000000000000000000000000000 v).val (sqDist X 0 1))
    (s1 : 0 ≤ (Scalar.mk c1 x1 y1 100000000000000000000000000000000000000000000 v).val (sqDist X 0 2))
    (s2 : 0 ≤ (Scalar.mk c2 x2 y2 100000000000000000000000000000000000000000000 v).val (sqDist X 0 3))
    (s3 : 0 ≤ (Scalar.mk c3 x3 y3 100000000000000000000000000000000000000000000 v).val (sqDist X 0 4))
    (s4 : 0 ≤ (Scalar.mk c4 x4 y4 100000000000000000000000000000000000000000000 v).val (sqDist X 0 5))
    (s5 : 0 ≤ (Scalar.mk c5 x5 y5 100000000000000000000000000000000000000000000 v).val (sqDist X 0 6))
    (s6 : 0 ≤ (Scalar.mk c6 x6 y6 100000000000000000000000000000000000000000000 v).val (sqDist X 1 2))
    (s7 : 0 ≤ (Scalar.mk c7 x7 y7 100000000000000000000000000000000000000000000 v).val (sqDist X 1 3))
    (s8 : 0 ≤ (Scalar.mk c8 x8 y8 100000000000000000000000000000000000000000000 v).val (sqDist X 1 4))
    (s9 : 0 ≤ (Scalar.mk c9 x9 y9 100000000000000000000000000000000000000000000 v).val (sqDist X 1 5))
    (s10 : 0 ≤ (Scalar.mk c10 x10 y10 100000000000000000000000000000000000000000000 v).val (sqDist X 1 6))
    (s11 : 0 ≤ (Scalar.mk c11 x11 y11 100000000000000000000000000000000000000000000 v).val (sqDist X 2 3))
    (s12 : 0 ≤ (Scalar.mk c12 x12 y12 100000000000000000000000000000000000000000000 v).val (sqDist X 2 4))
    (s13 : 0 ≤ (Scalar.mk c13 x13 y13 100000000000000000000000000000000000000000000 v).val (sqDist X 2 5))
    (s14 : 0 ≤ (Scalar.mk c14 x14 y14 100000000000000000000000000000000000000000000 v).val (sqDist X 2 6))
    (s15 : 0 ≤ (Scalar.mk c15 x15 y15 100000000000000000000000000000000000000000000 v).val (sqDist X 3 4))
    (s16 : 0 ≤ (Scalar.mk c16 x16 y16 100000000000000000000000000000000000000000000 v).val (sqDist X 3 5))
    (s17 : 0 ≤ (Scalar.mk c17 x17 y17 100000000000000000000000000000000000000000000 v).val (sqDist X 3 6))
    (s18 : 0 ≤ (Scalar.mk c18 x18 y18 100000000000000000000000000000000000000000000 v).val (sqDist X 4 5))
    (s19 : 0 ≤ (Scalar.mk c19 x19 y19 100000000000000000000000000000000000000000000 v).val (sqDist X 4 6))
    (s20 : 0 ≤ (Scalar.mk c20 x20 y20 100000000000000000000000000000000000000000000 v).val (sqDist X 5 6))
    (ok : 0 < lower (plus (target cap c0 x0 y0 c1 x1 y1 c2 x2 y2 c3 x3 y3 c4 x4 y4 c5 x5 y5 c6 x6 y6 c7 x7 y7 c8 x8 y8 c9 x9 y9 c10 x10 y10 c11 x11 y11 c12 x12 y12 c13 x13 y13 c14 x14 y14 c15 x15 y15 c16 x16 y16 c17 x17 y17 c18 x18 y18 c19 x19 y19 c20 x20 y20) (times (-1) g)) bounds) : False := by
  refine contradiction _ h.cover hg ?_ ok
  have hc := h.energy
  simp only [target,dot,point,Scalar.val,LJ2DSeparationAndWitness.ljPair,ljPair] at *
  push_cast at *
  linarith only [hc,congrArg (fun z : ℝ => (v:ℝ)*z) h.virial,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20]


end
end Pure3DLJ7.Replay
