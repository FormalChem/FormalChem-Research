module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Diameter

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

/-- Squared base edge, lateral edge and polar axis of a triangular bipyramid. -/
def axis (b c : ℝ) := 4*c - 4*b/3
def target (b c : ℝ) (p : Pair) := if p.1 < 2 then c else b
def coeff (p : Pair) : ℝ := if p.1 < 2 then -1/5 else 2/15
def err (X : Config 5) (b c : ℝ) (p : Pair) := q X p - target b c p
def variance (X : Config 5) (b c : ℝ) := ∑ p ∈ rest, err X b c p ^ 2
def linear (X : Config 5) (b c : ℝ) := ∑ p ∈ rest, err X b c p * coeff p

def A (z : Weights) := (z 0 - z 1)^2/2
def B (z : Weights) :=
  (z 2 + (z 0 + z 1)/3)^2 + (z 3 + (z 0 + z 1)/3)^2 + (z 4 + (z 0 + z 1)/3)^2

theorem coords {X : Config 5} {z : Weights} (hs : Stress X z) :
    z 4 = -(z 0 + z 1 + z 2 + z 3) ∧
    (z 0)^2 + (z 1)^2 + (z 2)^2 + (z 3)^2 + (z 4)^2 = 1 := by
  have hu := hs.unit
  have h0 := hs.zero
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hu h0
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) = 0 at h0
  change (z 0)^2 + ((z 1)^2 + ((z 2)^2 + ((z 3)^2 + (z 4)^2))) = 1 at hu
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
theorem deviation {X : Config 5} {z : Weights} (hs : Stress X z) :
    (∑ p ∈ rest, (w z p - coeff p)^2) ≤ A z + B z := by
  obtain ⟨h4,hu⟩ := coords hs
  have hi : 2 * (∑ p ∈ rest, (w z p - coeff p)^2) +
      2 * (z 0 * z 1 - 3/10)^2 +
      ((z 0)^2 - 3/10)^2 + ((z 1)^2 - 3/10)^2 +
      ((z 2)^2 - 2/15)^2 + ((z 3)^2 - 2/15)^2 + ((z 4)^2 - 2/15)^2 =
      2 * (A z + B z) + ((z 0)^2 + (z 1)^2 + (z 2)^2 + (z 3)^2 + (z 4)^2 - 1)^2 := by
    rw [rest_sum]
    norm_num [coeff, w, A, B, Fin.lt_def, h4]
    ring
  rw [hu] at hi
  linarith only [hi, sq_nonneg (z 0 * z 1 - 3/10), sq_nonneg ((z 0)^2 - 3/10),
    sq_nonneg ((z 1)^2 - 3/10), sq_nonneg ((z 2)^2 - 2/15),
    sq_nonneg ((z 3)^2 - 2/15), sq_nonneg ((z 4)^2 - 2/15)]

theorem shape {X : Config 5} {z : Weights} (hs : Stress X z) (a b c : ℝ) :
    (∑ p ∈ rest, target b c p * w z p) + a * w z tip =
      3/10 * (a - axis b c) * (1 - (A z + B z)) - a/2 * A z - b/2 * B z := by
  obtain ⟨h4,hu⟩ := coords hs
  rw [rest_sum, ← hu]
  norm_num [target,w,tip,axis,A,B,Fin.lt_def,h4]
  ring

theorem axis_control {X : Config 5} {b c : ℝ} (ha : 24/10 ≤ q X tip)
    (hb : 99/100 ≤ b) (hd : axis b c ≤ 27/10) :
    axis b c - q X tip ≤ 10/3 * linear X b c + 5/2 * variance X b c := by
  obtain ⟨z,hs⟩ := stress_exists X
  have h := hs.null
  rw [split] at h
  have hy : (∑ p ∈ rest, q X p * w z p) ≤
      ∑ p ∈ rest, (target b c p * w z p + err X b c p * coeff p +
        3/4 * err X b c p ^ 2 + 1/3 * (w z p - coeff p)^2) := by
    apply sum_le_sum
    intro p _
    unfold err
    linarith only [sq_nonneg (3 * (q X p - target b c p) - 2 * (w z p - coeff p))]
  simp only [sum_add_distrib, ← mul_sum] at hy
  have hv : 0 ≤ A z := by unfold A; positivity
  have hv' : 0 ≤ B z := by unfold B; positivity
  have ha' : 0 ≤ 3/10 * (q X tip - axis b c) + q X tip/2 - 1/3 := by linarith
  have hb' : 0 ≤ 3/10 * (q X tip - axis b c) + b/2 - 1/3 := by linarith
  unfold linear variance
  linarith only [shape hs (q X tip) b c, hy, h, deviation hs,
    mul_nonneg ha' hv, mul_nonneg hb' hv']

theorem linear_sq (X : Config 5) (b c : ℝ) :
    linear X b c ^ 2 ≤ 3/10 * variance X b c := by
  have he : ∑ p ∈ rest, coeff p ^ 2 ≤ 3/10 := by
    rw [rest_sum]; norm_num [coeff, Fin.lt_def]
  exact (sum_mul_sq_le_sq_mul_sq rest (err X b c) coeff).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right he (by positivity))

end
end Pure3DSubclusters
