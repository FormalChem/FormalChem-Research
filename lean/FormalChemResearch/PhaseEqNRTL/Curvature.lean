module

public import FormalChemResearch.PhaseEqNRTL.Columns
public import FormalChemResearch.PhaseEqNRTL.Differential

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

variable {d b : ℝ}

theorem nrtl_ideal_curvature_lower (hx : x ∈ OpenSimplex n) (v : Amounts n) :
    (∑ i, |v i|)^2 ≤ ∑ i, v i ^ 2 / x i := by
  let r := ∑ i, |v i|
  have sq (i : Fin n) : 2 * r * |v i| ≤ v i ^ 2 / x i + r ^ 2 * x i := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (hx.1 i)]
    nlinarith [sq_nonneg (r * x i - |v i|), sq_abs (v i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => sq i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ i, x i = 1 from hx.2] at h
  dsimp [r] at h
  linarith

theorem nrtl_ideal_curvature_sharp :
    ∃ y w : Amounts 3, y ∈ OpenSimplex 3 ∧ ∑ i, w i = 0 ∧ w ≠ 0 ∧
      (∑ i, |w i|)^2 = ∑ i, w i ^ 2 / y i := by
  refine ⟨![1/6,1/3,1/2], ![1/6,1/3,-1/2], ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [mem_ofPred_eq, Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · intro h; have := congrFun h 2; norm_num at this
  · norm_num [Fin.sum_univ_three]

private theorem tangent_estimate (i : Fin n) {u : Amounts n} {c D : ℝ} (hD : 0 < D)
    (h : ∀ j k, u j - u k ≤ 2*c*D) (hv : ∑ j, v j = 0) :
    |(∑ j, u j * v j) / D| ≤ c * ∑ j, |v j| := by
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ u ⟨i,Finset.mem_univ _⟩
  let z := u m - c*D
  have e : ∑ j, (u j - z)*v j = ∑ j, u j * v j := by
    simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv]
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, ← e, mul_right_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold z
  exact abs_le.mpr ⟨by linarith [h m j], by linarith [hm j (Finset.mem_univ _)]⟩

private theorem average (hx : x ∈ OpenSimplex n) (i : Fin n) {a c : ℝ}
    (h : ∀ m, a ≤ 2*c*G m i) : a ≤ 2*c*columnMoment G x i := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (h j) (hx.1 j).le
  simpa only [mul_assoc, ← Finset.mul_sum, show ∑ i, x i = 1 from hx.2, mul_one,
    columnMoment] using e

theorem residual_bound (H : NRTLConvexityBound τ G d b) (hg : ∀ i j, 0 < G i j)
    (hx : x ∈ OpenSimplex n) (hv : ∑ j, v j = 0) (i : Fin n) :
    |residual τ G x v i / columnMoment G x i| ≤ b * ∑ j, |v j| := by
  let u (j : Fin n) := G j i * (τ j i - ratio τ G x i)
  have e : residual τ G x v i = ∑ j, u j * v j := by
    simp only [residual, nrtlNum, columnMoment, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, u]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  apply tangent_estimate i (den_pos hg hx.1 i) _ hv
  intro j k
  let f (l : Fin n) := G j i * (τ j i - τ l i) - G k i * (τ k i - τ l i)
  have E : (u j - u k) * columnMoment G x i = ∑ l, f l * (G l i * x l) := by
    have cancel : ratio τ G x i * columnMoment G x i = nrtlNum τ G x i :=
      div_mul_cancel₀ _ (den_pos hg hx.1 i).ne'
    calc
      _ = (G j i * τ j i - G k i * τ k i) * columnMoment G x i -
          (G j i - G k i) * nrtlNum τ G x i := by rw [← cancel]; unfold u; ring
      _ = _ := by
        simp only [nrtlNum, columnMoment, Matrix.of_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, f]
        exact Finset.sum_congr rfl fun l _ => by ring
  apply (mul_le_mul_iff_of_pos_right (den_pos hg hx.1 i)).mp
  rw [E]
  conv_rhs => arg 2; unfold columnMoment
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
    (average hx i (H.shifted i j k l)) (mul_pos (hg l i) (hx.1 l)).le

theorem nrtl_excess_curvature_bound (H : NRTLConvexityBound τ G d b)
    (hg : ∀ i j, 0 < G i j) (hx : x ∈ OpenSimplex n) (hv : ∑ j, v j = 0) :
    |nrtlExcessSecondDeriv τ G x v| ≤ 2*(1+d)*b*(∑ i, |v i|)^2 := by
  let L := ∑ j, |v j|
  have estimate (i : Fin n) :
      |v i - x i * (columnMoment G v i / columnMoment G x i)| ≤ |v i| + x i * (d*L) := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (hx.1 i)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tangent_estimate (u := fun j => G j i) i (den_pos hg hx.1 i)
        (fun j k => average hx i (H.spread i j k)) hv) (hx.1 i).le)
  rw [nrtlExcessSecondDeriv, abs_mul, abs_of_pos two_pos]
  calc
    _ ≤ 2 * ∑ i, (|v i| + x i * (d*L)) * (b*L) := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) two_pos.le
      rw [abs_mul]
      exact mul_le_mul (estimate i) (residual_bound H hg hx hv i) (abs_nonneg _)
        ((abs_nonneg _).trans (estimate i))
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ i, x i = 1 from hx.2]
      unfold L
      ring

theorem nrtl_curvature_pos_of_bound (H : NRTLConvexityBound τ G d b)
    (hg : ∀ i j, 0 < G i j) (small : 2*(1+d)*b < 1) (hx : x ∈ OpenSimplex n)
    (hv : ∑ j, v j = 0) (hne : v ≠ 0) :
    0 < (∑ i, v i ^ 2 / x i) + nrtlExcessSecondDeriv τ G x v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have L : 0 < ∑ j, |v j| := Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨i,Finset.mem_univ _, abs_pos.mpr hi⟩
  have lt := mul_lt_mul_of_pos_right small (sq_pos_of_pos L)
  linarith only [lt, nrtl_ideal_curvature_lower hx v,
    (abs_le.mp (nrtl_excess_curvature_bound H hg hx hv)).1]
