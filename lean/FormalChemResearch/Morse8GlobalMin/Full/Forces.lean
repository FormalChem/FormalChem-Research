module

public import FormalChemResearch.Morse8GlobalMin.Full.Orbit

@[expose] public section


/-! A force at every vertex, in ambient coordinates. The symmetry reduction
is verified by expanding the finite sums, without assuming stationarity
in directions transverse to the four parameters. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition GeneralRigidityUniqueness

section
variable {N : ℕ}

noncomputable def edgeDot (X D : Config 3 N) (i j : Fin N) :=
  ∑ a, (X i a-X j a)*(D i a-D j a)

noncomputable def gamma (X : Config 3 N) (i j : Fin N) :=
  morseGamma 3 (morseDistance X i j)

noncomputable def loads (X : Config 3 N) (i : Fin N) (a : Fin 3) : ℝ :=
  ∑ j, gamma X i j * (X i a-X j a)

theorem sq_line (X D : Config 3 N) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => sqDist (X + t • D) i j) (2*edgeDot X D i j) 0 := by
  unfold sqDist edgeDot
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro a _
  have h (k : Fin N) := ((hasDerivAt_id (0 : ℝ)).mul_const (D k a)).const_add (X k a)
  change HasDerivAt (fun t : ℝ => ((X i a + t * D i a) - (X j a + t * D j a)) ^ 2) _ 0
  convert ((h i).sub (h j)).pow 2 using 1 <;> first | rfl | (simp; ring)

theorem morse_line (X D : Config 3 N) (hf : CollisionFree X) :
    fderiv ℝ (morseEnergy 3 3 N) X D = -6 * ∑ p ∈ unorderedPairs N,
      gamma X p.1 p.2 * edgeDot X D p.1 p.2 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • D) D 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const D).const_add X)
  apply (HasFDerivAt.comp_hasDerivAt_of_eq 0 (cluster_differentiable X hf).hasFDerivAt hline
    (show X = X + (0 : ℝ) • D by simp)).unique
  unfold morseEnergy energy GeneralSoundnessKernel.pairEnergy
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro p hp
  have hq := sq_line X D p.1 p.2
  have hq0 : sqDist (X + (0 : ℝ) • D) p.1 p.2 = sqDist X p.1 p.2 := by simp
  have hr := hq.sqrt (by rw [hq0]; exact (hf _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)).ne')
  have hh := (((((hr.const_sub 1).const_mul 3).exp).sub_const 1).pow 2).sub_const 1
  rw [hq0] at hh
  convert hh using 1 <;> first | rfl | (unfold gamma morseGamma morseU morseDistance; ring)

private theorem work_eq (X D : Config 3 N) :
    (∑ p ∈ unorderedPairs N, gamma X p.1 p.2 * edgeDot X D p.1 p.2) =
    ∑ i, ∑ a, loads X i a * D i a := by
  let W := fun i j => ∑ a, gamma X i j * (X i a-X j a)*D i a
  have hv (i j : Fin N) : gamma X i j * edgeDot X D i j = W i j + W j i := by
    have hs : sqDist X j i = sqDist X i j := Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    unfold W edgeDot gamma morseDistance
    rw [hs,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs (i j : Fin N) : W i j =
      (if i < j then W i j else 0) + (if j < i then W i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h, not_lt_of_ge h.le]
    · simp [h,W]
    · simp [h, not_lt_of_ge h.le]
  have hm (i : Fin N) : (∑ a, loads X i a*D i a) = ∑ j, W i j := by
    simp only [W,loads,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold unorderedPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [hm]
  conv_rhs => arg 2; ext i; arg 2; ext j; rw [hs]
  simp only [hv,ite_add_zero,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin N => if j < i then W i j else 0)]

theorem stationary_iff_loads (X : Config 3 N) (hf : CollisionFree X) :
    Stationary (morseEnergy 3 3 N) X ↔ ∀ i a, loads X i a = 0 := by
  constructor
  · intro hs i a
    let D : Config 3 N := fun j b => if i = j ∧ a = b then 1 else 0
    have h := morse_line X D hf
    erw [hs.2,work_eq] at h
    simp [D,ite_and] at h
    change (0:ℝ) = -(6 * loads X i a) at h
    linarith only [h]
  · intro h
    refine ⟨cluster_differentiable X hf,ContinuousLinearMap.ext fun D => ?_⟩
    erw [morse_line X D hf,work_eq]
    simp [h]

end

set_option maxHeartbeats 5000000 in
private theorem loads_zero (x : Params) (g : Orbit → ℝ) (h : forceSum x g = 0)
    (i : Fin 8) (a : Fin 3) :
    (∑ j, g (orbitOf i j) * (model x i a - model x j a)) = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  norm_num [forceSum,axis,form,Fin.sum_univ_succ] at h0 h1 h2 h3
  fin_cases i <;> fin_cases a <;> norm_num [orbitOf,model,Fin.sum_univ_succ] <;>
    linarith only [h0,h1,h2,h3]

theorem orbit_stationary (x : Params) (hf : CollisionFree (model x)) (h : orbitForce x = 0) :
    Stationary E (model x) := by
  apply (stationary_iff_loads _ hf).mpr
  intro i a
  refine Eq.trans ?_ (loads_zero x _ h i a)
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · unfold gamma morseDistance
    rw [model_distance x i j he]

end Morse8
