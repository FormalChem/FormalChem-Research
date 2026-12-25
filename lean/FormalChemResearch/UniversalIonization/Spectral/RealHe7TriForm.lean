module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7One
public import FormalChemResearch.UniversalIonization.Spectral.RealEigenstate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

def alt (u : TriH) : Prop := ∀ᵐ x, v3 u (x ∘ Equiv.swap 0 1) = -v3 u x

def triGrad (i : Fin 3) (a : Fin 3) : TriH →L[ℂ] TriL :=
  (PiLp.proj 2 (fun _ : Option (Fin 3 × Fin 3) => TriL) (some (i,a))).comp
    (weakGraph (sectorDirections 3)).subtypeL

def triNuc (i : Fin 3) : TriH →L[ℂ] TriL :=
  rootCoulombMap (sectorDirections 3) (ContinuousLinearMap.proj i) (fun a => (i,a))
    (by intro a; simp [sectorDirections, direction])

def triPair (i j : Fin 3) : TriH →L[ℂ] TriL :=
  if h : i = j then 0 else
    rootCoulombMap (sectorDirections 3) (electronProjection i - electronProjection j)
      (fun a => (i,a)) (by
        intro a
        change direction i a i - direction i a j = EuclideanSpace.single a 1
        simp [direction, Ne.symm h])

theorem triNuc_sq (u : TriH) (i : Fin 3) :
    ‖triNuc i u‖ ^ 2 = ∫ x, ‖v3 u x‖ ^ 2 / ‖x i‖ :=
  rootCoulombLp_norm_sq (sectorDirections 3) (ContinuousLinearMap.proj i) (fun a => (i,a))
    (by intro a; simp [sectorDirections, direction]) u

theorem triPair_sq (u : TriH) (i j : Fin 3) :
    ‖triPair i j u‖ ^ 2 = ∫ x, ‖v3 u x‖ ^ 2 / ‖x i - x j‖ := by
  by_cases h : i = j
  · subst j
    simp [triPair]
  rw [triPair, dite_eq_right h]
  exact rootCoulombLp_norm_sq (sectorDirections 3) (electronProjection i - electronProjection j)
    (fun a => (i,a)) (by
      intro a
      change direction i a i - direction i a j = EuclideanSpace.single a 1
      simp [direction, Ne.symm h]) u

def q3Z (Z : ℕ) (u v : TriH) : ℂ :=
  1/2 * (∑ i, ∑ a, ⟪triGrad i a u,triGrad i a v⟫_ℂ) -
    Z * (∑ i, ⟪triNuc i u,triNuc i v⟫_ℂ) +
    (∑ i, ∑ j, if i < j then ⟪triPair i j u,triPair i j v⟫_ℂ else 0) -
    E Z 2 * ⟪v3 u,v3 v⟫_ℂ

def qZ (Z : ℕ) (u : TriH) : ℝ := (q3Z Z u u).re

theorem qZ_eq (Z : ℕ) (u : TriH) :
    qZ Z u = 1/2 * (∑ i, ∑ a, ‖triGrad i a u‖ ^ 2) -
      Z * (∑ i, ‖triNuc i u‖ ^ 2) +
      (∑ i, ∑ j, if i < j then ‖triPair i j u‖ ^ 2 else 0) -
      E Z 2 * ‖v3 u‖ ^ 2 := by
  unfold qZ q3Z
  refine (congrArg Complex.re (show _ = Complex.ofReal _ from ?_)).trans (Complex.ofReal_re _)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_pow, Complex.ofReal_zero]

theorem continuous_q3Z (Z : ℕ) : Continuous (fun p : TriH × TriH => q3Z Z p.1 p.2) := by
  have hv : Continuous v3 := (weakGraphValue (sectorDirections 3)).continuous
  unfold q3Z
  refine Continuous.sub (Continuous.add (Continuous.sub ?_ ?_) ?_) ?_
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun a _ => ((triGrad i a).continuous.comp continuous_fst).inner
        ((triGrad i a).continuous.comp continuous_snd))
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((triNuc i).continuous.comp continuous_fst).inner ((triNuc i).continuous.comp continuous_snd))
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact ((triPair i j).continuous.comp continuous_fst).inner
        ((triPair i j).continuous.comp continuous_snd)
    exact continuous_const
  · exact continuous_const.mul ((hv.comp continuous_fst).inner (hv.comp continuous_snd))

attribute [local irreducible] q3Z triNuc triGrad triPair E in
theorem continuous_qZ (Z : ℕ) : Continuous (qZ Z) := by
  have h : Continuous (fun u : TriH => q3Z Z u u) :=
    (continuous_q3Z Z).comp (show Continuous (fun x : TriH => (x,x)) from
      continuous_id.prodMk continuous_id)
  exact Complex.continuous_re.comp h

def triPerm (π : Equiv.Perm (Fin 3)) : TriH →L[ℂ] TriH :=
  weakGraphChange (sectorDirections 3) (permuteConfiguration π)
    (permuteConfiguration_preserving π) (fun k => (π.symm k.1,k.2)) (sectorDirections_permute π)

theorem triPerm_ae (π : Equiv.Perm (Fin 3)) (u : TriH) :
    ∀ᵐ x, v3 (triPerm π u) x = v3 u (x ∘ π) := by
  have h := Lp.coeFn_compMeasurePreserving (v3 u) (permuteConfiguration_preserving π)
  simp only [Function.comp_def, permuteConfiguration_apply] at h
  exact h

theorem triPerm_norm (π : Equiv.Perm (Fin 3)) (u : TriH) :
    ‖v3 (triPerm π u)‖ = ‖v3 u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfiguration_preserving π)).norm_map _

private theorem pair_half (u : TriH) :
    (∑ i, ∑ j, if i < j then ‖triPair i j u‖ ^ 2 else 0) =
    (∑ i, ∑ j, ‖triPair i j u‖ ^ 2) / 2 := by
  let w := fun i j => if i < j then ‖triPair i j u‖ ^ 2 else (0:ℝ)
  have he (i j) : ‖triPair i j u‖ ^ 2 = w i j + w j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · subst j; simp [w,triPair]
    · simp only [w, h, not_lt.mpr h.le, ↓reduceIte, zero_add, triPair_sq, norm_sub_rev]
  conv_rhs => simp only [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => w j i)]
  change _ = ((∑ i, ∑ j, w i j) + (∑ i, ∑ j, w i j)) / 2
  exact (add_self_div_two _).symm

attribute [local irreducible] q3Z qZ triNuc triGrad triPair E
theorem triPerm_qZ (Z : ℕ) (π : Equiv.Perm (Fin 3)) (u : TriH) :
    qZ Z (triPerm π u) = qZ Z u := by
  have hd (i a) : ‖triGrad i a (triPerm π u)‖ = ‖triGrad (π.symm i) a u‖ :=
    by
      unfold triGrad
      exact (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfiguration_preserving π)).norm_map _
  have hw (w t : Configuration 3 → ℝ) (h : ∀ x, t (x ∘ π) = w x) :
      (∫ x, ‖v3 (triPerm π u) x‖ ^ 2 / w x) = ∫ x, ‖v3 u x‖ ^ 2 / t x := by
    rw [← (permuteConfiguration_preserving π).integral_comp
      (permuteConfiguration π).toHomeomorph.measurableEmbedding (fun x => ‖v3 u x‖ ^ 2 / t x)]
    apply integral_congr_ae
    filter_upwards [triPerm_ae π u] with x hx
    rw [hx, permuteConfiguration_apply, h]
  have hn (i) : ‖triNuc i (triPerm π u)‖ ^ 2 = ‖triNuc (π.symm i) u‖ ^ 2 := by
    rw [triNuc_sq,triNuc_sq]
    exact hw _ _ (by simp)
  have hp (i j) : ‖triPair i j (triPerm π u)‖ ^ 2 = ‖triPair (π.symm i) (π.symm j) u‖ ^ 2 := by
    rw [triPair_sq,triPair_sq]
    exact hw _ _ (by simp)
  have hsum (i : Fin 3) := Equiv.sum_comp π.symm (fun j => ‖triPair i j u‖ ^ 2)
  simp only [qZ_eq, pair_half, triPerm_norm]
  simp only [hd,hn,hp, Equiv.sum_comp π.symm (fun i => ∑ a, ‖triGrad i a u‖ ^ 2),
    Equiv.sum_comp π.symm (fun i => ‖triNuc i u‖ ^ 2),
    hsum,
    Equiv.sum_comp π.symm (fun i => ∑ j, ‖triPair i j u‖ ^ 2)]

theorem tri_permute (Z : ℕ) (u : TriH) (π : Equiv.Perm (Fin 3)) :
    ∃ v : TriH, (∀ᵐ x, v3 v x = v3 u (x ∘ π)) ∧ qZ Z v = qZ Z u ∧ ‖v3 v‖ = ‖v3 u‖ :=
  ⟨_, triPerm_ae π u, triPerm_qZ Z π u, triPerm_norm π u⟩

/-- A bounded representative for the form in the graph inner product. -/
def triOperator (Z : ℕ) : TriH →L[ℂ] TriH :=
  (1/2:ℂ) • (∑ i, ∑ a, (triGrad i a).adjoint.comp (triGrad i a)) -
    (Z:ℂ) • (∑ i, (triNuc i).adjoint.comp (triNuc i)) +
    (∑ i, ∑ j, if i < j then (triPair i j).adjoint.comp (triPair i j) else 0) -
    (E Z 2 : ℂ) • ((weakGraphValue (sectorDirections 3)).adjoint.comp
      (weakGraphValue (sectorDirections 3)))

theorem triOperator_inner (Z : ℕ) (u v : TriH) : ⟪u,triOperator Z v⟫_ℂ = q3Z Z u v := by
  have h (i j : Fin 3) :
      ⟪u,(if i < j then (triPair i j).adjoint.comp (triPair i j) else
        (0 : TriH →L[ℂ] TriH)) v⟫_ℂ =
      if i < j then ⟪triPair i j u,triPair i j v⟫_ℂ else 0 := by
    split_ifs
    · exact (triPair i j).adjoint_inner_right _ _
    simp
  unfold triOperator q3Z
  simp only [add_apply,sub_apply,
    smul_apply,sum_apply,inner_add_right,inner_sub_right,
    inner_smul_right,inner_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,h]
  rfl

theorem q3Z_bound (Z : ℕ) (u v : TriH) :
    ‖q3Z Z u v‖ ≤ ‖triOperator Z‖ * ‖u‖ * ‖v‖ := by
  rw [← triOperator_inner]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left ((triOperator Z).le_opNorm v) (norm_nonneg u)).trans_eq (by ring))

end
end AtomicIonization.Unconditional
