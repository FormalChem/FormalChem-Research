import Conjectures.MorseAnd2DLJ.LJ5Complete.Local

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness Matrix
namespace MorseAnd2DLJ
noncomputable section
open Five

private theorem invariant5 : SymmetryInvariant (ljEnergy 2 5) := by
  rintro X _ ⟨σ,g,rfl⟩
  let Y := GeneralRigidityUniqueness.relabel σ X
  let Q : OrthogonalMatrix 2 := g.orthogonal
  have hQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp g.orthogonal.property
  have he : GeneralRigidityUniqueness.gram (Y * Q) = GeneralRigidityUniqueness.gram Y := by
    rw [GeneralRigidityUniqueness.gram,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Q,hQ,Matrix.one_mul,GeneralRigidityUniqueness.gram]
  have formula (Z : Points 2 5) (i j : Fin 5) :
      sqDist Z i j = GeneralRigidityUniqueness.gram Z i i + GeneralRigidityUniqueness.gram Z j j - 2*GeneralRigidityUniqueness.gram Z i j := by
    simp only [sqDist,GeneralRigidityUniqueness.gram,Matrix.mul_apply,transpose_apply,Fin.sum_univ_two]
    ring
  have same (i j : Fin 5) : sqDist (g.act Y) i j = sqDist Y i j := by
    change sqDist (GeneralRigidityUniqueness.translate g.translation (Y*Q)) i j = _
    rw [show sqDist (GeneralRigidityUniqueness.translate g.translation (Y*Q)) i j = sqDist (Y*Q) i j by
      simp only [GeneralRigidityUniqueness.translate,of_apply,sqDist,add_sub_add_right_eq_sub],formula,he,← formula]
  change ljEnergy 2 5 X = ljEnergy 2 5 (g.act Y)
  unfold ljEnergy
  simp_rw [same]
  exact (Five.invariant X σ ljPair (by norm_num [ljPair])).symm

private theorem conditioning : gramLower (1/2) ((GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference) := by
  intro v
  norm_num [Function.swap,quadratic,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,
    GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,centerShift,reference,trapezoid,Fin.sum_univ_succ]
  linarith only [sq_nonneg (v 0),sq_nonneg (v 1)]

private theorem align5 (X : Points 2 5) (σ : Equiv.Perm (Fin 5))
    (hd : distanceError (GeneralRigidityUniqueness.relabel σ X) reference ≤ 1/10^8) :
    ∃ Z : Points 2 5, congruent X Z ∧ rigidSlice reference (Z-reference) ∧
      frobSq (Z-reference) ≤ 1/10^8 := by
  obtain ⟨W,hw,s,n⟩ := procrustes_glue_of_distance_bound X (GeneralRigidityUniqueness.center reference) σ
    (Dmax := 8/100000) (R := 1/10000) (centered_center _) conditioning
    (by
      have e (i j : Fin 5) : sqDist (GeneralRigidityUniqueness.center reference) i j = sqDist reference i j := by
        simp only [GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,of_apply,sqDist,add_sub_add_right_eq_sub]
      simp only [distanceError,e] at hd ⊢
      linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let Z := GeneralRigidityUniqueness.translate (-centerShift reference) W
  have diff : Z-reference = W-GeneralRigidityUniqueness.center reference := by
    ext i j
    simp only [Z,GeneralRigidityUniqueness.translate,GeneralRigidityUniqueness.center,of_apply,Matrix.sub_apply,Pi.neg_apply]
    ring
  refine ⟨Z,?_,?_,?_⟩
  · obtain ⟨τ,g,rfl⟩ := hw
    refine ⟨τ,⟨g.orthogonal,g.translation-centerShift reference⟩,?_⟩
    ext i j
    simp only [Z,RigidMotion.act,GeneralRigidityUniqueness.translate,of_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  · rw [diff]
    refine ⟨s.1,?_⟩
    have e : (W-GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference = (W-GeneralRigidityUniqueness.center reference)ᵀ * reference := by
      ext i j
      simp only [Matrix.mul_apply,transpose_apply]
      conv => lhs; arg 2; ext k; rw [show GeneralRigidityUniqueness.center reference k j =
        reference k j + centerShift reference j from rfl,mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,s.1 i,zero_mul,add_zero]
    rw [← e]
    exact s.2
  · rw [diff]
    rw [frobNorm,Real.sqrt_le_iff] at n
    linarith [n.2]
private theorem common5 {X Y Z : Points 2 5} (hx : congruent X Z) (hy : congruent Y Z) :
    congruent X Y := by
  obtain ⟨σ,g,hg⟩ := hx
  obtain ⟨τ,h,hh⟩ := hy
  let Q : OrthogonalMatrix 2 := g.orthogonal
  let R : OrthogonalMatrix 2 := h.orthogonal
  have hr : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp h.orthogonal.property
  have ht : Rᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    rwa [transpose_transpose]
  let m : RigidMotion 2 := ⟨⟨Q*Rᵀ, (Matrix.orthogonalGroup _ _).mul_mem g.orthogonal.property ht⟩,
    (g.translation-h.translation) ᵥ* Rᵀ⟩
  refine ⟨τ.symm.trans σ,m,?_⟩
  apply Matrix.ext
  intro i j
  have t : X (σ (τ.symm i)) ᵥ* Q + g.translation =
      Y (τ (τ.symm i)) ᵥ* R + h.translation :=
    congrArg (fun A : Points 2 5 => A (τ.symm i)) (hg.trans hh.symm)
  rw [τ.apply_symm_apply] at t
  suffices e : X (σ (τ.symm i)) ᵥ* (Q * Rᵀ) + (g.translation-h.translation) ᵥ* Rᵀ = Y i from
    congrFun e j
  rw [← vecMul_vecMul, ← add_vecMul, ← add_sub_assoc, t, add_sub_cancel_right,
    vecMul_vecMul, hr, vecMul_one]

/-- Two minimizers localized by squared distances to the same rational trapezoid
are congruent. Each may use a different labeling. -/
theorem lj5_localized_minimizers_congruent (X Y : Config 2 5)
    (hx : GlobalMinimizer (ljEnergy 2 5) X) (hy : GlobalMinimizer (ljEnergy 2 5) Y)
    (σ τ : Equiv.Perm (Fin 5))
    (dx : distanceError (GeneralRigidityUniqueness.relabel σ X) reference ≤ 1/10^8)
    (dy : distanceError (GeneralRigidityUniqueness.relabel τ Y) reference ≤ 1/10^8) :
    congruent X Y := by
  obtain ⟨U,cu,su,bu⟩ := align5 X σ dx
  obtain ⟨V,cv,sv,bv⟩ := align5 Y τ dy
  have mu := (congruent_globalMinimizer invariant5 cu).mp hx
  have mv := (congruent_globalMinimizer invariant5 cv).mp hy
  have s : rigidSlice reference (V-U) := by
    rw [show V-U = (V-reference)-(U-reference) by abel]
    constructor
    · intro a
      change (∑ i, ((V-reference) i a - (U-reference) i a)) = 0
      rw [Finset.sum_sub_distrib,sv.1 a,su.1 a,sub_self]
    · rw [transpose_sub,Matrix.sub_mul,transpose_sub,sv.2,su.2]
  have eq := lj5_slice_stationary_unique U V bu bv s
    (lj5_global_minimizer_stationary U mu) (lj5_global_minimizer_stationary V mv)
  exact common5 cu (eq.symm ▸ cv)

end
end MorseAnd2DLJ
