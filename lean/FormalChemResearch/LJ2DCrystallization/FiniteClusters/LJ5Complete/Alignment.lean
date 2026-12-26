module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Local

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness Matrix
namespace MorseAnd2DLJ
noncomputable section
open Five

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_same5 (X : Points 2 5) (σ : Five.Perm) (g : RigidMotion 2) (a b : Fin 5) :
    sqDist (g.act (GeneralRigidityUniqueness.relabel σ X)) a b = sqDist X (σ a) (σ b) := by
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
  exact same a b

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_invariant5 : SymmetryInvariant (ljEnergy 2 5) := by
  rintro X _ ⟨σ,g,rfl⟩
  unfold ljEnergy
  simp_rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_same5]
  exact (Five.invariant X σ ljPair (by norm_num [ljPair])).symm

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_conditioning : gramLower (89/100) ((GeneralRigidityUniqueness.center reference)ᵀ * GeneralRigidityUniqueness.center reference) := by
  intro v
  norm_num [Function.swap,quadratic,dotProduct,mulVec,Matrix.mul_apply,transpose_apply,
    GeneralRigidityUniqueness.center,GeneralRigidityUniqueness.translate,centerShift,reference,trapezoid,Fin.sum_univ_succ]
  linarith only [sq_nonneg (v 0),sq_nonneg (v 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_align5 (X : Points 2 5) (σ : Equiv.Perm (Fin 5))
    (hd : distanceError (GeneralRigidityUniqueness.relabel σ X) reference ≤ 2*(104/1000:ℝ)^2) :
    ∃ Z : Points 2 5, congruent X Z ∧ rigidSlice reference (Z-reference) ∧
      frobSq (Z-reference) ≤ (85/1000)^2 := by
  obtain ⟨W,hw,s,n⟩ := procrustes_glue_of_distance_bound X (GeneralRigidityUniqueness.center reference) σ
    (Dmax := 104/1000) (R := 85/1000) (centered_center _) _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_conditioning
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
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_common5 {X Y Z : Points 2 5} (hx : congruent X Z) (hy : congruent Y Z) :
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

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_spanEdge (X : Points 2 5) (i j : Fin 5) (hne : i ≠ j) :
    sqDist X i j ≤ 2*frobSq X := by
  let r := fun k => ∑ l, X k l ^ 2
  have le : ∑ k ∈ ({i,j} : Finset (Fin 5)), r k ≤ frobSq X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp [r,hne,Fin.sum_univ_two] at le
  simp only [sqDist,Fin.sum_univ_two]
  linarith only [le,sq_nonneg (X i 0+X j 0),sq_nonneg (X i 1+X j 1)]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_transported {X Z : Points 2 5} (rx : region X) (c : congruent X Z)
    (b : frobSq (Z-reference) ≤ (85/1000)^2) : region Z := by
  let good (x : ℝ) := 268/100 ≤ x ∨ x ∈ Set.Icc (976/1000:ℝ) (1024/1000)
  have dich (i j : Fin 5) (ne : i ≠ j) : good (sqDist X i j) := by
    suffices t : ∀ i j : Fin 5, i < j → good (sqDist X i j) by
      rcases lt_or_gt_of_ne ne with h|h
      · exact t _ _ h
      · rw [Five.sym X j i]; exact t _ _ h
    obtain ⟨r01,r03,r12,r04,r14,r02,r13,r23,r24,r34⟩ := rx
    intro a d lt
    fin_cases a <;> fin_cases d <;> norm_num [Fin.lt_def] at lt <;>
      first | exact Or.inl r01 | exact Or.inl r03 | exact Or.inl r12 | exact Or.inr r04 |
        exact Or.inr r14 | exact Or.inr r02 | exact Or.inr r13 | exact Or.inr r23 |
        exact Or.inr r24 | exact Or.inr r34
  have gz (i j : Fin 5) (ne : i ≠ j) : good (sqDist Z i j) := by
    obtain ⟨σ,g,rfl⟩ := c
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_same5]
    exact dich _ _ (σ.injective.ne ne)
  have close (i j : Fin 5) (ne : i ≠ j) :
      sqDist Z i j ≤ 2*sqDist reference i j + 3/100 ∧
      sqDist reference i j ≤ 2*sqDist Z i j + 3/100 := by
    have h := (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_spanEdge _ i j ne).trans (mul_le_mul_of_nonneg_left b (by norm_num))
    simp only [sqDist,Matrix.sub_apply,Fin.sum_univ_two] at h ⊢
    constructor
    · linarith only [h,sq_nonneg (Z i 0-Z j 0-2*(reference i 0-reference j 0)),
        sq_nonneg (Z i 1-Z j 1-2*(reference i 1-reference j 1))]
    · linarith only [h,sq_nonneg (reference i 0-reference j 0-2*(Z i 0-Z j 0)),
        sq_nonneg (reference i 1-reference j 1-2*(Z i 1-Z j 1))]
  have lo (i j : Fin 5) (ne : i ≠ j) (w : 29/10 ≤ sqDist reference i j) : 268/100 ≤ sqDist Z i j :=
    (gz i j ne).resolve_right (fun h => by linarith only [w,(close i j ne).2,h.2])
  have hi (i j : Fin 5) (ne : i ≠ j) (w : sqDist reference i j ≤ 11/10) :
      sqDist Z i j ∈ Set.Icc (976/1000:ℝ) (1024/1000) :=
    (gz i j ne).resolve_left (fun h => by linarith only [w,(close i j ne).1,h])
  refine ⟨lo 0 1 (by decide) ?_,lo 0 3 (by decide) ?_,lo 1 2 (by decide) ?_,
    hi 0 4 (by decide) ?_,hi 1 4 (by decide) ?_,hi 0 2 (by decide) ?_,hi 1 3 (by decide) ?_,
    hi 2 3 (by decide) ?_,hi 2 4 (by decide) ?_,hi 3 4 (by decide) ?_⟩ <;>
    norm_num [sqDist,reference,trapezoid,Fin.sum_univ_two]

theorem lj5_candidate_unique (X Y : Config 2 5)
    (hx : GlobalMinimizer (ljEnergy 2 5) X) (hy : GlobalMinimizer (ljEnergy 2 5) Y)
    (mx : mask X = 21) (my : mask Y = 21) : congruent X Y := by
  obtain ⟨rx,dx⟩ := candidate_region X hx mx
  obtain ⟨ry,dy⟩ := candidate_region Y hy my
  obtain ⟨U,cu,su,bu⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_align5 X (Equiv.refl _) dx
  obtain ⟨V,cv,sv,bv⟩ := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_align5 Y (Equiv.refl _) dy
  have mu := (congruent_globalMinimizer _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_invariant5 cu).mp hx
  have mv := (congruent_globalMinimizer _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_invariant5 cv).mp hy
  have s : rigidSlice reference (V-U) := by
    rw [show V-U = (V-reference)-(U-reference) by abel]
    constructor
    · intro a
      change (∑ i, ((V-reference) i a - (U-reference) i a)) = 0
      rw [Finset.sum_sub_distrib,sv.1 a,su.1 a,sub_self]
    · rw [transpose_sub,Matrix.sub_mul,transpose_sub,sv.2,su.2]
  have eq := lj5_slice_stationary_unique U V bu bv (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_transported rx cu bu) (_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_transported ry cv bv) s
    (lj5_global_minimizer_stationary U mu) (lj5_global_minimizer_stationary V mv)
  exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Alignment_common5 cu (eq.symm ▸ cv)

end
end MorseAnd2DLJ
