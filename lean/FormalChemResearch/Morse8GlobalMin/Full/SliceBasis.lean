module

public import FormalChemResearch.Morse8GlobalMin.Full.SliceMatrix

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
open scoped Matrix
set_option maxHeartbeats 1200000

abbrev Ambient := EuclideanSpace ℝ AxisIndex

noncomputable def unflatten : Ambient →ₗ[ℝ] Points 3 8 where
  toFun x := Matrix.of fun i a => x (i,a)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

noncomputable def slice : Submodule ℝ Ambient where
  carrier := {x | rigidSlice criticalPoint (unflatten x)}
  zero_mem' := by simp [rigidSlice,GeneralRigidityUniqueness.centered]
  add_mem' := by
    intro x y hx hy
    change rigidSlice _ _ at hx hy ⊢
    rw [map_add]
    refine ⟨fun a => ?_,?_⟩
    · simp only [Matrix.add_apply,Finset.sum_add_distrib,hx.1 a,hy.1 a,zero_add]
    · rw [Matrix.transpose_add,Matrix.add_mul,Matrix.transpose_add,hx.2,hy.2]
  smul_mem' := by
    intro c x hx
    change rigidSlice _ _ at hx ⊢
    rw [map_smul]
    refine ⟨fun a => ?_,?_⟩
    · simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,hx.1 a,mul_zero]
    · rw [Matrix.transpose_smul, Matrix.smul_mul,Matrix.transpose_smul,hx.2]

noncomputable abbrev sliceDim := Module.finrank ℝ slice
noncomputable def sliceONB : OrthonormalBasis (Fin sliceDim) ℝ slice :=
  stdOrthonormalBasis ℝ slice

noncomputable def localBasis (i : Fin sliceDim) : Points 3 8 := unflatten (sliceONB i).val

theorem localBasis_slice (i : Fin sliceDim) : rigidSlice criticalPoint (localBasis i) :=
  (sliceONB i).property

private theorem coordinates (c : Fin sliceDim → ℝ) :
    (∑ i, c i • localBasis i) = unflatten (sliceONB.repr.symm (WithLp.toLp 2 c)).val := by
  let u : EuclideanSpace ℝ (Fin sliceDim) := WithLp.toLp 2 c
  have h := congrArg (unflatten.comp slice.subtype) (sliceONB.sum_repr_symm u)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem localBasis_span (D : Points 3 8) (h : rigidSlice criticalPoint D) :
    ∃ c : Fin sliceDim → ℝ, D = ∑ i, c i • localBasis i := by
  let x : Ambient := WithLp.toLp 2 (fun u : AxisIndex => D u.1 u.2)
  have hx : unflatten x = D := by ext; rfl
  have hs : x ∈ slice := by
    change rigidSlice criticalPoint (unflatten x)
    rwa [hx]
  let v : slice := ⟨x,hs⟩
  refine ⟨⇑(sliceONB.repr v),?_⟩
  rw [coordinates]
  change D = unflatten (sliceONB.repr.symm (sliceONB.repr v)).val
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hx.symm

theorem localBasis_norm (c : Fin sliceDim → ℝ) :
    frobSq (∑ i, c i • localBasis i) = ∑ i, c i^2 := by
  have norm (x : Ambient) : frobSq (unflatten x) = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    simp [frobSq,unflatten,Real.norm_eq_abs]
  rw [coordinates,norm,Submodule.norm_coe,LinearIsometryEquiv.norm_map,EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

end Morse8
