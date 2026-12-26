module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Symmetry
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Krawczyk

@[expose] public section
set_option warningAsError false

open Matrix LJ8SoundnessKernel LJ8RigidityUniqueness
open scoped Matrix.Norms.Frobenius
namespace Pure3DLJ8
noncomputable section

theorem differentiable {X : Points 8} (hf : CollisionFree X) :
    DifferentiableAt ℝ (fun Y : Points 8 => ljEnergy Y) X := by
  have hc (i : Fin 8) (a : Fin 3) :
      DifferentiableAt ℝ (fun Y : Points 8 => Y i a) X := by
    let f : Points 8 →ₗ[ℝ] ℝ :=
      { toFun := fun Y => Y i a
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact f.toContinuousLinearMap.differentiableAt
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have hq : DifferentiableAt ℝ (fun Y : Points 8 => sqDist Y p.1 p.2) X := by
    unfold sqDist
    exact DifferentiableAt.fun_sum fun k _ => ((hc p.1 k).sub (hc p.2 k)).pow 2
  have hi := hq.inv (hf _ _ (Finset.mem_filter.mp hp).2.ne).ne'
  exact (hi.pow 6).sub (differentiableAt_const _ |>.mul ((hi.pow 3)))

/-- Conversion between the finite-dimensional chart-independent derivative
and the directional derivatives used by the exclusion trees. -/
theorem stationary_iff_frechet {X : Points 8} (hf : CollisionFree X) :
    Stationary X ↔ GeneralRigidityUniqueness.Stationary (LJ2DSeparationAndWitness.ljEnergy 3 8) X := by
  let E : Points 8 → ℝ := fun Y => ljEnergy Y
  have hd : DifferentiableAt ℝ E X := differentiable hf
  have line (V : Points 8) :
      HasDerivAt (fun t : ℝ => E (X+t • V)) (fderiv ℝ E X V) 0 := by
    have h : HasDerivAt (fun t : ℝ => X+t • V) V 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const V).const_add X
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  constructor
  · intro hs
    refine ⟨hd,?_⟩
    change fderiv ℝ E X = 0
    ext V
    exact (line V).unique (hs V)
  · rintro ⟨_,e⟩ V
    change fderiv ℝ E X = 0 at e
    have h := line V
    rw [e] at h
    exact h

theorem paper_energy_interval :
    -19821489192154760636229140601244399040831505629415/10^48 < exactEnergyLower ∧
    exactEnergyUpper < -19821489192154760636229140601244399040831505628484/10^48 := by
  norm_num [exactEnergyLower,exactEnergyUpper]

theorem lj8_certified_stationary :
    ∃ Y : Points 8, CollisionFree Y ∧
      GeneralRigidityUniqueness.Stationary (LJ2DSeparationAndWitness.ljEnergy 3 8) Y ∧
      ljEnergy Y ≤ U8 ∧ exactEnergyLower ≤ ljEnergy Y ∧ ljEnergy Y ≤ exactEnergyUpper ∧
      centered Y ∧ gramLower V2.lambda (Yᵀ * Y) ∧ referenceError Y V2.ref ≤ V2.errorSq ∧
      (∀ σ : Equiv.Perm (Fin 8), (∀ i j, sqDist Y (σ i) (σ j) = sqDist Y i j) ↔
        σ = Equiv.refl _ ∨ σ = mirror) ∧
      ∀ Z : Points 8, rigidSlice Y (Z-Y) → frobNorm (Z-Y) ≤ 1/25 →
        Z ≠ Y → ljEnergy Y < ljEnergy Z := by
  obtain ⟨Y,h⟩ := lj8_rigidity
  exact ⟨Y,h.free,(stationary_iff_frechet h.free).mp h.stationary,h.upper,h.energy.1,h.energy.2,
    h.centered,h.gram,h.error,h.cs,h.strict⟩

end
end Pure3DLJ8
