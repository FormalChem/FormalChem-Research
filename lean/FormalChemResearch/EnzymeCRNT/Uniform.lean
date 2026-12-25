module

public import FormalChemResearch.EnzymeCRNT.Conservation

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Filter Topology

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {a : Option (Fin r)}

theorem uniform_shape (h : ∀ i, σ i = a) (c : Fin (Fintype.card (Complexes σ))) :
    ∃ i : Fin m, (cycleNetwork σ).complexVec c = Pi.single (.inr (.inl i)) 1 ∨
      (cycleNetwork σ).complexVec c = Pi.single (.inl i) 1 +
        a.elim 0 (fun b => Pi.single (.inr (.inr b)) 1) := by
  obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_image.mp ((Fintype.equivFin (Complexes σ)).symm c).property
  change ∃ i, ((Fintype.equivFin (Complexes σ)).symm c).val = _ ∨
    ((Fintype.equivFin (Complexes σ)).symm c).val = _
  rw [← he]
  fin_cases j
  · exact ⟨i,Or.inr (by simp [endpoint,h])⟩
  · exact ⟨i,Or.inl (by simp [endpoint])⟩
  · exact ⟨i+1,Or.inr (by simp [endpoint,h])⟩

theorem uniform_pivot (h : ∀ i, σ i = a) (c : Fin (Fintype.card (Complexes σ))) :
    ∃ z, (cycleNetwork σ).complexVec c z = 1 ∧
      ∀ d, d ≠ c → (cycleNetwork σ).complexVec d z = 0 := by
  have inj : Function.Injective (cycleNetwork σ).complexVec :=
    fun _ _ e => (Fintype.equivFin (Complexes σ)).symm.injective (Subtype.ext e)
  obtain ⟨i,hi | hi⟩ := uniform_shape h c
  · refine ⟨.inr (.inl i), by simp [hi], fun d hd => ?_⟩
    obtain ⟨j,hj | hj⟩ := uniform_shape h d
    · have e : i ≠ j := by rintro rfl; exact hd (inj (hj.trans hi.symm))
      simp [hj,e]
    · rw [hj]
      cases a <;> simp
  · refine ⟨.inl i, ?_, fun d hd => ?_⟩
    · rw [hi]
      cases a <;> simp
    obtain ⟨j,hj | hj⟩ := uniform_shape h d
    · simp [hj]
    · have e : i ≠ j := by rintro rfl; exact hd (inj (hj.trans hi.symm))
      rw [hj]
      cases a <;> simp [e]

theorem uniform_deficiency (h : ∀ i, σ i = a) : (cycleNetwork σ).deficiency = 0 := by
  have hinj : LinearMap.ker (cycleNetwork σ).complexMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change v = 0
    funext c
    obtain ⟨z,hz,he⟩ := uniform_pivot h c
    have eq := congrFun hv z
    simp only [ReactionNetwork.complexMap, ReactionNetwork.columnMap, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq
    rw [Finset.sum_eq_single c, hz, Nat.cast_one, mul_one] at eq
    · exact eq
    · intro d _ hd
      simp [he d hd]
    · simp
  simp [ReactionNetwork.deficiency, hinj]

theorem global_convergence_of_uniform (h : ∀ i, σ i = a)
    {k : Rates (Fin (m * 3))} {b x : Species m r → ℝ} {u : ℝ → Species m r → ℝ}
    (hk : PosRates k) (hb : (cycleNetwork σ).IsPosEquilibrium k b)
    (hx : (cycleNetwork σ).PosCompatClass b x)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u) :
    Tendsto u atTop (𝓝 b) :=
  conservative_convergence hk
    ((cycleNetwork σ).complexBalanced_of_deficiency_zero (uniform_deficiency h) hb)
    hx sol (weight_conserved σ _ _) (weight_positive σ) (cycle_noCriticalSiphons σ)
