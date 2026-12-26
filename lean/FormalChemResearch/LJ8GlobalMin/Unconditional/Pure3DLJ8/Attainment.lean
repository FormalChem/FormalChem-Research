module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Diameter
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Support.GeneralRigidityUniqueness

@[expose] public section
set_option warningAsError false

/-! Existence by fixing one particle and enclosing the separated sublevel in a compact cube. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation Pure3DSubclusters
namespace Pure3DLJ8
noncomputable section

theorem diff (X : Config 8) (hf : CollisionFree X) :
    DifferentiableAt ℝ (@ljEnergy 8) X := by
  unfold ljEnergy
  apply DifferentiableAt.fun_sum
  intro p hp
  have h := (hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  have hd : DifferentiableAt ℝ (fun Z : Config 8 => sqDist Z p.1 p.2) X := by
    simp only [sqDist, Fin.sum_univ_three]
    fun_prop
  exact ((hd.inv h).pow 6).sub (differentiableAt_const _ |>.mul ((hd.inv h).pow 3))

def domain : Set (Config 8) :=
  Set.Icc (fun _ _ => -3) (fun _ _ => 3) ∩
    {X | ∀ i j, i ≠ j → (5/6 : ℝ)^2 ≤ sqDist X i j}

theorem compact_domain : IsCompact domain := by
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  unfold sqDist
  fun_prop

theorem free_domain {X : Config 8} (h : X ∈ domain) : CollisionFree X :=
  fun i j hij => lt_of_lt_of_le (by norm_num) (h.2 i j hij)

theorem normalize (X : Config 8) (hf : CollisionFree X) (he : ljEnergy X ≤ U8) :
    ∃ Y ∈ domain, ljEnergy Y = ljEnergy X := by
  let Y : Config 8 := fun i k => X i k - X 0 k
  have dist (i j : Fin 8) : sqDist Y i j = sqDist X i j := by
    simp [sqDist, Y]
  have cube (i : Fin 8) (k : Fin 3) : -3 ≤ Y i k ∧ Y i k ≤ 3 := by
    by_cases h : i = 0
    · simp [Y,h]
    have t := lj8_sublevel_diameter_bound X hf he i 0
    rw [← dist] at t
    have s : (Y i k - Y 0 k)^2 ≤ sqDist Y i 0 :=
      Finset.single_le_sum (f := fun a => (Y i a - Y 0 a)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    rw [show Y 0 k = 0 by simp [Y], sub_zero] at s
    constructor <;> nlinarith
  refine ⟨Y, ⟨⟨fun i k => (cube i k).1, fun i k => (cube i k).2⟩, ?_⟩, ?_⟩
  · intro i j hij
    rw [dist]
    exact (lj8_sublevel_rmin_5_6_unconditional X hf he i j hij).le
  · simp only [ljEnergy, dist]

theorem attainment : ∃ X : Config 8, Minimizer X ∧ ljEnergy X ≤ U8 := by
  obtain ⟨hf,hw⟩ := lj8_Cs_witness_upper_bound
  obtain ⟨W, hW, ew⟩ := normalize csConfig hf hw.le
  have hc : ContinuousOn (@ljEnergy 8) domain :=
    fun X hx => (diff X (free_domain hx)).continuousAt.continuousWithinAt
  obtain ⟨X,hx,hmin⟩ := compact_domain.exists_isMinOn ⟨W,hW⟩ hc
  have e : ljEnergy X ≤ U8 := (hmin hW).trans (ew.le.trans hw.le)
  refine ⟨X, ⟨free_domain hx, ?_⟩, e⟩
  intro Z hz
  rcases le_total (ljEnergy Z) U8 with h|h
  · obtain ⟨Y,hy,ey⟩ := normalize Z hz h
    exact (hmin hy).trans ey.le
  · exact e.trans h

theorem lj8_global_minimizer_exists :
    ∃ X : Config 8, CollisionFree X ∧
      GeneralRigidityUniqueness.GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) X ∧
      ljEnergy X ≤ U8 := by
  obtain ⟨X,h,e⟩ := attainment
  exact ⟨X,h.1,h,e⟩

end
end Pure3DLJ8
