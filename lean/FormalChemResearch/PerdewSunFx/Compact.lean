module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

public section

namespace FormalChemResearch.PerdewSunFx

open Module Submodule TopologicalSpace
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

omit [CompleteSpace E] in
private theorem basis_countable {ι : Type} (v : ι → E) (h : Orthonormal ℂ v) : Countable ι := by
  have hd : Set.univ.PairwiseDisjoint (fun i => Metric.ball (v i) (1/2)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₃ := dist_triangle (v i) x (v j)
    rw [Metric.mem_ball, dist_comm] at h₁
    rw [Metric.mem_ball] at h₂
    have h₄ := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
    rw [h.1 i, h.1 j, h.2 hij, map_zero, ← dist_eq_norm] at h₄
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact Set.countable_univ_iff.mp (hd.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun _ _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩))

/-- A compact self-adjoint positive contraction has a countable Hilbert
basis of eigenstates, including the kernel, with occupations in [0,1]. -/
theorem compact_spectral_basis (T : E →L[ℂ] E)
    (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x, (⟪x, T x⟫_ℂ).re ∈ Set.Icc 0 (‖x‖^2)) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ E) (ν : ι → ℝ),
      ∀ i, ν i ∈ Set.Icc (0 : ℝ) 1 ∧ T (b i) = (ν i : ℂ) • b i := by
  classical
  let K := fun z : ℂ => End.eigenspace (T : End ℂ E) z
  have (z : ℂ) : CompleteSpace (K z) := by
    have hc : IsClosed (K z : Set E) := by
      change IsClosed {x : E | x ∈ End.eigenspace (T : End ℂ E) z}
      simp_rw [End.mem_eigenspace_iff]
      exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
    exact hc.completeSpace_coe
  choose I b _ using fun z => exists_hilbertBasis ℂ (K z)
  let ι := Σ z, I z
  let v : ι → E := fun i => (b i.1 i.2 : E)
  have hv : Orthonormal ℂ v := by
    constructor
    · exact fun i => (b i.1).orthonormal.1 i.2
    · rintro ⟨z,i⟩ ⟨w,j⟩ hij
      by_cases h : z = w
      · subst w
        exact (b z).orthonormal.2 (show i ≠ j from fun e => hij (by rw [e]))
      · exact hs.orthogonalFamily_eigenspaces h (b z i) (b w j)
  have hd : (span ℂ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ht hs,
      ← iInf_orthogonal, mem_iInf]
    intro z
    change x ∈ (K z)ᗮ
    rw [← orthogonalProjectionOnto_eq_zero_iff]
    have hzero (i : I z) : ⟪(b z i : E), x⟫_ℂ = 0 :=
      (mem_orthogonal _ _).mp hx _ (subset_span (Set.mem_range_self (f := v) ⟨z,i⟩))
    have hh := (b z).hasSum_orthogonalProjectionOnto x
    simp_rw [hzero, zero_smul] at hh
    exact hh.unique hasSum_zero
  refine ⟨ι, basis_countable v hv, HilbertBasis.mkOfOrthogonalEqBot hv hd,
    fun i => i.1.re, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro i
  have he : T (v i) = i.1 • v i := End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hr := hs.conj_eigenvalue_eq_self (End.hasEigenvalue_of_hasEigenvector
    (show End.HasEigenvector (T : End ℂ E) i.1 (v i) from
      ⟨(b i.1 i.2).property, hv.ne_zero i⟩))
  have he' : (i.1.re : ℂ) = i.1 := by
    apply Complex.ext
    · simp
    · have hh := congrArg Complex.im hr
      simp at hh ⊢
      linarith
  refine ⟨?_, by rw [he', he]⟩
  have h := hp (v i)
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 i] at h
  simpa using h

end FormalChemResearch.PerdewSunFx
