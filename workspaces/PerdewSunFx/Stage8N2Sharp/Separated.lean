import Stage8N2Sharp.VariationalSets

open PerdewSunSchurPSD MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Stage8N2Sharp
set_option maxHeartbeats 700000

-- The disjoint square-root construction of M3NonSphericalN2, without maximality.
private theorem rank2_density (γ : FiniteRankRDM 2) (hγ : γ.occ = fun _ => 1) (x : Space) :
    density γ x = orbitalDensity γ 0 x + orbitalDensity γ 1 x := by
  simp [density, hγ, Fin.sum_univ_two, orbitalDensity]

private theorem disjoint_pair (f g : Space → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hdis : ∀ x, f x = 0 ∨ g x = 0)
    (hfi : Integrable f) (hgi : Integrable g) (hfm : ∫ x, f x = 1) (hgm : ∫ x, g x = 1)
    (hI : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ))) :
    ∃ γ : FiniteRankRDM 2, γ.occ = (fun _ => 1) ∧ (∀ i, MemLp (γ.φ i) 2 volume) ∧
      density γ = (fun x => f x + g x) ∧
      exchangeMagnitude γ = coulombPair f f + coulombPair g g := by
  let u (i : Fin 2) : Space → ℝ := if i = 0 then f else g
  let ψ (i : Fin 2) (x : Space) : ℂ := Real.sqrt (u i x)
  have hu (i : Fin 2) (x : Space) : 0 ≤ u i x := by
    by_cases hi : i = 0 <;> simp [u, hi, hf x, hg x]
  have hui (i : Fin 2) : Integrable (u i) := by
    by_cases hi : i = 0 <;> simp [u, hi, hfi, hgi]
  have hum (i : Fin 2) : ∫ x, u i x = 1 := by
    by_cases hi : i = 0 <;> simp [u, hi, hfm, hgm]
  have huv (i j : Fin 2) (hij : i ≠ j) (x : Space) : u i x = 0 ∨ u j x = 0 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change f x = 0 ∨ g x = 0
      exact hdis x
    · change g x = 0 ∨ f x = 0
      exact (hdis x).symm
    · exact (hij rfl).elim
  have hprod (i j : Fin 2) (x : Space) :
      conj (ψ i x) * ψ j x = if i = j then (u i x : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      dsimp only [ψ]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hu i x)]
    · rcases huv i j hij x with h | h <;> simp [ψ, h, hij]
  let γ : FiniteRankRDM 2 := {
    occ := fun _ => 1
    occ_bounds := fun _ => ⟨zero_le_one, le_rfl⟩
    φ := ψ
    overlap_integrable := fun i j => by
      simp_rw [hprod]
      by_cases h : i = j
      · simp only [ite_eq_left h]
        exact (hui i).ofReal
      · simp [h]
    orthonormal := fun i j => by
      simp_rw [hprod]
      by_cases h : i = j
      · simp only [ite_eq_left h, integral_complex_ofReal, hum, Complex.ofReal_one]
      · simp [h] }
  have hd (i : Fin 2) (x : Space) : orbitalDensity γ i x = u i x := by
    change ‖(Real.sqrt (u i x) : ℂ)‖^2 = u i x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu i x)]
  have hργ : density γ = fun x => f x + g x := by
    funext x
    rw [rank2_density γ rfl, hd, hd]
    rfl
  have hφ (x : Space) : γ.φ 0 x = 0 ∨ γ.φ 1 x = 0 := by
    rcases hdis x with h | h
    · left
      change (Real.sqrt (f x) : ℂ) = 0
      simp [h]
    · right
      change (Real.sqrt (g x) : ℂ) = 0
      simp [h]
  have hl (i) : MemLp (γ.φ i) 2 volume := by
    have hm : AEStronglyMeasurable (γ.φ i) volume :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
        (hui i).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm).mpr (orbitalDensity_integrable γ i)
  have hD := schur_hartree_of_moment (density γ) (density_nonneg γ) (density_integrable γ)
    (by rwa [hργ])
  have hz (x : Space) : rank2Overlap γ x = 0 := by
    rcases hφ x with h | h <;> simp [rank2Overlap,h]
  have he := rank2_orbital_exchange_identity γ rfl hD
  simp [hz,coulombPair] at he
  change exchangeMagnitude γ = _ at he
  have hd₀ : orbitalDensity γ 0 = f := funext (hd 0)
  have hd₁ : orbitalDensity γ 1 = g := funext (hd 1)
  rw [hd₀,hd₁] at he
  exact ⟨γ,rfl,hl,hργ,he⟩

theorem compact_ratio {f : Space → ℝ} (hu : UnitDensity f) {R : ℝ} (hR : 0 < R)
    (hsupport : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : hartreeEnergy f / densityMoment f ∈ twoSet := by
  obtain ⟨hf,hfi,hm,hI⟩ := hu
  let t : Space := EuclideanSpace.single 0 (4*R)
  let g (x : Space) := f (x-t)
  have ht : ‖t‖ = 4*R := by
    dsimp [t]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hgi : Integrable g := hfi.comp_sub_right t
  have hgm : ∫ x, g x = 1 := (integral_sub_right_eq_self (μ := (volume : Measure Space)) f t).trans hm
  have hgn (x : Space) : 0 ≤ g x := hf (x-t)
  have hgap (x y : Space) (hx : f x ≠ 0) (hy : g y ≠ 0) : 2*R ≤ ‖x-y‖ := by
    have h₁ := norm_add_le x (t-x)
    rw [show x + (t-x) = t by abel] at h₁
    have h₂ := norm_add_le (y-x) (t-y)
    rw [show y-x+(t-y) = t-x by abel, norm_sub_rev y x, norm_sub_rev t y] at h₂
    linarith only [ht, h₁, h₂, hsupport x hx, hsupport (y-t) hy]
  have hdis (x : Space) : f x = 0 ∨ g x = 0 := by
    by_cases hx : f x = 0
    · exact Or.inl hx
    · right
      by_contra hy
      have hh := hgap x x hx hy
      simp only [sub_self, norm_zero] at hh
      linarith
  have hKsub (z : PairSpace) : coulombHalf (z.1-t) (z.2-t) = coulombHalf z.1 z.2 := by
    rw [coulombHalf, coulombHalf, show z.1-t-(z.2-t) = z.1-z.2 by abel]
  let F (z : PairSpace) := coulombHalf z.1 z.2 * (f z.1 * f z.2)
  have hFtrans (z : PairSpace) : F (z - (t,t)) = coulombHalf z.1 z.2 * (g z.1 * g z.2) := by
    change coulombHalf (z.1-t) (z.2-t) * (g z.1 * g z.2) = _
    rw [hKsub]
  let _ : (volume : Measure PairSpace).IsAddRightInvariant := by
    change ((volume : Measure Space).prod volume).IsAddRightInvariant
    infer_instance
  have hgg : coulombPair g g = coulombPair f f := by
    change (∫ z : PairSpace, coulombHalf z.1 z.2 * (g z.1 * g z.2)) = ∫ z, F z
    simpa only [hFtrans] using
      integral_sub_right_eq_self (μ := (volume : Measure PairSpace)) F (t, t)
  have hgmoment : (∫ x, g x ^ (4/3 : ℝ)) = ∫ x, f x ^ (4/3 : ℝ) :=
    integral_sub_right_eq_self (μ := (volume : Measure Space)) (fun x => f x ^ (4/3 : ℝ)) t
  have hI' : Integrable (fun x => (f x + g x) ^ (4/3 : ℝ)) := by
    refine (hI.add (hI.comp_sub_right t)).congr (.of_forall fun x => ?_)
    rcases hdis x with h | h
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
    · change f x ^ (4/3 : ℝ) + g x ^ (4/3 : ℝ) = _
      simp [h, Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  obtain ⟨γ,ho,hl,hρ,he⟩ := disjoint_pair f g hf hgn hdis hfi hgi hm hgm hI'
  have hgI : Integrable fun x => g x^(4/3:ℝ) := hI.comp_sub_right t
  have e (x) : (f x + g x)^(4/3:ℝ) = f x^(4/3:ℝ) + g x^(4/3:ℝ) := by
    rcases hdis x with h|h <;> simp [h,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  refine ⟨γ,ho,hl,by rwa [hρ],?_⟩
  rw [he,hgg,hρ]
  unfold hartreeEnergy densityMoment
  simp_rw [e]
  rw [integral_add hI hgI,hgmoment,← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end Stage8N2Sharp
