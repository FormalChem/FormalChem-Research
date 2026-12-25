module

public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenRadial.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000
open HydrogenRadial
variable {l n m M : ℕ}
namespace HydrogenRadial
variable {u v f : ℝ → ℝ}
private theorem pair_sub (l : ℕ) (hu : Profile u) (hv : Profile v) (hf : Profile f) (c : ℝ) :
    hydrogenPair l u (fun r => v r - c * f r) =
      hydrogenPair l u v - c * hydrogenPair l u f := by
  unfold hydrogenPair
  rw [← integral_const_mul, ← integral_sub (hu.density hv l) ((hu.density hf l).const_mul _)]
  apply integral_congr_ae
  filter_upwards with r
  have hd : HasDerivAt (fun r => v r - c * f r) (deriv v r - c * deriv f r) r :=
    (hv.diff r).hasDerivAt.sub ((hf.diff r).hasDerivAt.const_mul c)
  simp only [hydrogenDensity, hd.deriv]
  ring

private theorem subtract_state (hu : Profile u) (hn : l < n) :
    let f := hydrogenRadial n l
    let c := overlap f u
    let v := fun r => u r - c * f r
    overlap v v = overlap u u - c^2 ∧
      hydrogenForm l v = hydrogenForm l u - hydrogenEnergy n * c^2 := by
  intro f c v
  have hf : Profile f := state_profile hn
  have hv : Profile v := hu.sub (hf.scale c)
  have he : overlap f f = 1 := by
    unfold overlap f
    rw [hydrogenRadial_orthonormal hn hn]
    simp
  have hz : overlap f v = 0 := by
    rw [overlap_sub hf hu hf c, he, mul_one]
    exact sub_self _
  constructor
  · rw [overlap_sub hv hu hf c,overlap_symm v f,hz,overlap_symm v u,overlap_sub hu hu hf c,
      overlap_symm u f]
    unfold c
    ring
  · have eigen {w : ℝ → ℝ} (hw : Profile w) :
        hydrogenPair l f w = hydrogenEnergy n * overlap f w :=
      weak hf hw (hydrogenRadial_solves hn)
    unfold hydrogenForm
    rw [pair_sub l hv hu hf c,hydrogenPair_symm l v f,eigen hv,hz,hydrogenPair_symm l v u,
      pair_sub l hu hu hf c,hydrogenPair_symm l u f,eigen hu]
    unfold c
    ring

private theorem project (M l : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.Ioc l M)
    (hu : Profile u) (ho : ∀ n ∈ Finset.Ioc l M, n ∉ S → overlap (hydrogenRadial n l) u = 0) :
    hydrogenEnergy (M+1) * overlap u u ≤ hydrogenForm l u +
      ∑ n ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy n) * overlap (hydrogenRadial n l) u ^ 2 := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact gap_normalized M l hu (fun n hn hm => ho n (Finset.mem_Ioc.mpr ⟨hn,hm⟩)
      (Finset.notMem_empty _))
  | @insert n S hn ih =>
    have hsub : S ⊆ Finset.Ioc l M := (Finset.subset_insert n S).trans hs
    have hln := (Finset.mem_Ioc.mp (hs (Finset.mem_insert_self n S))).1
    let f := hydrogenRadial n l
    let c := overlap f u
    let v := fun r => u r - c * f r
    have hf : Profile f := state_profile hln
    have hv : Profile v := hu.sub (hf.scale c)
    have coeff (m : ℕ) (hm : l < m) :
        overlap (hydrogenRadial m l) v =
          overlap (hydrogenRadial m l) u - c * (if m = n then 1 else 0) := by
      rw [overlap_sub (state_profile hm) hu hf c]
      exact congrArg (fun a => overlap (hydrogenRadial m l) u - c * a)
        (hydrogenRadial_orthonormal hm hln)
    have hv0 (m) (hm : m ∈ Finset.Ioc l M) (hm' : m ∉ S) :
        overlap (hydrogenRadial m l) v = 0 := by
      rw [coeff m (Finset.mem_Ioc.mp hm).1]
      by_cases h : m = n
      · subst m
        simp [c,f]
      · simp [h,ho m hm (by simp [h,hm'])]
    have he :
        (∑ m ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy m) * overlap (hydrogenRadial m l) v ^ 2) =
        ∑ m ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy m) * overlap (hydrogenRadial m l) u ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      have h : m ≠ n := by rintro rfl; exact hn hm
      rw [coeff m (Finset.mem_Ioc.mp (hsub hm)).1]
      simp [h]
    have h := ih hsub hv hv0
    obtain ⟨h₁,h₂⟩ := subtract_state hu hln
    change overlap v v = overlap u u - c^2 at h₁
    change hydrogenForm l v = hydrogenForm l u - hydrogenEnergy n * c^2 at h₂
    rw [he,h₁,h₂] at h
    rw [Finset.sum_insert hn]
    unfold c f at h
    linarith only [h]

end HydrogenRadial

theorem hydrogenRadial_projected (M l : ℕ) (u : RadialTestReal) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u.val r ^ 2) ≤ hydrogenForm l u.val +
      ∑ n ∈ Finset.Ioc l M, (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        (∫ r in Ioi 0, hydrogenRadial n l r * u.val r)^2 := by
  have h := project M l (Finset.Ioc l M) (Finset.Subset.refl _) (of_test u)
    (fun _ hm h => (h hm).elim)
  simp only [overlap,← sq] at h
  exact h


/-! Complex-valued radial coefficients, with the same real eigenfunctions. -/

private theorem complex_density_eq (l : ℕ) (u : RadialTestComplex) (r : ℝ) :
    ‖deriv u.val r‖^2 / 2 + hydrogenPotential l r * ‖u.val r‖^2 =
      hydrogenDensity l (radialRe u).val (radialRe u).val r +
      hydrogenDensity l (radialIm u).val (radialIm u).val r := by
  have hd (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p u).val r = p (deriv u.val r) :=
    (p.hasFDerivAt.comp_hasDerivAt r ((u.property.1.differentiable (by simp) r).hasDerivAt)).deriv
  simp only [hydrogenDensity, radialRe, radialIm, hd, Complex.sq_norm, Complex.normSq_apply]
  simp only [radialPart, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem hydrogenDensityComplex_integrableOn (l : ℕ) (u : RadialTestComplex) :
    IntegrableOn (fun r => ‖deriv u.val r‖^2 / 2 + hydrogenPotential l r * ‖u.val r‖^2)
      (Ioi 0) := by
  simp_rw [complex_density_eq]
  exact (hydrogenDensity_integrableOn l (radialRe u) (radialRe u)).add
    (hydrogenDensity_integrableOn l (radialIm u) (radialIm u))

theorem hydrogenFormComplex_eq_add (l : ℕ) (u : RadialTestComplex) :
    hydrogenFormComplex l u.val =
      hydrogenForm l (radialRe u).val + hydrogenForm l (radialIm u).val := by
  unfold hydrogenFormComplex hydrogenForm hydrogenPair
  simp_rw [complex_density_eq]
  rw [integral_add (hydrogenDensity_integrableOn l (radialRe u) (radialRe u))
    (hydrogenDensity_integrableOn l (radialIm u) (radialIm u))]

private theorem complex_mass_eq (u : RadialTestComplex) :
    (∫ r in Ioi 0, ‖u.val r‖^2) =
      (∫ r in Ioi 0, (radialRe u).val r ^ 2) + ∫ r in Ioi 0, (radialIm u).val r ^ 2 := by
  have hi (v : RadialTestReal) : IntegrableOn (fun r => v.val r ^ 2) (Ioi 0) := by
    simp_rw [sq]
    exact (of_test v).val.prod (of_test v).val
  rw [← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with r
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rfl

theorem hydrogenRadial_overlap_integrableOn (hn : l < n) (u : RadialTestComplex) :
    IntegrableOn (fun r => (hydrogenRadial n l r : ℂ) * u.val r) (Ioi 0) :=
  ((Complex.continuous_ofReal.comp (hydrogenRadial_continuous hn)).mul
    u.property.1.continuous).integrable_of_hasCompactSupport u.property.2.1.mul_left

private theorem complex_overlap_eq (hn : l < n) (u : RadialTestComplex) :
    ‖∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r‖^2 =
      (∫ r in Ioi 0, hydrogenRadial n l r * (radialRe u).val r)^2 +
      (∫ r in Ioi 0, hydrogenRadial n l r * (radialIm u).val r)^2 := by
  have h := hydrogenRadial_overlap_integrableOn hn u
  rw [Complex.sq_norm,Complex.normSq_apply,← RCLike.re_eq_complex_re,← RCLike.im_eq_complex_im,
    ← integral_re h,← integral_im h]
  simp only [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,sq]
  rfl

/-- The finite projection bound for a general angular coefficient. -/
theorem hydrogenRadial_projected_complex (M l : ℕ) (u : RadialTestComplex) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, ‖u.val r‖^2) ≤ hydrogenFormComplex l u.val +
      ∑ n ∈ Finset.Ioc l M, (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        ‖∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r‖^2 := by
  have h := add_le_add (hydrogenRadial_projected M l (radialRe u))
    (hydrogenRadial_projected M l (radialIm u))
  rw [add_add_add_comm (hydrogenForm ..), ← Finset.sum_add_distrib, ← mul_add,
    ← complex_mass_eq, ← hydrogenFormComplex_eq_add] at h
  refine h.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
  intro n hn
  rw [complex_overlap_eq (Finset.mem_Ioc.mp hn).1, mul_add]

theorem hydrogenRadial_gap_complex (M l : ℕ) (u : RadialTestComplex)
    (ho : ∀ n : ℕ, l < n → n ≤ M →
      (∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r) = 0) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, ‖u.val r‖^2) ≤ hydrogenFormComplex l u.val := by
  have h := hydrogenRadial_projected_complex M l u
  refine h.trans_eq ?_
  rw [Finset.sum_eq_zero, add_zero]
  intro n hn
  obtain ⟨hl,hm⟩ := Finset.mem_Ioc.mp hn
  simp [ho n hl hm]

end
end AtomicIonization.Unconditional
