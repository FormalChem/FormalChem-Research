module

public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenGap
public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! Hydrogenic shell filling for antisymmetric states. We first sum the
projected inequality over finite sets of tail modes. Only the nonnegative
mass, nuclear and gradient densities enter the separate Parseval limits. -/

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter Occupation
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace HydrogenFilling

variable {n : ℕ} {u : FormVector (n+1)} {lam : ℝ} {ι : Type}

private lemma count_mem {A X : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {g : A → X → ℂ} (hm : ∀ s, Measurable (g s)) (h : ∀ s, MemLp (g s) 2) :
    MemLp (Function.uncurry g) 2 (Measure.count.prod volume) := by
  have hg : Measurable (Function.uncurry g) := measurable_from_prod_countable_right hm
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hg.aestronglyMeasurable.norm.pow 2)).mpr
  exact ⟨Measure.ae_count_iff.mpr fun s => (h s).norm.integrable_sq,
    integrable_count_iff.mpr Summable.of_finite⟩

private lemma split_mem (i : Fin (n+1)) {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (h : ∀ s, MemLp (g s) 2) :
    MemLp (fun p => joint g ((splitParticle i).symm p)) 2 (siteMeasure.prod (sitesMeasure n)) :=
  ((count_mem (fun s => (hg s).measurable) h).comp_measurePreserving
    (splitSite_mp _)).comp_measurePreserving (splitParticle_mp i).symm

def spin (ψ : Space → ℂ) (σ τ : Fin 2) : Space → ℂ :=
  if τ = σ then ψ else 0

/-- Each spin-orbital costs at most one electron after summing over coordinates. -/
private theorem finite_pauli (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι)
    {ψ : Space → ℂ} (hm : Measurable ψ) (hp : MemLp ψ 2) (hn : (∫ x, ‖ψ x‖^2) = 1) :
    ∑ k ∈ s, ‖∫ x, conj (ψ x) * sliceFn i u.value (e k) σ x‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  let η := Function.uncurry (spin ψ σ)
  have hη : MemLp η 2 siteMeasure := by
    apply count_mem
    · intro τ
      by_cases ht : τ = σ
      · simpa only [spin, ht, ite_true] using hm
      rw [spin, ite_eq_right ht]
      exact measurable_const
    intro τ
    by_cases ht : τ = σ
    · simpa only [spin, ht, ite_true] using hp
    simp [spin, ht]
  have hη' : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1 := by
    rw [integral_prod _ hη.norm.integrable_sq, integral_count, Finset.sum_eq_single σ]
    · simpa only [η, Function.uncurry_apply_pair, spin, ite_true] using hn
    · intro τ _ ht
      simp [η, spin, ht]
    simp
  have hc s := (h.smooth s).continuous
  refine le_trans (le_of_eq ?_) (finite_slice_pauli h.sobolev hc i he s hη hη')
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : MemLp (slice i u (e k)) 2 siteMeasure :=
    OAI.Coulomb.fiberContract_memLp (Lp.memLp (e k)) (split_mem i hc h.sobolev.1)
  rw [integral_prod _ (OAI.Coulomb.integrable_star_mul hη hl), integral_count,
    Finset.sum_eq_single σ]
  · simp only [η, Function.uncurry_apply_pair, spin, ite_true]
    rfl
  · intro τ _ ht
    simp [η, spin, ht]
  simp

private theorem orbital_measurable (lam : ℝ) (j : ℕ) (a : HydrogenAngular.Label) :
    Measurable (scaledHydrogenOrbital lam j a) := by
  have hw := (HydrogenAngular.wave_smooth a).continuous
  have hr := (hydrogenRadial_smooth j a.1).continuous
  unfold scaledHydrogenOrbital hydrogenOrbital HydrogenAngular.orbital
  fun_prop

/-- Maximum correction for one spin, before multiplication by the mass per particle. -/
def loss (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, (hydrogenEnergy (M+1) - hydrogenEnergy j) * (j : ℝ)^2

private theorem finite_loss (hlam : 0 < lam) (M : ℕ) (h : SmoothState u)
    (i : Fin (n+1)) (σ : Fin 2) {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) :
    (∑ k ∈ s, ∑ j ∈ Finset.Icc 1 M, ∑ a ∈ HydrogenAngular.below j,
      lam^2 * (hydrogenEnergy (M+1) - hydrogenEnergy j) *
        ‖∫ x, conj (scaledHydrogenOrbital lam j a x) * sliceFn i u.value (e k) σ x‖^2) ≤
      lam^2 * loss M * (formMass u / ((n+1 : ℕ) : ℝ)) := by
  rw [Finset.sum_comm, loss, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  have hE := sub_nonneg.mpr (hydrogenEnergy_lt hj₁ (Nat.lt_succ_of_le hj₂)).le
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _a ∈ HydrogenAngular.below j,
    lam^2 * (hydrogenEnergy (M+1) - hydrogenEnergy j) * (formMass u / ((n+1 : ℕ) : ℝ)))
    (Finset.sum_le_sum fun a ha => ?_) (le_of_eq ?_)
  · rw [← Finset.mul_sum]
    have ha' := (HydrogenAngular.mem_below a j).mp ha
    exact mul_le_mul_of_nonneg_left
      (finite_pauli h i σ he s (orbital_measurable lam j a)
        (scaledHydrogenOrbital_mem hlam ha') (scaledHydrogenOrbital_mass hlam ha'))
      (mul_nonneg (sq_nonneg _) hE)
  · rw [Finset.sum_const, HydrogenAngular.card_below, nsmul_eq_mul, Nat.cast_pow]
    ring

private theorem finite_spin (hlam : 0 < lam) (M : ℕ) (h : SmoothState u)
    (i : Fin (n+1)) (σ : Fin 2) {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) :
    lam^2 * hydrogenEnergy (M+1) * (∑ k ∈ s, ∫ x, ‖sliceFn i u.value (e k) σ x‖^2) -
      lam^2 * loss M * (formMass u / ((n+1 : ℕ) : ℝ)) ≤
        ∑ k ∈ s, hydrogenQuadratic lam (sliceFn i u.value (e k) σ) := by
  have H := Finset.sum_le_sum (s := s) fun k _ =>
    hydrogen_projected_gap_scaled hlam M (h.slice_regular i (e k) σ).1
      (h.slice_regular i (e k) σ).2.1
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at H
  exact sub_le_iff_le_add.mpr (H.trans (add_le_add le_rfl (finite_loss hlam M h i σ he s)))

section Parseval
variable [Countable ι]

/-- Transfer a nonnegative weighted density from the spin configurations
to the tail basis, using Fubini only with integrable densities. -/
private theorem weighted_series (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (h : ∀ s, MemLp (g s) 2)
    {w : Space → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : ∀ s, Integrable fun x => w (x i) * ‖g s x‖^2) :
    HasSum (fun k => ∑ σ, ∫ x, w x * ‖sliceFn i g (B k) σ x‖^2)
      (∑ s, ∫ x, w (x i) * ‖g s x‖^2) := by
  let U := fun z : Sites (n+1) => w (z i).2 * ‖joint g z‖^2
  have hU : Integrable U (sitesMeasure (n+1)) := by
    let G := fun p : Spins (n+1) × Configuration (n+1) => w (p.2 i) * ‖g p.1 p.2‖^2
    have hG : Measurable G := measurable_from_prod_countable_right
      (fun s => (hw.comp (measurable_pi_apply i)).mul ((hg s).measurable.norm.pow_const 2))
    have hI : Integrable G (Measure.count.prod volume) :=
      (integrable_prod_iff hG.aestronglyMeasurable).mpr
        ⟨Measure.ae_count_iff.mpr hi, integrable_count_iff.mpr Summable.of_finite⟩
    have hiG := (splitSite_mp (n+1)).integrable_comp_of_integrable hI
    exact hiG
  let V := U ∘ (splitParticle i).symm
  have hV : Integrable V (siteMeasure.prod (sitesMeasure n)) :=
    (splitParticle_mp i).symm.integrable_comp_of_integrable hU
  let b := fun (k : ι) (z : Site) => w z.2 * ‖sliceFn i g (B k) z.1 z.2‖^2
  have hL := split_mem i hg h
  have hm (k) : AEStronglyMeasurable (b k) siteMeasure :=
    (hw.comp measurable_snd).aestronglyMeasurable.mul
      ((OAI.Coulomb.fiberContract_memLp (Lp.memLp (B k)) hL).aestronglyMeasurable.norm.pow 2)
  have hb (k) (z) : 0 ≤ b k z := mul_nonneg (hn _) (sq_nonneg _)
  have hs : ∀ᵐ z ∂siteMeasure, HasSum (fun k => b k z) (∫ y, V (z,y) ∂sitesMeasure n) := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hL] with z hz
    have he (y : Sites n) : (splitParticle i).symm (z,y) i = z := by
      simp [splitParticle, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    simp only [V, Function.comp_apply, U, he, integral_const_mul]
    exact (Occupation.parseval B hz).mul_left _
  have hi' (k) : Integrable (b k) siteMeasure :=
    hV.integral_prod_left.mono_nonneg (hm k) (Eventually.of_forall (hb k))
      (hs.mono fun z hsum => le_hasSum hsum k fun j _ => hb j z)
  have ht := Angular.integral_nonneg_series hm
    (fun k => Eventually.of_forall (hb k)) hV.integral_prod_left hs
  rw [← integral_prod _ hV] at ht
  have hv : (∫ p, V p ∂siteMeasure.prod (sitesMeasure n)) =
      ∑ s, ∫ x, w (x i) * ‖g s x‖^2 :=
    ((splitParticle_mp i).symm.integral_comp' U).trans (site_integral hU)
  rw [hv] at ht
  exact ht.congr_fun fun k => by rw [integral_prod _ (hi' k), integral_count]

private theorem unweighted_series (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (h : ∀ s, MemLp (g s) 2) :
    HasSum (fun k => ∑ σ, ∫ x, ‖sliceFn i g (B k) σ x‖^2) (∑ s, ∫ x, ‖g s x‖^2) := by
  simpa only [one_mul] using weighted_series i B hg h (w := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (fun s => by simpa using (h s).norm.integrable_sq)

private theorem nuclear_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun k => ∑ σ, ∫ x, ‖sliceFn i u.value (B k) σ x‖^2 / ‖x‖)
      (∑ s, ∫ x, ‖u.value s x‖^2 / ‖x i‖) := by
  have hi (s) : Integrable fun x => ‖x i‖⁻¹ * ‖u.value s x‖^2 := by
    simpa only [div_eq_mul_inv, mul_comm] using nuclear_integrable i (h.sobolev.1 s)
      (h.sobolev.2.1 s i) (h.sobolev.2.2.1 s i)
  simpa only [div_eq_mul_inv, mul_comm] using
    weighted_series i B (fun s => (h.smooth s).continuous) h.sobolev.1
      (w := fun x => ‖x‖⁻¹) (by fun_prop) (fun _ => by positivity) hi

private theorem gradient_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (a : Fin 3) :
    HasSum (fun k => ∑ σ, ∫ x, ‖lineDeriv ℝ (sliceFn i u.value (B k) σ) x
        (spaceDirections a)‖^2)
      (∑ s, ∫ x, ‖u.gradient s i a x‖^2) := by
  simp_rw [fun k σ x => (h.slice_regular i (B k) σ).2.2 x a]
  exact unweighted_series i B (fun s => (h.grad_smooth i a s).continuous)
    (fun s => h.sobolev.2.1 s i a)

def particleEnergy (lam : ℝ) (u : FormVector (n+1)) (i : Fin (n+1)) : ℝ :=
  (1/2 : ℝ) * (∑ s, ∑ a, ∫ x, ‖u.gradient s i a x‖^2) -
    lam * ∑ s, ∫ x, ‖u.value s x‖^2 / ‖x i‖

private theorem energy_series (lam : ℝ) (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun k => ∑ σ, hydrogenQuadratic lam (sliceFn i u.value (B k) σ))
      (particleEnergy lam u i) := by
  have hk := hasSum_sum (s := Finset.univ) (fun a _ => gradient_series h i B a)
  have H := (hk.mul_left (1/2 : ℝ)).sub ((nuclear_series h i B).mul_left lam)
  unfold particleEnergy
  rw [Finset.sum_comm]
  refine H.congr_fun fun k => ?_
  simp only [hydrogenQuadratic, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem particle_bound (hlam : 0 < lam) (M : ℕ) (h : SmoothState u)
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    lam^2 * hydrogenEnergy (M+1) * formMass u -
      2 * (lam^2 * loss M * (formMass u / ((n+1 : ℕ) : ℝ))) ≤ particleEnergy lam u i := by
  have hm : Tendsto (fun s : Finset ι => ∑ k ∈ s, ∑ σ, ∫ x, ‖sliceFn i u.value (B k) σ x‖^2)
      atTop (𝓝 (formMass u)) :=
    unweighted_series i B (fun s => (h.smooth s).continuous) h.sobolev.1
  have he : Tendsto (fun s : Finset ι => ∑ k ∈ s, ∑ σ,
      hydrogenQuadratic lam (sliceFn i u.value (B k) σ))
      atTop (𝓝 (particleEnergy lam u i)) := energy_series lam h i B
  refine le_of_tendsto_of_tendsto ((hm.const_mul _).sub_const _) he
    (Eventually.of_forall fun s => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
    finite_spin hlam M h i σ B.orthonormal s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm, Finset.sum_comm (s := s) (t := Finset.univ)]
  exact H

end Parseval

private theorem sum_particleEnergy (lam : ℝ) (u : FormVector (n+1)) :
    ∑ i, particleEnergy lam u i = formKinetic u - lam * formNuclear u := by
  simp only [particleEnergy, Finset.sum_sub_distrib, ← Finset.mul_sum, formKinetic, formNuclear]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (n+1)))]

/-- The factor N from summing over particle coordinates cancels the
denominator in each spin occupation. No division by the state mass occurs. -/
private theorem smooth_gap (hlam : 0 < lam) (M : ℕ) (h : SmoothState u) :
    (hydrogenEnergy (M+1) * ((n+1 : ℕ) : ℝ) - 2 * loss M) * lam^2 * formMass u ≤
      formKinetic u - lam * formNuclear u := by
  obtain ⟨w, B, hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w := OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => particle_bound hlam M h i B
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_particleEnergy] at H
  refine le_trans (le_of_eq ?_) H
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp

private theorem filled_bound {N M : ℕ} (lo : electronCount M ≤ N)
    (hi : N ≤ electronCount (M+1)) :
    -(11449/10000 : ℝ) * (N : ℝ)^((1 : ℝ)/3) ≤
      hydrogenEnergy (M+1) * N - 2 * loss M := by
  have h := hydrogen_occupation_lower lo hi (w := fun j => 2 * (j : ℝ)^2) (fun _ _ => le_rfl)
  refine h.trans_eq ?_
  unfold loss hydrogenEnergy
  rw [Nat.cast_succ, Finset.mul_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => by ring)

private theorem smooth_filling (hlam : 0 < lam) (h : SmoothState u) :
    -(11449/10000 : ℝ) * lam^2 * ((n+1 : ℕ) : ℝ)^((1 : ℝ)/3) * formMass u ≤
      formKinetic u - lam * formNuclear u := by
  obtain ⟨M, lo, hi⟩ := exists_filled_shell (n+1)
  rw [mul_right_comm (-(11449/10000 : ℝ)) (lam^2)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (filled_bound lo hi.le) (sq_nonneg lam)) (formMass_nonneg u)).trans
      (smooth_gap hlam M h)

private theorem pass_limit {N : ℕ} {v : ℕ → FormVector N} {u : FormVector N} {C : ℝ}
    (hm : Tendsto (fun k => formMass (v k)) atTop (𝓝 (formMass u)))
    (hk : ∀ s i a, Tendsto (fun k => ∫ x, ‖(v k).gradient s i a x‖^2) atTop
      (𝓝 (∫ x, ‖u.gradient s i a x‖^2)))
    (hn : ∀ s i, Tendsto (fun k => ∫ x, ‖(v k).value s x‖^2 / ‖x i‖) atTop
      (𝓝 (∫ x, ‖u.value s x‖^2 / ‖x i‖)))
    (h : ∀ k, C * formMass (v k) ≤ formKinetic (v k) - lam * formNuclear (v k)) :
    C * formMass u ≤ formKinetic u - lam * formNuclear u := by
  have ht : Tendsto (fun k => formKinetic (v k)) atTop (𝓝 (formKinetic u)) := by
    unfold formKinetic
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun s _ =>
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => hk s i a)
  have hp : Tendsto (fun k => formNuclear (v k)) atTop (𝓝 (formNuclear u)) := by
    unfold formNuclear
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun i _ => hn s i
  exact le_of_tendsto_of_tendsto (hm.const_mul C) (ht.sub (hp.const_mul lam))
    (Eventually.of_forall h)

private theorem compact_filling (hlam : 0 < lam) (hu : SobolevFermion u)
    {R : ℝ} (hs : SupportedInBox u R) :
    -(11449/10000 : ℝ) * lam^2 * ((n+1 : ℕ) : ℝ)^((1 : ℝ)/3) * formMass u ≤
      formKinetic u - lam * formNuclear u := by
  have hv m := mollifyFermion_sobolev m hu hs
  have h := mollifyFermion_strongH1 hu
  refine pass_limit (h.mass hv hu) (fun s i a => ?_) (h.nuclear hv hu) fun m => ?_
  · exact (h.2 s i a).integral_sq (fun m => (hv m).2.1 s i a) (hu.2.1 s i a)
  exact smooth_filling hlam ⟨hv m, mollifyFermion_smooth m hu, mollifyFermion_compact m hs,
    mollifyFermion_derivative m hu⟩

end HydrogenFilling

/-- Hydrogenic lower bound on the full fermionic form domain, homogeneous
in the mass of the state. -/
theorem real_hydrogen_shell_filling {N : ℕ} (hN : 1 ≤ N)
    {u : OAI.CoulombAtom.FormVector N} (hu : OAI.CoulombAtom.SobolevFermion u)
    {lam : ℝ} (hlam : 0 < lam) :
    -(11449 / 10000 : ℝ) * lam ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) *
        OAI.CoulombAtom.formMass u ≤
      OAI.CoulombAtom.formKinetic u - lam * OAI.CoulombAtom.formNuclear u := by
  cases N with
  | zero => omega
  | succ n =>
    refine HydrogenFilling.pass_limit (truncateForm_mass_tendsto hu)
      (truncateForm_kinetic_tendsto hu) (fun s i => ?_) fun k => ?_
    · exact truncateForm_coulomb_tendsto hu s (fun x => ‖x i‖) (by fun_prop)
        (fun _ => norm_nonneg _) (nuclear_integrable i (hu.1 s) (hu.2.1 s i) (hu.2.2.1 s i))
    refine HydrogenFilling.compact_filling hlam (hu.truncate k) (R := 2 * truncationRadius k)
      fun s => Eventually.of_forall fun x hx => ?_
    obtain ⟨i, hi⟩ := hx
    exact truncateForm_support k u s x i hi.le

end
end AtomicIonization.Unconditional
