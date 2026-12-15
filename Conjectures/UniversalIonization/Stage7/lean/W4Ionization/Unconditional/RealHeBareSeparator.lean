import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeSpinProjection
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHydrogenFilling
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.HeliumBridge
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPSGroundVirial

/-! The bare hydrogenic separator for neutral helium, on the full form domain. -/
namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 450000

namespace HeBare

open HydrogenAngular

private def ground : Label := ⟨0, 0⟩

private theorem ground_wave (x : Space) : wave ground x = wave ground 0 := by
  have h : (solid ground).IsHomogeneous 0 := (solid_spec ground).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  unfold wave
  rw [h]
  simp [HydrogenAngular.value]

/-- The angular basis construction does not fix a complex phase. -/
private theorem ground_phase :
    ∃ z : ℂ, ‖z‖ ^ 2 = 1 ∧ scaledHydrogenOrbital 2 1 ground =ᵐ[volume]
      fun x => z * he1sOrbital x := by
  let z := (Real.sqrt (2 ^ 3) : ℂ) * HydrogenRadial.scale 1 0 * wave ground 0 /
    (Real.sqrt (8 / Real.pi) : ℂ)
  have hz : scaledHydrogenOrbital 2 1 ground =ᵐ[volume] fun x => z * he1sOrbital x := by
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have hp : (Real.sqrt (8 / Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold scaledHydrogenOrbital hydrogenOrbital orbital
    dsimp only
    rw [ground_wave]
    have hr (r : ℝ) : hydrogenRadial 1 ground.1 r =
        HydrogenRadial.scale 1 0 * (r * Real.exp (-r)) := by
      norm_num [hydrogenRadial, ground, HydrogenRadial.raw, HydrogenRadial.poly,
        HydrogenRadial.rate]
    rw [hr, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      he1sOrbital, neg_mul, Complex.real_smul]
    unfold z
    push_cast
    field_simp
  refine ⟨z, ?_, hz⟩
  have h := scaledHydrogenOrbital_mass (show (0 : ℝ) < 2 by norm_num)
    (show ground.1 < 1 by decide)
  rw [← h]
  symm
  calc
    _ = ∫ x, ‖z‖ ^ 2 * ‖he1sOrbital x‖ ^ 2 :=
      integral_congr_ae (hz.mono fun x hx => by simp only [hx, norm_mul, mul_pow])
    _ = _ := by rw [integral_const_mul, he1sOrbital_mass, mul_one]

theorem one_gap {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(1/2 : ℝ) * (∫ x, ‖f x‖ ^ 2) ≤ hydrogenQuadratic 2 f +
      3/2 * ‖∫ x, star (he1sOrbital x) * f x‖ ^ 2 := by
  have h := hydrogen_projected_gap_scaled (show (0 : ℝ) < 2 by norm_num) 1 hf hc
  have hb : below 1 = {ground} := by
    have hi : ground ∈ below 1 := (mem_below ground 1).mpr (by decide)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (below 1).card = 1 by rw [card_below]; norm_num)
    rw [ha] at hi ⊢
    rw [Finset.mem_singleton.mp hi]
  obtain ⟨z, hz, he⟩ := ground_phase
  have hi : (∫ x, conj (scaledHydrogenOrbital 2 1 ground x) * f x) =
      star z * ∫ x, star (he1sOrbital x) * f x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx, mul_assoc]
  rw [Finset.Icc_self, Finset.sum_singleton, hb, Finset.sum_singleton, hi, norm_mul,
    mul_pow, norm_star, hz, one_mul] at h
  norm_num [hydrogenEnergy] at h ⊢
  linarith


open OAI.Coulomb (fiberContract fiberContract_memLp fiberContract_norm_sq_le
  integral_tensorPair tensorPair_memLp integrable_star_mul norm_toLp_sq_complex inner_toLp_complex)

private abbrev P := Space × Space
private abbrev g := he1sOrbital
private def contract (f : P → ℂ) := fiberContract (μ := volume) g f
private def mass {A : Type} [MeasureSpace A] (f : A → ℂ) : ℝ := ∫ a, ‖f a‖ ^ 2

private theorem self_pair {A : Type} [MeasureSpace A] {f : A → ℂ} (hf : MemLp f 2) :
    (∫ x, star (f x) * f x) = (mass f : ℂ) := by
  rw [← inner_toLp_complex hf hf, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    norm_toLp_sq_complex hf]
  rfl

private theorem subtract_sq {A : Type} [MeasureSpace A] {f v : A → ℂ} (hf : MemLp f 2)
    (hv : MemLp v 2) (h : (∫ x, star (v x) * f x) = (mass v : ℂ)) :
    mass (f - v) = mass f - mass v := by
  rw [← inner_toLp_complex hv hf] at h
  unfold mass at *
  rw [← norm_toLp_sq_complex (hf.sub hv), MemLp.toLp_sub hf hv, norm_sub_sq (𝕜 := ℂ),
    inner_re_symm, h, norm_toLp_sq_complex hf, norm_toLp_sq_complex hv]
  change (∫ x, ‖f x‖ ^ 2) - 2 * (∫ x, ‖v x‖ ^ 2) + (∫ x, ‖v x‖ ^ 2) = _
  ring

private theorem tensor_mass (u v : Space → ℂ) :
    mass (fun p : P => u p.1 * v p.2) = mass u * mass v := by
  simp only [mass, norm_mul, mul_pow]
  exact integral_prod_mul (fun x => ‖u x‖ ^ 2) (fun y => ‖v y‖ ^ 2)

private theorem mass_swap (f : P → ℂ) : mass (f ∘ Prod.swap) = mass f :=
  Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p => ‖f p‖ ^ 2)

/-- Contract the complementary part in the other variable. This retains
exactly the common tensor coefficient in the sum of the two occupations. -/
private theorem two_occupations {f : P → ℂ} (hf : MemLp f 2) :
    mass (contract f) + mass (contract (f ∘ Prod.swap)) ≤ mass f +
      ‖∫ p : P, star (g p.1 * g p.2) * f p‖ ^ 2 := by
  let a := contract f
  let b := contract (f ∘ Prod.swap)
  let c := ∫ x, star (g x) * a x
  let v := fun p : P => a p.1 * g p.2
  have hg : MemLp g 2 := he1sOrbital_mem
  have hm : mass g = 1 := he1sOrbital_mass
  have ha : MemLp a 2 := fiberContract_memLp hg hf
  have hs : MemLp (f ∘ Prod.swap) 2 := hf.comp_measurePreserving Measure.measurePreserving_swap
  have hb : MemLp b 2 := fiberContract_memLp hg hs
  have hv : MemLp v 2 := tensorPair_memLp ha hg
  have hvm : mass v = mass a := (tensor_mass a g).trans (by rw [hm, mul_one])
  have hsub : mass (f - v) = mass f - mass a := by
    rw [subtract_sq hf hv, hvm]
    rw [hvm]
    exact (integral_tensorPair ha hg hf).trans (self_pair ha)
  have hc : (∫ p : P, star (g p.1 * g p.2) * f p) = c := integral_tensorPair hg hg hf
  have hc' : (∫ y, star (g y) * b y) = c := by
    change (∫ y, star (g y) * fiberContract (μ := volume) g (f ∘ Prod.swap) y) = c
    rw [← integral_tensorPair hg hg hs, ← hc]
    symm
    rw [Measure.volume_eq_prod, ← integral_prod_swap (fun p : P => star (g p.1 * g p.2) * f p)]
    simp [mul_comm]
  have hcm : mass (c • g) = ‖c‖ ^ 2 := by
    simp only [mass, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]
    rw [show (∫ x, ‖g x‖ ^ 2) = 1 from hm, mul_one]
  have hsub' : mass (b - c • g) = mass b - ‖c‖ ^ 2 := by
    rw [subtract_sq hb (hg.const_smul c), hcm]
    rw [hcm]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, integral_const_mul, hc']
    exact (Complex.conj_mul' c).trans (Complex.ofReal_pow _ _).symm
  have hv' : contract ((f - v) ∘ Prod.swap) =ᵐ[volume] b - c • g := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hs] with y hy
    have hI : Integrable (fun x => star (g x) * f (x,y)) := integrable_star_mul hg hy
    have hJ := (integrable_star_mul hg ha).mul_const (g y)
    change (∫ x, star (g x) * (f (x,y) - a x * g y)) = b y - c * g y
    simp only [mul_sub, ← mul_assoc]
    rw [integral_sub hI hJ, integral_mul_const]
    rfl
  have ht : mass (contract ((f - v) ∘ Prod.swap)) ≤ mass g * mass ((f - v) ∘ Prod.swap) :=
    fiberContract_norm_sq_le hg ((hf.sub hv).comp_measurePreserving Measure.measurePreserving_swap)
  have he : mass (contract ((f - v) ∘ Prod.swap)) = mass (b - c • g) :=
    integral_congr_ae (hv'.mono fun y hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy)
  rw [he, hsub', hm, one_mul, mass_swap, hsub] at ht
  rw [hc]
  change mass a + mass b ≤ mass f + ‖c‖ ^ 2
  linarith


private def particle (u : FormVector 2) (s : Spins 2) (i : Fin 2) : ℝ :=
  (1/2 : ℝ) * (∑ a, ∫ x, ‖u.gradient s i a x‖ ^ 2) -
    2 * ∫ x, ‖u.value s x‖ ^ 2 / ‖x i‖

private theorem integrate_gap {u : FormVector 2} (h : Occupation.SmoothState (n := 1) u)
    (s : Spins 2) (i : Fin 2) (e : P ≃L[ℝ] Configuration 2) (he : MeasurePreserving e (volume.prod volume) volume)
    (hi : ∀ z, e z i = z.2) (hd : ∀ a, e (0, spaceDirections a) = direction i a) :
    -(1/2 : ℝ) * mass (u.value s) ≤ particle u s i +
      3/2 * mass (contract (u.value s ∘ e)) := by
  let f := u.value s ∘ e
  let m := fun y : Space => ∫ x : Space, ‖f (y,x)‖ ^ 2
  let k := fun (a : Fin 3) (y : Space) => ∫ x : Space, ‖u.gradient s i a (e (y,x))‖ ^ 2
  let n := fun y : Space => ∫ x : Space, ‖f (y,x)‖ ^ 2 / ‖x‖
  have hf : MemLp f 2 (volume.prod volume) := (h.sobolev.1 s).comp_measurePreserving he
  have hm : Integrable m := hf.norm.integrable_sq.integral_prod_left
  have hK (a) : Integrable (fun p : P => ‖u.gradient s i a (e p)‖ ^ 2)
      (volume.prod volume) := ((h.sobolev.2.1 s i a).comp_measurePreserving he).norm.integrable_sq
  have hk (a) : Integrable (k a) := (hK a).integral_prod_left
  have hN : Integrable (fun p : P => ‖f p‖ ^ 2 / ‖p.2‖) (volume.prod volume) := by
    simpa only [f, Function.comp_def, hi] using he.integrable_comp_of_integrable
      (nuclear_integrable i (h.sobolev.1 s) (h.sobolev.2.1 s i) (h.sobolev.2.2.1 s i))
  have hn : Integrable n := hN.integral_prod_left
  have hc : Integrable (fun y => ‖contract f y‖ ^ 2) :=
    (fiberContract_memLp he1sOrbital_mem hf).norm.integrable_sq
  have hks := integrable_finsetSum Finset.univ (fun a _ => hk a)
  have hs (y : Space) : -(1/2 : ℝ) * m y ≤
      (1/2 : ℝ) * (∑ a, k a y) - 2 * n y + 3/2 * ‖contract f y‖ ^ 2 := by
    have hsm : ContDiff ℝ ∞ (fun x => f (y,x)) :=
      (h.smooth s).comp (e.contDiff.comp (contDiff_const.prodMk contDiff_id))
    have hcp : HasCompactSupport (fun x => f (y,x)) := by
      have hq : HasCompactSupport f := (h.compact s).comp_homeomorph e.toHomeomorph
      refine HasCompactSupport.intro (hq.isCompact.image continuous_snd) fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport (fun hz => hx ⟨(y,x), hz, rfl⟩)
    have hd' (x : Space) (a : Fin 3) :
        lineDeriv ℝ (fun z => f (y,z)) x (spaceDirections a) = u.gradient s i a (e (y,x)) := by
      have hd₁ := (e.hasFDerivAt (x := (y,x))).comp x (hasFDerivAt_prodMk_right y x)
      have hd₂ := ((h.smooth s).differentiable (by simp) (e (y,x))).hasFDerivAt.comp x hd₁
      rw [(hsm.differentiable (by simp) x).lineDeriv_eq_fderiv]
      change fderiv ℝ (u.value s ∘ (e ∘ fun z => (y,z))) x (spaceDirections a) = _
      rw [hd₂.fderiv]
      change fderiv ℝ (u.value s) (e (y,x)) (e (0,spaceDirections a)) = _
      rw [hd, h.deriv]
    have H := one_gap hsm hcp
    simp only [hydrogenQuadratic, hd'] at H
    exact H
  have H := integral_mono (hm.const_mul (-(1/2 : ℝ)))
    (((hks.const_mul (1/2 : ℝ)).sub (hn.const_mul 2)).add (hc.const_mul (3/2 : ℝ))) hs
  have hm' : (∫ y, m y) = mass (u.value s) := by
    exact (integral_prod _ hf.norm.integrable_sq).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.value s x‖ ^ 2))
  have hk' (a) : (∫ y, k a y) = ∫ x, ‖u.gradient s i a x‖ ^ 2 :=
    (integral_prod _ (hK a)).symm.trans
      (he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.gradient s i a x‖ ^ 2))
  have hn' : (∫ y, n y) = ∫ x, ‖u.value s x‖ ^ 2 / ‖x i‖ := by
    refine (integral_prod _ hN).symm.trans ?_
    simpa only [hi, f, Function.comp_apply] using he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => ‖u.value s x‖ ^ 2 / ‖x i‖)
  rw [integral_add' ((hks.const_mul (1/2 : ℝ)).sub (hn.const_mul 2)) (hc.const_mul (3/2 : ℝ)),
    integral_sub' (hks.const_mul (1/2 : ℝ)) (hn.const_mul 2)] at H
  simp only [integral_const_mul, integral_finsetSum _ (fun a _ => hk a), hm', hk', hn'] at H
  exact H


private def overlap (f : Configuration 2 → ℂ) := ∫ x, star (he1sPair x) * f x

private theorem smooth_sector {u : FormVector 2} (h : Occupation.SmoothState (n := 1) u)
    (s : Spins 2) :
    -(5/2 : ℝ) * mass (u.value s) - 3/2 * ‖overlap (u.value s)‖ ^ 2 ≤
      ∑ i, particle u s i := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ Space).symm
  let e' := (ContinuousLinearEquiv.prodComm ℝ Space Space).trans e
  have he : MeasurePreserving e := (volume_preserving_finTwoArrow Space).symm
  have he' : MeasurePreserving e' := he.comp Measure.measurePreserving_swap
  have hd (a) : e (0, spaceDirections a) = direction 1 a := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change _ = (direction (N := 2) 1 a 0, direction (N := 2) 1 a 1)
    simp [spaceDirections, direction]
  have hd' (a) : e' (0, spaceDirections a) = direction 0 a := by
    change e (spaceDirections a, 0) = _
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change _ = (direction (N := 2) 0 a 0, direction (N := 2) 0 a 1)
    simp [spaceDirections, direction]
  have h₁ := integrate_gap h s 1 e he (fun _ => rfl) hd
  have h₀ := integrate_gap h s 0 e' he' (fun _ => rfl) hd'
  have H := two_occupations ((h.sobolev.1 s).comp_measurePreserving he)
  have hm : mass (u.value s ∘ e) = mass (u.value s) :=
    he.integral_comp e.toHomeomorph.measurableEmbedding (fun x => ‖u.value s x‖ ^ 2)
  have hc : (∫ p : P, star (g p.1 * g p.2) * (u.value s ∘ e) p) = overlap (u.value s) :=
    he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x => star (he1sPair x) * u.value s x)
  rw [hm, hc] at H
  change mass (contract (u.value s ∘ e)) + mass (contract (u.value s ∘ e')) ≤ _ at H
  rw [Fin.sum_univ_two]
  linarith

private def Bound (u : FormVector 2) : Prop :=
  -(5/2 : ℝ) * formMass u - 3/2 * (∑ s, ‖overlap (u.value s)‖ ^ 2) ≤ formEnergy 2 u

private theorem smooth {u : FormVector 2} (h : Occupation.SmoothState (n := 1) u) : Bound u := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun s _ => smooth_sector h s
  simp only [particle, mass, Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  unfold Bound
  rw [formEnergy_parts]
  apply H.trans
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact integral_nonneg fun _ => by positivity
  exact le_rfl

private theorem limit {v : ℕ → FormVector 2} {u : FormVector 2}
    (hu : SobolevFermion u) (hv : ∀ n, SobolevFermion (v n))
    (hm : Tendsto (fun n => formMass (v n)) atTop (𝓝 (formMass u)))
    (he : Tendsto (fun n => formEnergy 2 (v n)) atTop (𝓝 (formEnergy 2 u)))
    (hl : ∀ s, StrongL2 (fun n => (v n).value s) (u.value s))
    (h : ∀ n, Bound (v n)) : Bound u := by
  have ha (s) : Tendsto (fun n => overlap ((v n).value s)) atTop (𝓝 (overlap (u.value s))) := by
    have H := (tendsto_const_nhds (x := he1sPairValue)).inner (𝕜 := ℂ)
      ((hl s).toLp_tendsto (fun n => (hv n).1 s) (hu.1 s))
    simpa only [he1sPairValue, inner_toLp_complex, overlap] using H
  exact le_of_tendsto_of_tendsto
    ((hm.const_mul _).sub ((tendsto_finsetSum Finset.univ
      (fun s _ => (ha s).norm.pow 2)).const_mul _)) he (Eventually.of_forall h)

private theorem compact {u : FormVector 2} (hu : SobolevFermion u) {R : ℝ}
    (hs : SupportedInBox u R) : Bound u := by
  have hv n := mollifyFermion_sobolev n hu hs
  have h := mollifyFermion_strongH1 hu
  exact limit hu hv (h.mass hv hu) (h.energy hv hu 2) h.1 fun n =>
    smooth ⟨hv n, mollifyFermion_smooth n hu, mollifyFermion_compact n hs,
      mollifyFermion_derivative n hu⟩

theorem sobolev {u : FormVector 2} (hu : SobolevFermion u) :
    -(5/2 : ℝ) * formMass u - 3/2 * (∑ s, ‖∫ x, star (he1sPair x) * u.value s x‖ ^ 2) ≤
      formEnergy 2 u := by
  refine limit hu (fun n => hu.truncate n) (truncateForm_mass_tendsto hu)
    (truncateForm_energy_tendsto hu 2) (fun s => ?_) (fun n => ?_)
  · refine strongL2_of_ae_contraction (hu.1 s) (fun n => ⟨(hu.truncate n).1 s,
      integral_mono ((hu.truncate n).1 s).norm.integrable_sq (hu.1 s).norm.integrable_sq
        (truncateForm_value_sq_le n u s)⟩) ?_
    exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((truncateForm_eventually_identity u s x).mono fun _ hk => hk.1.symm)
  refine compact (hu.truncate n) (R := 2 * truncationRadius n)
    fun s => Eventually.of_forall fun x hx => ?_
  obtain ⟨i, hi⟩ := hx
  exact truncateForm_support n u s x i hi.le

end HeBare

theorem real_he_bare_separator (G : fermionGraph 2) :
    -(5/2 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 -
      3/2 * ‖⟪he1s2SingletValue, fermionGraphValue 2 G⟫_ℂ‖ ^ 2 ≤
      formEnergy 2 (graphFormVector G) := by
  have h := HeBare.sobolev (graphFormVector_sobolev G)
  unfold he1s2SingletValue
  rw [← hePairCoeff_mass]
  simp only [hePairCoeff_integral]
  rw [show formMass (graphFormVector G) = ‖fermionGraphValue 2 G‖ ^ 2 by
    simp only [formMass, graphFormVector_value_eq, graph_mass_integral]] at h
  exact h

theorem real_he_triplet_floor {G : fermionGraph 2} (h : G ∈ heTripletSpace) :
    -(5/2 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 2 (graphFormVector G) := by
  simpa only [he1s2SingletValue, he_triplet_overlap h, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero] using real_he_bare_separator G


attribute [local irreducible] E H fermionGraph fermionGraphValue graphFormVector coulombFormOperator
  formEnergy he1s2Singlet

theorem real_he_below_separator : E 2 2 < -(5/2 : ℝ) :=
  real_he_chandrasekhar_upper.trans_lt (by norm_num)

theorem real_he_ground_exists :
    ∃ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧ WeakEigen 2 (E 2 2) Φ := by
  obtain ⟨Φ, hn, hw, _⟩ := normalized_threshold_ground_state (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 2) real_helium_ground_state_exists
  exact ⟨Φ, hn, by simpa only [Nat.cast_ofNat] using hw⟩

variable {Φ G : fermionGraph 2} {e : ℝ}

theorem he_weak_left (h : WeakEigen 2 e Φ) (G : fermionGraph 2) :
    ⟪Φ, coulombFormOperator 2 2 G⟫_ℂ =
      (e : ℂ) * ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ := by
  have hs : ⟪coulombFormOperator 2 2 Φ, G⟫_ℂ = ⟪Φ, coulombFormOperator 2 2 G⟫_ℂ :=
    (coulombFormOperator_selfAdjoint 2 2).isSymmetric Φ G
  refine hs.symm.trans ?_
  have hc := congrArg (conj : ℂ → ℂ) (h G)
  simp only [inner_conj_symm, map_mul, Complex.conj_ofReal] at hc
  exact hc.trans (congrArg ((e : ℂ) * ·)
    (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 Φ) (fermionGraphValue 2 G)))

theorem he_weak_energy (h : WeakEigen 2 e Φ) :
    formEnergy 2 (graphFormVector Φ) = e * ‖fermionGraphValue 2 Φ‖ ^ 2 := by
  rw [← coulombFormOperator_inner, h Φ, Complex.re_ofReal_mul]
  exact congrArg (e * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (fermionGraphValue 2 Φ)).symm

theorem he_inner_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x : V} (h : ‖x‖ ^ 2 = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, h, Complex.ofReal_one]

private theorem he_add_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y : V} (hn : ‖x‖ ^ 2 = 1) (ho : ⟪x, y⟫_ℂ = 0) (c : ℂ) :
    ‖c • x + y‖ ^ 2 = ‖c‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, ho, norm_smul, mul_pow, hn]
  simp

private theorem he_diag_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) (x y : V) (c : ℂ)
    (hx : ⟪x, A x⟫_ℂ = (e : ℂ)) (hxy : ⟪x, A y⟫_ℂ = 0) (hyx : ⟪y, A x⟫_ℂ = 0) :
    (⟪c • x + y, A (c • x + y)⟫_ℂ).re = e * ‖c‖ ^ 2 + (⟪y, A y⟫_ℂ).re := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hx, hxy, hyx, mul_zero, add_zero, zero_add, Complex.add_re]
  rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

private theorem he_cancel_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y z : V) (hz : ⟪z, x⟫_ℂ ≠ 0) :
    ⟪z, (-⟪z, y⟫_ℂ / ⟪z, x⟫_ℂ) • x + y⟫_ℂ = 0 := by
  rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hz, neg_add_cancel]

private theorem he_project_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) (hx : ‖x‖ ^ 2 = 1) : ⟪x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, he_inner_one hx, mul_one, sub_self]

set_option maxHeartbeats 950000 in
theorem he_weak_split (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1) (h : WeakEigen 2 e Φ)
    (ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0) (c : ℂ) :
    ‖fermionGraphValue 2 (c • Φ + G)‖ ^ 2 = ‖c‖ ^ 2 + ‖fermionGraphValue 2 G‖ ^ 2 ∧
    formEnergy 2 (graphFormVector (c • Φ + G)) =
      e * ‖c‖ ^ 2 + formEnergy 2 (graphFormVector G) := by
  have ho' : ⟪fermionGraphValue 2 G, fermionGraphValue 2 Φ⟫_ℂ = 0 :=
    (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 G) (fermionGraphValue 2 Φ)).symm.trans
      ((congrArg (conj : ℂ → ℂ) ho).trans (map_zero _))
  constructor
  · rw [map_add, map_smul]
    exact he_add_sq hn ho c
  have hself := he_inner_one (x := fermionGraphValue 2 Φ) hn
  rw [← coulombFormOperator_inner, ← coulombFormOperator_inner]
  refine he_diag_sum _ Φ G c ?_ ?_ ?_
  · rw [h Φ, hself, mul_one]
  · rw [he_weak_left h G, ho, mul_zero]
  · rw [h G, ho', mul_zero]

set_option maxHeartbeats 950000 in
/-- Remove the single bad direction by adding a multiple of the ground state.
The remaining coefficient of that multiple in the inequality is nonnegative. -/
theorem real_he_ground_floor (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (G : fermionGraph 2)
    (ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0) :
    -(5/2 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 2 (graphFormVector G) := by
  have he := real_he_below_separator
  have hp : ⟪he1s2SingletValue, fermionGraphValue 2 Φ⟫_ℂ ≠ 0 := by
    intro hz
    have H := real_he_bare_separator Φ
    rw [hz, hn, he_weak_energy h, hn, norm_zero] at H
    linarith
  let c := -⟪he1s2SingletValue, fermionGraphValue 2 G⟫_ℂ /
    ⟪he1s2SingletValue, fermionGraphValue 2 Φ⟫_ℂ
  have hc : ⟪he1s2SingletValue, fermionGraphValue 2 (c • Φ + G)⟫_ℂ = 0 := by
    rw [map_add, map_smul]
    exact he_cancel_inner (fermionGraphValue 2 Φ) (fermionGraphValue 2 G) he1s2SingletValue hp
  have H := real_he_bare_separator (c • Φ + G)
  obtain ⟨hm, hq⟩ := he_weak_split hn h ho c
  rw [hc, hm, hq, norm_zero] at H
  linarith only [H, mul_le_mul_of_nonneg_right he.le (sq_nonneg ‖c‖)]

theorem real_he_ground_with_floor :
    ∃ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧ WeakEigen 2 (E 2 2) Φ ∧
      ∀ G : fermionGraph 2, ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0 →
        -(5/2 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 2 (graphFormVector G) := by
  obtain ⟨Φ, hn, h⟩ := real_he_ground_exists
  exact ⟨Φ, hn, h, real_he_ground_floor hn h⟩

theorem he_ground_residual_orthogonal (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (G : fermionGraph 2) :
    ⟪fermionGraphValue 2 Φ, fermionGraphValue 2
      (G - ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ • Φ)⟫_ℂ = 0 := by
  rw [map_sub, map_smul]
  exact he_project_inner (fermionGraphValue 2 Φ) (fermionGraphValue 2 G) hn

theorem real_he_ground_simple (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (hG : WeakEigen 2 (E 2 2) G) :
    G = ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ • Φ := by
  let c := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ
  let R := G - c • Φ
  have hr : WeakEigen 2 (E 2 2) R := by
    intro U
    simp only [R, map_sub, map_smul, inner_sub_right, inner_smul_right U _ c,
      inner_smul_right (fermionGraphValue 2 U) (fermionGraphValue 2 Φ) c, hG U, h U]
    ring
  have hf := real_he_ground_floor hn h R (he_ground_residual_orthogonal hn G)
  rw [he_weak_energy hr] at hf
  apply sub_eq_zero.mp
  apply fermionGraphValue_injective 2
  rw [map_zero]
  change fermionGraphValue 2 R = 0
  by_contra hne
  exact (not_lt_of_ge hf) (mul_lt_mul_of_pos_right real_he_below_separator
    (sq_pos_of_pos (norm_pos_iff.mpr hne)))

theorem real_he_ground_unique_phase (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (hnG : ‖fermionGraphValue 2 G‖ ^ 2 = 1)
    (hG : WeakEigen 2 (E 2 2) G) : ∃ z : ℂ, ‖z‖ = 1 ∧ G = z • Φ := by
  let z := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ
  have he : G = z • Φ := real_he_ground_simple hn h hG
  refine ⟨z, ?_, he⟩
  rw [he, map_smul, norm_smul, mul_pow, hn, mul_one] at hnG
  nlinarith [norm_nonneg z]

end
end W4Ionization.Unconditional
