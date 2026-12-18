import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealWeightedRemoval
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealMollifier
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIndex
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularS0
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Variational.PhysicalBridge
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FieldAnalysis.ConfigurationMeasurableEquiv

namespace W4Ionization.Unconditional
open MeasureTheory Filter OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section

variable {N n : ℕ} {v : FormVector N}
set_option maxHeartbeats 1100000

theorem sobolev_formDomain (hv : SobolevFermion v) :
    OAI.NeutralAtom.FormDomain v.value v.gradient := by
  refine ⟨hv.2.2.2, ?_, hv.1, hv.2.1, ?_, ?_⟩
  · intro s i a φ hφ hc
    have he (x) : lineDeriv ℝ φ x (direction i a) = fderiv ℝ φ x (direction i a) :=
      (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
    simpa only [he, mul_comm] using! hv.2.2.1 s i a φ hφ hc
  · intro s i
    simpa only [div_eq_mul_inv, mul_comm] using
      nuclear_integrable i (hv.1 s) (hv.2.1 s i) (hv.2.2.1 s i)
  · intro s i j hij
    simpa only [div_eq_mul_inv, mul_comm] using
      pair_integrable i j hij.ne (hv.1 s) (hv.2.1 s i) (hv.2.2.1 s i)

def fermionH1 (hv : SobolevFermion v) : OAI.Coulomb.H1Vector N :=
  OAI.NeutralAtom.asH1 v.value v.gradient (sobolev_formDomain hv).2.1 hv.1 hv.2.1

theorem fermionH1_antisymmetric (hv : SobolevFermion v) :
    OAI.Coulomb.Antisymmetric (fermionH1 hv) :=
  OAI.NeutralAtom.asH1_antisymmetric (sobolev_formDomain hv)

theorem fermionH1_mass (hv : SobolevFermion v) :
    OAI.Coulomb.mass (fermionH1 hv) = formMass v :=
  OAI.NeutralAtom.asH1_mass (sobolev_formDomain hv).2.1 hv.1 hv.2.1

theorem screened_lower_of_smooth (Z β L : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (u : fermionGraph N) {R : ℝ} (hs : SupportedInBox (graphFormVector u) R)
    (h : ∀ v : FormVector N, SobolevFermion v →
      (∀ s, ContDiff ℝ ∞ (v.value s)) → (∀ s, HasCompactSupport (v.value s)) →
      (∀ s i a x, fderiv ℝ (v.value s) x (direction i a) = v.gradient s i a x) →
      L * formMass v ≤ ∑ i, qBetaScreenedAt Z β S v i) :
    L * ‖fermionGraphValue N u‖^2 ≤ ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i := by
  have hu := graphFormVector_sobolev u
  have hv m := mollifyFermion_sobolev m hu hs
  have hm := (mollifyFermion_strongH1 hu).mass hv hu
  have he (i : Fin N) :
      Tendsto (fun m => qBetaScreenedAt Z β S (mollifyFermion m (graphFormVector u)) i)
        atTop (𝓝 (qBetaScreenedAt Z β S (graphFormVector u) i)) :=
    mollifyFermion_screenedAt_tendsto hu hs Z β hS i
  have hmass : formMass (graphFormVector u) = ‖fermionGraphValue N u‖^2 := by
    simp only [formMass, graphFormVector_value_eq, graph_mass_integral]
  rw [← hmass]
  exact le_of_tendsto_of_tendsto (hm.const_mul L)
    (tendsto_finsetSum _ (fun i _ => he i)) (Eventually.of_forall fun m =>
      h _ (hv m) (mollifyFermion_smooth m hu) (mollifyFermion_compact m hs)
        (mollifyFermion_derivative m hu))

section Spectral

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →ₗ[ℂ] E} {d : ℕ} {B : OrthonormalBasis (Fin d) ℂ E} {ev : Fin d → ℝ}
  {Q : RadialTestComplex → ℝ} {R : E →ₗ[ℂ] RadialTestComplex} {θ : ℝ}

private theorem no_negative_plane (hQ : negIndexComplex Q ≤ 1)
    (P : (Fin 2 → ℂ) →ₗ[ℂ] RadialTestComplex) (hz : Q 0 = 0)
    (hn : ∀ x, x ≠ 0 → Q (P x) < 0) : False := by
  have hi : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    exact (hn x h).ne (by rw [hx,hz])
  have hneg : ∀ x : LinearMap.range P, x ≠ 0 → Q x.val < 0 := by
    rintro ⟨_,x,rfl⟩ hx
    apply hn
    rintro rfl
    exact hx (Subtype.ext (map_zero P))
  have he : (Module.finrank ℂ (LinearMap.range P) : ℕ∞) ≤ negIndexComplex Q :=
    le_iSup_of_le (LinearMap.range P) (le_iSup_of_le (inferInstance :
      FiniteDimensional ℂ (LinearMap.range P)) (le_iSup_of_le hneg le_rfl))
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin] at he
  norm_num at he
  exact (show (1 : ℕ∞) < 2 by norm_num).not_ge (he.trans hQ)

private theorem second_eigen_bound (hB : ∀ i, T (B i) = (ev i : ℂ) • B i)
    (hQ : negIndexComplex Q ≤ 1)
    (hR : ∀ x, 4 * Real.pi * Q (R x) = (⟪x,T x⟫_ℂ).re - θ*‖x‖^2)
    {i j : Fin d} (hij : i ≠ j) (hl : ev i ≤ ev j) : θ ≤ ev j := by
  by_contra! hj
  let L : (Fin 2 → ℂ) →ₗ[ℂ] E :=
    (LinearMap.proj (0 : Fin 2)).smulRight (B i) +
      (LinearMap.proj (1 : Fin 2)).smulRight (B j)
  have h0 := hR 0
  simp only [map_zero,inner_zero_left,Complex.zero_re,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at h0
  apply no_negative_plane hQ (R.comp L) ((mul_eq_zero.mp h0).resolve_left (by positivity))
  intro z hz
  apply neg_of_mul_neg_right _ (by positivity : 0 ≤ 4*Real.pi)
  rw [LinearMap.comp_apply,hR]
  have he : L z = z 0 • B i + z 1 • B j := rfl
  have hnorm : ‖L z‖^2 = ‖z 0‖^2 + ‖z 1‖^2 := by
    rw [he,norm_add_sq (𝕜 := ℂ),inner_smul_left,inner_smul_right,
      B.orthonormal.inner_eq_zero hij]
    simp [norm_smul, B.orthonormal.norm_eq_one]
  have heq : (⟪L z,T (L z)⟫_ℂ).re = ev i * ‖z 0‖^2 + ev j * ‖z 1‖^2 := by
    rw [he, map_add,map_smul,map_smul,hB,hB]
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      B.orthonormal.inner_eq_zero hij,B.orthonormal.inner_eq_zero hij.symm,
      inner_self_eq_norm_sq_to_K,B.orthonormal.norm_eq_one,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    norm_num
    ring
  rw [heq,hnorm]
  have hz' : 0 < ‖z 0‖^2 + ‖z 1‖^2 := by
    by_contra! hh
    have h : ‖z 0‖^2 + ‖z 1‖^2 = 0 := le_antisymm hh (by positivity)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h
    simp only [sq_eq_zero_iff,norm_eq_zero] at h
    exact hz (funext fun i => by fin_cases i <;> simp [h.1,h.2])
  nlinarith [mul_pos (sub_pos.mpr hj) hz',mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg ‖z 0‖)]

private theorem spectral_diagonal (hB : ∀ i, T (B i) = (ev i : ℂ) • B i) (x : E) :
    (⟪x,T x⟫_ℂ).re = ∑ i, ev i * ‖⟪B i,x⟫_ℂ‖^2 := by
  have he : T x = ∑ i, ⟪B i,x⟫_ℂ • ((ev i : ℂ) • B i) := by
    nth_rw 1 [← B.sum_repr' x]
    simp only [map_sum,map_smul,hB]
  rw [he,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right,inner_smul_right,← inner_conj_symm x (B i),
    mul_left_comm, RCLike.mul_conj]
  change ((ev i : ℂ) * (‖⟪B i,x⟫_ℂ‖ : ℂ)^2).re = _
  simp [← Complex.ofReal_pow]

theorem finite_s_occupation [FiniteDimensional ℂ E] (hT : T.IsSymmetric)
    {τ₀ θ μ : ℝ} (ht : τ₀ ≤ θ) (hm : 0 ≤ μ)
    (hlo : ∀ x : E, τ₀*‖x‖^2 ≤ (⟪x,T x⟫_ℂ).re)
    (hQ : negIndexComplex Q ≤ 1)
    (hR : ∀ x, 4 * Real.pi * Q (R x) = (⟪x,T x⟫_ℂ).re - θ*‖x‖^2)
    {M : ℕ} (f : Fin M → E)
    (hp : ∀ e : E, ‖e‖ = 1 → ∑ m, ‖⟪e,f m⟫_ℂ‖^2 ≤ μ) :
    θ * (∑ m, ‖f m‖^2) + (τ₀ - θ)*μ ≤ ∑ m, (⟪f m,T (f m)⟫_ℂ).re := by
  classical
  generalize hd : Module.finrank ℂ E = d
  cases d with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have he (m) : f m = 0 := Subsingleton.elim ..
    simpa [he] using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hm
  | succ d =>
    let b := (hT.eigenvectorBasis hd).reindex Fin.revPerm.symm
    let l := fun i => hT.eigenvalues hd (Fin.revPerm i)
    have he (i) : T (b i) = (l i : ℂ) • b i := by
      simp only [b,l,OrthonormalBasis.reindex_apply, Equiv.symm_symm,hT.apply_eigenvectorBasis]
      rfl
    have hmono : Monotone l :=
      fun _ _ hij => hT.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
    have h0 : τ₀ ≤ l 0 := by
      have h := hlo (b 0)
      rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one] at h
      simpa using h
    have hx (x : E) :
        θ*‖x‖^2 + (τ₀-θ)*‖⟪b 0,x⟫_ℂ‖^2 ≤ (⟪x,T x⟫_ℂ).re := by
      rw [spectral_diagonal he, ← b.sum_sq_norm_inner_right x,Finset.mul_sum]
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,add_right_comm]
      refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
      · exact (by nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖⟪b 0,x⟫_ℂ‖)] )
      · exact mul_le_mul_of_nonneg_right
          (second_eigen_bound he hQ hR (Fin.succ_ne_zero i).symm (hmono (Fin.zero_le _)))
          (sq_nonneg _)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hx (f m))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (hp (b 0) (b.orthonormal.norm_eq_one _)) (sub_nonpos.mpr ht))).trans h

end Spectral

namespace Occupation

abbrev OneL2 := Lp ℂ 2 (volume : Measure Space)

/-- Smooth even profiles. Their Hilbert norm comes from the unweighted spatial embedding. -/
def profiles : Submodule ℂ (ℝ → ℂ) where
  carrier := {p | ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ Function.Even p}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ => rfl⟩
  add_mem' := by
    rintro p q ⟨hp,hc,he⟩ ⟨hq,hd,hf⟩
    exact ⟨hp.add hq,hc.add hd,fun r => by simp [he r,hf r]⟩
  smul_mem' := by
    rintro a p ⟨hp,hc,he⟩
    exact ⟨hp.const_smul a,hc.comp_left (g := (a • ·)) (smul_zero a),fun r => by simp [he r]⟩

abbrev Profile := ↥profiles

def spatial (p : Profile) (x : Space) := p.val ‖x‖

lemma spatial_mem (p : Profile) : MemLp (spatial p) 2 volume := by
  have h := Angular.radial_regular p.property.1 p.property.2.1 p.property.2.2
  exact h.value.memLp_of_hasCompactSupport h.compact

def embed : Profile →ₗ[ℂ] OneL2 where
  toFun p := (spatial_mem p).toLp (spatial p)
  map_add' p q := MemLp.toLp_add (spatial_mem p) (spatial_mem q)
  map_smul' a p := MemLp.toLp_const_smul a (spatial_mem p)

theorem embed_injective : Function.Injective embed := by
  intro p q he
  have ha : spatial p =ᵐ[volume] spatial q :=
    (spatial_mem p).coeFn_toLp.symm.trans ((show embed p =ᵐ[volume] embed q by rw [he]).trans
      (spatial_mem q).coeFn_toLp)
  have hc (u : Profile) : Continuous (spatial u) := u.property.1.continuous.comp continuous_norm
  have hv := ((hc p).ae_eq_iff_eq (μ := volume) (hc q)).mp ha
  apply Subtype.ext
  funext r
  have h := congrFun hv (EuclideanSpace.single 0 r)
  simp only [spatial,PiLp.norm_single, Real.norm_eq_abs] at h
  rcases le_total 0 r with hr | hr
  · simpa only [abs_of_nonneg hr] using h
  simpa only [abs_of_nonpos hr,p.property.2.2 r,q.property.2.2 r] using h

scoped instance : NormedAddCommGroup Profile :=
  NormedAddCommGroup.induced Profile OneL2 embed embed_injective

scoped instance : InnerProductSpace ℂ Profile :=
  InnerProductSpace.induced embed

theorem profile_mass (p : Profile) : ‖p‖^2 = ∫ x, ‖spatial p x‖^2 :=
  OAI.Coulomb.norm_toLp_sq_complex (spatial_mem p)

def transform {β : ℝ} (hβ : 0 < β) : Profile →ₗ[ℂ] RadialTestComplex where
  toFun p := Angular.rayTest hβ p.val p.property.1 p.property.2.1
  map_add' p q := Subtype.ext (funext fun r => smul_add _ (p.val r) (q.val r))
  map_smul' a p := Subtype.ext (funext fun r => smul_comm _ a (p.val r))

def project {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Profile :=
  ⟨Angular.sphereAvg f,Angular.sphereAvg_smooth hf,Angular.sphereAvg_compact hc,
    Angular.sphereAvg_even f⟩

open scoped ComplexConjugate
variable {S : ℝ → ℝ}

private def densityPair (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) (r : ℝ) : ℂ :=
  (r^2*(β+r^2)/2 : ℝ) • ⟪deriv p.val r,deriv q.val r⟫_ℂ +
  (r^3/2 : ℝ) • (⟪deriv p.val r,q.val r⟫_ℂ + ⟪p.val r,deriv q.val r⟫_ℂ) +
  (r^2*S r-Z*β*r) • ⟪p.val r,q.val r⟫_ℂ

private theorem pair_int (Z β : ℝ) (hS : Continuous S) (p q : Profile) :
    IntegrableOn (densityPair Z β S p q) (Set.Ioi 0) := by
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport
  · have h1 := p.property.1.continuous
    have h2 := q.property.1.continuous
    have h3 := p.property.1.continuous_deriv (by simp)
    have h4 := q.property.1.continuous_deriv (by simp)
    unfold densityPair
    fun_prop
  refine HasCompactSupport.intro (p.property.2.1.isCompact.union
    p.property.2.1.deriv.isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [densityPair,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

private def pairing (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) : ℂ :=
  (4 * Real.pi : ℝ) • ∫ r in Set.Ioi 0, densityPair Z β S p q r

private theorem pairing_conj (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) :
    conj (pairing Z β S p q) = pairing Z β S q p := by
  simp only [pairing,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,
    inner_conj_symm,add_comm]

private theorem pairing_add (Z β : ℝ) (hS : Continuous S) (p q u : Profile) :
    pairing Z β S p (q+u) = pairing Z β S p q + pairing Z β S p u := by
  unfold pairing
  rw [← smul_add,← integral_add (pair_int Z β hS p q) (pair_int Z β hS p u)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_add,Pi.add_apply,deriv_add
    (q.property.1.differentiable (by simp) r) (u.property.1.differentiable (by simp) r),
    inner_add_right,smul_add]
  abel

private theorem pairing_smul (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) (a : ℂ) :
    pairing Z β S p (a • q) = a • pairing Z β S p q := by
  unfold pairing
  rw [smul_comm a,← integral_smul (𝕜 := ℂ) a]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_smul_of_tower,Pi.smul_apply,deriv_const_smul a
    (q.property.1.differentiable (by simp) r),inner_smul_right]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

private theorem pairing_diag (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (p : Profile) : (pairing Z β S p p).re = qBetaScreened Z β S (spatial p) := by
  have he := Angular.radial_identity_profile hβ Z hS 0 p.property.1 p.property.2.1
  rw [zero_mul,sub_zero,Angular.radialForm_eq_rayEnergy hβ Z hS] at he
  unfold spatial
  rw [← he,pairing,Complex.real_smul,Complex.re_ofReal_mul,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm (pair_int Z β hS p p)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h (u v : ℂ) : (⟪u,v⟫_ℂ).re = ⟪u,v⟫_ℝ := (real_inner_eq_re_inner ℂ u v).symm
  simp only [Complex.reCLM_apply,densityPair,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,h,
    real_inner_self_eq_norm_sq,real_inner_comm (deriv p.val r) (p.val r),
    Angular.rayEnergy,Angular.rayKinetic,Nat.cast_zero]
  ring

private theorem riesz_operator (Z β : ℝ) (hS : Continuous S) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (j : W →ₗ[ℂ] Profile)
    [FiniteDimensional ℂ W] :
    ∃ T : W →ₗ[ℂ] W, T.IsSymmetric ∧ ∀ p q : W, ⟪T p,q⟫_ℂ = pairing Z β S (j p) (j q) := by
  classical
  let B (p : W) : W →ₗ[ℂ] ℂ :=
    { toFun := fun q => pairing Z β S (j p) (j q)
      map_add' := fun q u => by simp only [map_add,pairing_add Z β hS]
      map_smul' := fun a q => by simp only [map_smul, RingHom.id_apply,pairing_smul] }
  let functional (p : W) : StrongDual ℂ W := by exact (B p).toContinuousLinearMap
  let A (p : W) := (InnerProductSpace.toDual ℂ W).symm (functional p)
  have hA (p q : W) : ⟪A p,q⟫_ℂ = pairing Z β S (j p) (j q) :=
    by unfold A; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hB (p q : W) : ⟪p,A q⟫_ℂ = pairing Z β S (j p) (j q) := by
    rw [← inner_conj_symm, hA, pairing_conj]
  let T : W →ₗ[ℂ] W :=
    { toFun := A
      map_add' := fun q u => ext_inner_left ℂ fun p => by
        simp only [inner_add_right,hB,map_add]
        exact pairing_add Z β hS (j p) (j q) (j u)
      map_smul' := fun a q => ext_inner_left ℂ fun p => by
        simp only [RingHom.id_apply,inner_smul_right,hB,map_smul]
        exact pairing_smul Z β S (j p) (j q) a }
  exact ⟨T,fun p q => (hA p q).trans (hB p q).symm,hA⟩

theorem radial_occupation {Z β τ₀ θ μ : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (hm : 0 ≤ μ)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    {M : ℕ} (v : Fin M → Profile)
    (hp : ∀ e : Profile, ‖e‖ = 1 → ∑ m, ‖⟪e,v m⟫_ℂ‖^2 ≤ μ) :
    θ * (∑ m, ‖v m‖^2) + (τ₀ - θ)*μ ≤ ∑ m, qBetaScreened Z β S (spatial (v m)) := by
  let W := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let g (i : Fin M) : W := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  obtain ⟨T,hT,hB⟩ := riesz_operator Z β hS W.subtype
  have he (x : W) : (⟪x,T x⟫_ℂ).re = qBetaScreened Z β S (spatial x.val) := by
    rw [← hT x x,hB,pairing_diag Z hβ hS]
    rfl
  let R := (transform hβ).comp W.subtype
  have hR (τ) (x : W) : 4*Real.pi*radialFormComplex Z β S 0 τ (R x) =
      (⟪x,T x⟫_ℂ).re - τ*‖x‖^2 := by
    rw [he]
    change _ = _ - τ*‖x.val‖^2
    rw [profile_mass]
    exact Angular.radial_identity_profile hβ Z hS τ x.val.property.1 x.val.property.2.1
  have hl (x : W) : τ₀*‖x‖^2 ≤ (⟪x,T x⟫_ℂ).re := by
    rw [← sub_nonneg, ← hR]
    exact mul_nonneg (by positivity) (hlo _)
  have h := finite_s_occupation hT ht hm hl hQ (hR θ) g (fun e hn => hp e.val hn)
  simp only [he] at h
  exact h

section Tensor
open OAI.Coulomb (CompleteOrbitals inner_toLp_complex norm_toLp_sq_complex integrable_star_mul)
open Set

abbrev Site := Fin 2 × Space
abbrev siteMeasure : Measure Site := Measure.count.prod volume
abbrev Sites (n : ℕ) := Fin n → Site
abbrev sitesMeasure (n : ℕ) : Measure (Sites n) := Measure.pi fun _ => siteMeasure
abbrev SiteL2 := Lp ℂ 2 siteMeasure
abbrev TailL2 (n : ℕ) := Lp ℂ 2 (sitesMeasure n)

def splitSite (n : ℕ) : Sites n ≃ᵐ Spins n × Configuration n :=
  MeasurableEquiv.arrowProdEquivProdArrow (Fin 2) Space (Fin n)

theorem splitSite_mp (n : ℕ) :
    MeasurePreserving (splitSite n) (sitesMeasure n) (Measure.count.prod volume) := by
  have he : (Measure.pi fun _ : Fin n => (Measure.count : Measure (Fin 2))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro s
    simp [Measure.pi_singleton]
  rw [← he]
  exact measurePreserving_arrowProdEquivProdArrow (Fin 2) Space (Fin n)
    (fun _ => Measure.count) (fun _ => volume)

def splitParticle (i : Fin (n+1)) : Sites (n+1) ≃ᵐ Site × Sites n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Site) i

theorem splitParticle_mp (i : Fin (n+1)) :
    MeasurePreserving (splitParticle i) (sitesMeasure (n+1)) (siteMeasure.prod (sitesMeasure n)) :=
  measurePreserving_piFinSuccAbove (fun _ => siteMeasure) i

private theorem site_fiber {f : Site → ℂ} (hf : MemLp f 2 siteMeasure) (s : Fin 2) :
    MemLp (fun x => f (s,x)) 2 volume :=
  Measure.ae_count_iff.mp (OAI.Coulomb.memLp_fiber_ae hf) s

private theorem site_pair {f g : Site → ℂ} (hf : MemLp f 2 siteMeasure)
    (hg : MemLp g 2 siteMeasure) :
    (∑ s, ∫ x, star (f (s,x)) * g (s,x)) = ∫ z, star (f z) * g z ∂siteMeasure := by
  rw [integral_prod _ (integrable_star_mul hf hg),integral_count]

private theorem joint_basis {η : Site → ℂ} (hη : MemLp η 2 siteMeasure)
    (hn : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1) :
    ∃ (w : Set SiteL2) (B : HilbertBasis w ℂ SiteL2) (a : w),
      Countable w ∧ B a = hη.toLp η := by
  let e := hη.toLp η
  have he : ‖e‖ = 1 := by
    have h : ‖e‖^2 = 1 := (norm_toLp_sq_complex hη).trans hn
    nlinarith [norm_nonneg e]
  have ho : Orthonormal ℂ (Subtype.val : ({e} : Set SiteL2) → SiteL2) := by
    constructor
    · intro i
      rw [show i.val = e from i.property, he]
    · intro i j hij
      exact (hij (Subtype.ext ((show i.val = e from i.property).trans
        (show j.val = e from j.property).symm))).elim
  obtain ⟨w,b,hw,hb⟩ := ho.exists_hilbertBasis_extension
  refine ⟨w,b,⟨e,hw (Set.mem_singleton _)⟩,?_, by rw [hb]⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact OAI.Coulomb.orthonormal_subtype_countable (hb ▸ b.orthonormal)

theorem parseval {X ι : Type} [MeasurableSpace X] {μ : Measure X}
    (B : HilbertBasis ι ℂ (Lp ℂ 2 μ)) {g : X → ℂ} (hg : MemLp g 2 μ) :
    HasSum (fun i => ‖∫ x, star (B i x) * g x ∂μ‖^2) (∫ x, ‖g x‖^2 ∂μ) := by
  let u := hg.toLp g
  have h := (B.hasSum_inner_mul_inner u u).mapL Complex.reCLM
  have he (i) : (∫ x, star (B i x) * g x ∂μ) = ⟪B i,u⟫_ℂ := by
    simpa only [Lp.toLp_coeFn,u] using (inner_toLp_complex (Lp.memLp (B i)) hg).symm
  have h' (i) : (⟪u,B i⟫_ℂ * ⟪B i,u⟫_ℂ).re = ‖⟪B i,u⟫_ℂ‖^2 := by
    rw [← inner_conj_symm u (B i),mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [← norm_toLp_sq_complex hg]
  simp only [he]
  simpa only [Function.comp_def,Complex.reCLM_apply,h',inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re,u] using h

variable {ι : Type} [Countable ι]
def tensorFn (B : HilbertBasis ι ℂ SiteL2) (b : Fin n → ι) (y : Sites n) : ℂ :=
  ∏ i, B (b i) (y i)

omit [Countable ι] in
lemma tensor_mem (B : HilbertBasis ι ℂ SiteL2) (b : Fin n → ι) :
    MemLp (tensorFn B b) 2 (sitesMeasure n) :=
  OAI.Coulomb.scalarTensor_memLp (fun i => B i) (fun i => Lp.memLp (B i)) b

lemma tensor_complete (B : HilbertBasis ι ℂ SiteL2) (n : ℕ) :
    CompleteOrbitals (sitesMeasure n) (tensorFn B) :=
  OAI.Coulomb.completeOrbitals_finPi (fun i => B i) (fun i => Lp.memLp (B i))
    (OAI.Coulomb.HilbertBasis_completeOrbitals B) n

theorem tensor_parseval (B : HilbertBasis ι ℂ SiteL2)
    {g : Sites n → ℂ} (hg : MemLp g 2 (sitesMeasure n)) :
    (∑' b, ‖∫ x, star (tensorFn B b x) * g x ∂sitesMeasure n‖^2) =
      ∫ x, ‖g x‖^2 ∂sitesMeasure n := by
  classical
  let T := fun b : Fin n → ι => (tensor_mem B b).toLp _
  have ho : Orthonormal ℂ T := by
    rw [orthonormal_iff_ite]
    intro b c
    unfold T
    rw [inner_toLp_complex]
    have he (j k : ι) : (∫ z, star (B j z) * B k z ∂siteMeasure) =
        if j = k then (1:ℂ) else 0 := by
      simpa only [Lp.toLp_coeFn,orthonormal_iff_ite.mp B.orthonormal] using
        (inner_toLp_complex (Lp.memLp (B j)) (Lp.memLp (B k))).symm
    simp only [tensorFn,star_prod,← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod (fun i z => star (B (b i) z) * B (c i) z)]
    simp_rw [he]
    by_cases h : b = c
    · subst c; simp
    rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hc : (Submodule.span ℂ (Set.range T))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    apply tensor_complete B n _ (Lp.memLp u)
    intro b
    have h := (Submodule.mem_orthogonal _ _).mp hu (T b)
      (Submodule.subset_span (Set.mem_range_self b))
    simpa only [T, Lp.toLp_coeFn,h] using (inner_toLp_complex (tensor_mem B b) (Lp.memLp u)).symm
  have h := (parseval (HilbertBasis.mkOfOrthogonalEqBot ho hc) hg).tsum_eq
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot] at h
  refine Eq.trans (tsum_congr fun b => ?_) h
  have he := (tensor_mem B b).coeFn_toLp
  rw [show (∫ x, star (tensorFn B b x) * g x ∂sitesMeasure n) =
      ∫ x, star (T b x) * g x ∂sitesMeasure n from integral_congr_ae
        (he.mono fun _ hx => by simp only [T,hx])]

def joint {N : ℕ} {E : Type} (v : Spins N → Configuration N → E) (z : Sites N) :=
  v (fun i => (z i).1) (fun i => (z i).2)

private lemma joint_mem {f : Spins N → Configuration N → ℂ} (h : ∀ s, MemLp (f s) 2)
    (hc : ∀ s, Continuous (f s)) : MemLp (joint f) 2 (sitesMeasure N) := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_right fun s => (hc s).measurable
  have hL : MemLp (Function.uncurry f) 2 (Measure.count.prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
    exact ⟨Measure.ae_count_iff.mpr fun s => (h s).norm.integrable_sq,
      integrable_count_iff.mpr Summable.of_finite⟩
  exact hL.comp_measurePreserving (splitSite_mp N)

theorem site_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Sites N → E} (hg : Integrable g (sitesMeasure N)) :
    (∫ z, g z ∂sitesMeasure N) =
      ∑ s : Spins N, ∫ x : Configuration N, g (fun i => (s i,x i)) := by
  rw [← (splitSite_mp N).symm.integral_comp' g,
    integral_prod (fun z => g ((splitSite N).symm z)) ((splitSite_mp N).symm.integrable_comp_of_integrable hg), integral_count]
  rfl

def chopped (i : Fin (n+1)) (v : FormVector (n+1)) (p : Site × Sites n) :=
  joint v.value ((splitParticle i).symm p)

def slice (i : Fin (n+1)) (v : FormVector (n+1)) (e : TailL2 n) : Site → ℂ :=
  OAI.Coulomb.fiberContract (μ := sitesMeasure n) e (chopped i v)

private lemma chopped_mem {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1)) :
    MemLp (chopped i u) 2 (siteMeasure.prod (sitesMeasure n)) :=
  (joint_mem hu.1 hc).comp_measurePreserving (splitParticle_mp i).symm

omit [Countable ι] in
private lemma orbital_eq {u : FormVector N} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (B : HilbertBasis ι ℂ SiteL2) (b : Fin N → ι) :
    OAI.Coulomb.orbitalCoefficient (fermionH1 hu) (fun j x σ => B j (σ,x)) b =
      ∫ z, star (tensorFn B b z) * joint u.value z ∂sitesMeasure N := by
  rw [site_integral (integrable_star_mul (tensor_mem B b) (joint_mem hu.1 hc))]
  unfold OAI.Coulomb.orbitalCoefficient
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (OAI.NeutralAtom.flattenConfiguration_measurePreserving N).integral_comp']
  rfl

private lemma contract_comm {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    {f : B × A → ℂ} (hf : MemLp f 2 (ν.prod μ))
    {u : B → ℂ} (hu : MemLp u 2 ν) {v : A → ℂ} (hv : MemLp v 2 μ) :
    (∫ b, star (u b)*OAI.Coulomb.fiberContract (μ := μ) v f b ∂ν) =
      ∫ a, star (v a)*OAI.Coulomb.fiberContract (μ := ν) u (f ∘ Prod.swap) a ∂μ := by
  rw [← OAI.Coulomb.integral_tensorPair hu hv hf,
    ← OAI.Coulomb.integral_tensorPair hv hu (hf.comp_measurePreserving Measure.measurePreserving_swap),
    ← Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp [mul_comm])

private lemma contraction_pauli {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1)) (B : HilbertBasis ι ℂ SiteL2) (a : ι) :
    ((n+1 : ℕ) : ℝ) * (∫ y, ‖OAI.Coulomb.fiberContract (μ := siteMeasure)
      (B a) (chopped i u ∘ Prod.swap) y‖^2 ∂sitesMeasure n) ≤ formMass u := by
  classical
  let V := fun j x σ => B j (σ,x)
  have hv (j σ) : MemLp (fun x => V j x σ) 2 volume := site_fiber (Lp.memLp (B j)) σ
  have ho (j k) : (∑ σ, ∫ x, star (V j x σ) * V k x σ) =
      if j = k then (1:ℂ) else 0 := by
    rw [site_pair (Lp.memLp (B j)) (Lp.memLp (B k))]
    simpa only [Lp.toLp_coeFn,orthonormal_iff_ite.mp B.orthonormal] using
      (inner_toLp_complex (Lp.memLp (B j)) (Lp.memLp (B k))).symm
  have hp := (OAI.Coulomb.orbitalCoefficient_pauli (fermionH1 hu) (fermionH1_antisymmetric hu)
    V hv ho a i).trans_eq (fermionH1_mass hu)
  let j (b : Fin n → ι) := i.insertNth (α := fun _ => ι) a b
  have hj : Function.Injective j := by
    intro b c h
    funext k
    simpa only [j,Fin.insertNth_apply_succAbove] using congrFun h (i.succAbove k)
  let W := fun b => if b i = a then ‖OAI.Coulomb.orbitalCoefficient (fermionH1 hu) V b‖^2
    else (0 : ℝ)
  have hsub : Function.support W ⊆ Set.range j := by
    intro b hb
    have he : b i = a := of_not_not fun h => hb (ite_eq_right h)
    refine ⟨fun k => b (i.succAbove k),?_⟩
    funext k
    refine Fin.succAboveCases i ?_ (fun t => ?_) k
    · simp [j, he]
    · simp [j]
  have hm := chopped_mem hu hc i
  have ht := OAI.Coulomb.fiberContract_memLp (Lp.memLp (B a))
    (hm.comp_measurePreserving Measure.measurePreserving_swap)
  refine le_trans (le_of_eq ?_) hp
  congr 1
  rw [← tensor_parseval B ht,← hj.tsum_eq hsub]
  refine tsum_congr fun b => ?_
  unfold W
  rw [show j b i = a by simp [j], ite_eq_left rfl]
  unfold V
  rw [orbital_eq hu hc,← (splitParticle_mp i).symm.integral_comp',
    ← contract_comm hm (Lp.memLp (B a)) (tensor_mem B b),
    ← OAI.Coulomb.integral_tensorPair (Lp.memLp (B a)) (tensor_mem B b) hm]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [tensorFn,Fin.prod_univ_succAbove _ i,j,splitParticle,
    MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,chopped]

omit [Countable ι] in
theorem finite_slice_pauli {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι)
    {η : Site → ℂ} (hη : MemLp η 2 siteMeasure) (hn : (∫ z, ‖η z‖^2 ∂siteMeasure) = 1) :
    ∑ m ∈ s, ‖∫ z, star (η z) * slice i u (e m) z ∂siteMeasure‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  obtain ⟨w,B,a,hw,ha⟩ := joint_basis hη hn
  have hm := chopped_mem hu hc i
  let g := OAI.Coulomb.fiberContract (μ := siteMeasure) (B a) (chopped i u ∘ Prod.swap)
  have hg : MemLp g 2 (sitesMeasure n) := OAI.Coulomb.fiberContract_memLp (Lp.memLp (B a))
    (hm.comp_measurePreserving Measure.measurePreserving_swap)
  have H (m) : (∫ z, star (η z) * slice i u (e m) z ∂siteMeasure) =
      ⟪e m,hg.toLp g⟫_ℂ := by
    have hae : B a =ᵐ[siteMeasure] η := by rw [ha]; exact hη.coeFn_toLp
    have hh := contract_comm hm (Lp.memLp (B a)) (Lp.memLp (e m))
    refine Eq.trans (integral_congr_ae ?_) (hh.trans ?_)
    · exact hae.mono fun _ h => by simp only [slice,h]
    · simpa only [Lp.toLp_coeFn,g] using (inner_toLp_complex (Lp.memLp (e m)) hg).symm
  simp_rw [H]
  refine (he.sum_inner_products_le (hg.toLp g)).trans ?_
  rw [norm_toLp_sq_complex,le_div_iff₀ (by positivity),mul_comm]
  exact contraction_pauli hu hc i B a

private def oneSpin (p : Profile) (σ : Fin 2) (z : Site) : ℂ :=
  if z.1 = σ then spatial p z.2 else 0

private lemma spin_mem (p : Profile) (σ : Fin 2) : MemLp (oneSpin p σ) 2 siteMeasure := by
  have hv : Continuous (spatial p) := p.property.1.continuous.comp continuous_norm
  have hc (s : Fin 2) : Continuous (fun x => oneSpin p σ (s,x)) := by
    by_cases h : s = σ <;> simp [oneSpin,h,hv,continuous_const]
  have hm : Measurable (oneSpin p σ) := measurable_from_prod_countable_right fun s =>
    (hc s).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
  refine ⟨Measure.ae_count_iff.mpr fun s => ?_,integrable_count_iff.mpr Summable.of_finite⟩
  by_cases h : s = σ
  · simpa only [oneSpin, h,ite_true,Pi.pow_apply] using (spatial_mem p).norm.integrable_sq
  simp [oneSpin,h]

private lemma spin_norm (p : Profile) (σ : Fin 2) :
    (∫ z, ‖oneSpin p σ z‖^2 ∂siteMeasure) = ‖p‖^2 := by
  rw [integral_prod _ (spin_mem p σ).norm.integrable_sq,integral_count,profile_mass,
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

theorem project_pair (p : Profile) {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ⟪p,project hf hc⟫_ℂ = ∫ x, star (spatial p x) * f x := by
  have h := Angular.ang_regular hf hc
  have ha := integrable_star_mul (spatial_mem p) (h.value.memLp_of_hasCompactSupport h.compact)
  have hz : (∫ x, star (spatial p x) * Angular.angPart f x) = 0 := by
    rw [Angular.polar_integral ha]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have he : (∫ z in Angular.angles, star (spatial p (r • Angular.omegaVec z)) *
        Angular.angPart f (r • Angular.omegaVec z)) =
        star (p.val r) * ∫ z in Angular.angles, Angular.angPart f (r • Angular.omegaVec z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz => ?_
      have hw : ‖Angular.omegaVec z‖ = 1 := Angular.unitVec_norm hz.1 _
      simp [spatial,norm_smul,hw,abs_of_pos (show 0 < r from hr)]
    rw [he,Angular.angular_zero hf.continuous hr,mul_zero,smul_zero]
  change ⟪embed p,embed (project hf hc)⟫_ℂ = _
  have hP := spatial_mem (project hf hc)
  refine (inner_toLp_complex (spatial_mem p) hP).trans ?_
  rw [← add_zero (∫ x, star (spatial p x) * spatial (project hf hc) x),← hz,← integral_add (integrable_star_mul (spatial_mem p) hP) ha]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change star (spatial p x)*Angular.radialPart f x +
    star (spatial p x)*(f x - Angular.radialPart f x) = _
  ring

omit [Countable ι] in
theorem spin_bound {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) (σ : Fin 2)
    (p : Profile) (hp : ‖p‖ = 1) :
    ∑ m ∈ s, ‖∫ x, star (spatial p x) * slice i u (e m) (σ,x)‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  refine le_trans (le_of_eq ?_) (finite_slice_pauli hu hc i he s (spin_mem p σ)
    (by rw [spin_norm,hp,one_pow]))
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold slice
  rw [← site_pair (spin_mem p σ)
    (OAI.Coulomb.fiberContract_memLp (Lp.memLp (e m)) (chopped_mem hu hc i)),
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

end Tensor

section Slices

def insertSpace (i : Fin (n+1)) : (Space × Configuration n) ≃L[ℝ] Configuration (n+1) :=
  LinearEquiv.toContinuousLinearEquiv
    { (Fin.insertNthEquiv (fun _ => Space) i) with
      map_add' := fun x y => i.insertNth_add (α := fun _ => Space) x.1 y.1 x.2 y.2
      map_smul' := by
        intro a x
        funext j
        refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
          simp [Fin.insertNthEquiv_apply] }

def insertSpin (i : Fin (n+1)) (σ : Fin 2) (s : Spins n) : Spins (n+1) :=
  i.insertNth (α := fun _ => Fin 2) σ s

lemma insertSpace_dir (i : Fin (n+1)) (a : Fin 3) :
    insertSpace i (spaceDirections a,0) = direction i a := by
  funext j
  change i.insertNth (α := fun _ => Space) (spaceDirections a) 0 j = _
  refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
    simp [direction,spaceDirections,Fin.succAbove_ne]

def fragment (i : Fin (n+1)) (v : Spins (n+1) → Configuration (n+1) → ℂ)
    (σ : Fin 2) (s : Spins n) : Space × Configuration n → ℂ :=
  v (insertSpin i σ s) ∘ insertSpace i

private theorem joint_fragment (i : Fin (n+1))
    (v : Spins (n+1) → Configuration (n+1) → ℂ) (σ : Fin 2) (x : Space)
    (y : Sites n) :
    joint v ((splitParticle i).symm ((σ,x),y)) =
      joint (fun s y => fragment i v σ s (x,y)) y := by
  unfold joint fragment Function.comp
  congr 1
  · funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,insertSpin,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
  · funext j
    change _ = i.insertNth (α := fun _ => Space) x (fun k => (y k).2) j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]

def tailComponent (e : TailL2 n) (s : Spins n) (x : Configuration n) :=
  e (fun i => (s i,x i))

private theorem tail_mem (e : TailL2 n) (s : Spins n) : MemLp (tailComponent e s) 2 :=
  Measure.ae_count_iff.mp (OAI.Coulomb.memLp_fiber_ae
    ((Lp.memLp e).comp_measurePreserving (splitSite_mp n).symm)) s

section Weighted
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)]
  {w : Y → ℂ} {F : Space × Y → ℂ}

def partialIntegral (w : Y → ℂ) (F : Space × Y → ℂ) (x : Space) :=
  ∫ y, star (w y) * F (x,y)

private theorem partialIntegral_regular (hw : MemLp w 2)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (partialIntegral w F) ∧ HasCompactSupport (partialIntegral w F) ∧
    ∀ x u, fderiv ℝ (partialIntegral w F) x u =
      ∫ y, star (w y) * fderiv ℝ F (x,y) (u,0) := by
  let K := Prod.snd '' (tsupport F ∪ tsupport (fderiv ℝ F))
  have hk : IsCompact K := (hc.isCompact.union (hc.fderiv ℝ).isCompact).image continuous_snd
  have hW : IntegrableOn (fun y => star (w y)) K :=
    (hw.star.locallyIntegrable (by norm_num)).integrableOn_isCompact hk
  have he : partialIntegral w F = fun x => ∫ y in K, star (w y) • F (x,id y) := by
    funext x
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro y hy
    have hz : (x,y) ∉ tsupport F := fun h => hy ⟨(x,y),Or.inl h,rfl⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨he.symm ▸ Angular.smooth_integral hk hW continuous_id hf, ?_, ?_⟩
  · refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) ?_
    intro x hx
    apply integral_eq_zero_of_ae
    filter_upwards with y
    have hz : (x,y) ∉ tsupport F := fun h => hx ⟨(x,y),h,rfl⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  intro x u
  have hd : Continuous (fun y => Angular.firstPartial F (x,id y)) :=
    ((hf.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ Space Y))).comp (continuous_const.prodMk continuous_id)
  rw [he,(Angular.integral_partial hk hW continuous_id hf x).fderiv,
    ContinuousLinearMap.integral_apply (hW.smul_continuousOn hd.continuousOn hk)]
  change (∫ y in K, star (w y) * (fderiv ℝ F (x,y) (u,0))) = _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : (x,y) ∉ tsupport (fderiv ℝ F) := fun h => hy ⟨(x,y),Or.inr h,rfl⟩
  simp [image_eq_zero_of_notMem_tsupport hz]

end Weighted

variable {u : FormVector (n+1)}
structure SmoothState (u : FormVector (n+1)) : Prop where
  sobolev : SobolevFermion u
  smooth : ∀ s, ContDiff ℝ ∞ (u.value s)
  compact : ∀ s, HasCompactSupport (u.value s)
  deriv : ∀ s i a x, fderiv ℝ (u.value s) x (direction i a) = u.gradient s i a x

lemma SmoothState.grad_smooth (h : SmoothState u) (i : Fin (n+1)) (a : Fin 3) (s) :
    ContDiff ℝ ∞ (u.gradient s i a) := by
  simp_rw [show u.gradient s i a = _ from (funext (h.deriv s i a)).symm]
  exact (contDiff_infty_iff_fderiv.mp (h.smooth s)).2.clm_apply contDiff_const

lemma SmoothState.grad_compact (h : SmoothState u) (i : Fin (n+1)) (a : Fin 3) (s) :
    HasCompactSupport (u.gradient s i a) := by
  rw [← funext (h.deriv s i a)]
  exact ((h.compact s).fderiv ℝ).comp_left
    (g := fun L : Configuration (n+1) →L[ℝ] ℂ => L (direction i a)) rfl

private lemma fragment_regular (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (s : Spins n) :
    ContDiff ℝ ∞ (fragment i v σ s) ∧ HasCompactSupport (fragment i v σ s) :=
  ⟨(hv _).comp (insertSpace i).contDiff,(hc _).comp_homeomorph (insertSpace i).toHomeomorph⟩

private lemma row_mem (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (x : Space) :
    MemLp (fun y => joint v ((splitParticle i).symm ((σ,x),y))) 2 (sitesMeasure n) := by
  simp_rw [joint_fragment]
  have H (s : Spins n) : Continuous (fun y => fragment i v σ s (x,y)) :=
    (fragment_regular i hv hc σ s).1.continuous.comp (continuous_const.prodMk continuous_id)
  refine joint_mem (fun s => (H s).memLp_of_hasCompactSupport ?_) H
  refine HasCompactSupport.intro ((fragment_regular i hv hc σ s).2.isCompact.image continuous_snd) ?_
  exact fun y hy => image_eq_zero_of_notMem_tsupport fun hm => hy ⟨(x,y),hm,rfl⟩

def sliceFn (i : Fin (n+1)) (v : Spins (n+1) → Configuration (n+1) → ℂ)
    (e : TailL2 n) (σ : Fin 2) (x : Space) : ℂ :=
  ∫ y, star (e y) * joint v ((splitParticle i).symm ((σ,x),y)) ∂sitesMeasure n

private lemma slice_sum (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (e : TailL2 n) (σ : Fin 2) :
    sliceFn i v e σ =
      fun x => ∑ s, partialIntegral (tailComponent e s) (fragment i v σ s) x := by
  funext x
  unfold sliceFn
  rw [site_integral (OAI.Coulomb.integrable_star_mul (Lp.memLp e) (row_mem i hv hc σ x))]
  simp_rw [joint_fragment]
  rfl

theorem SmoothState.slice_regular (h : SmoothState u) (i : Fin (n+1))
    (e : TailL2 n) (σ : Fin 2) :
    ContDiff ℝ ∞ (sliceFn i u.value e σ) ∧ HasCompactSupport (sliceFn i u.value e σ) ∧
    ∀ x a, lineDeriv ℝ (sliceFn i u.value e σ) x (spaceDirections a) =
      sliceFn i (fun s => u.gradient s i a) e σ x := by
  let P := fun s => partialIntegral (tailComponent e s) (fragment i u.value σ s)
  have H (s) := partialIntegral_regular (tail_mem e s)
    (fragment_regular i h.smooth h.compact σ s).1 (fragment_regular i h.smooth h.compact σ s).2
  rw [slice_sum i h.smooth h.compact]
  have hs : ContDiff ℝ ∞ (fun x => ∑ s, P s x) := ContDiff.sum (fun s _ => (H s).1)
  refine ⟨hs,?_,?_⟩
  · refine HasCompactSupport.intro (isCompact_iUnion (fun s => (H s).2.1.isCompact)) ?_
    intro x hx
    exact Finset.sum_eq_zero fun s _ => image_eq_zero_of_notMem_tsupport
      (fun hm => hx (Set.mem_iUnion.mpr ⟨s,hm⟩))
  intro x a
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (A := P) (fun s _ =>
    ((H s).1.differentiable (by simp) x).hasFDerivAt)
  change lineDeriv ℝ (fun t => ∑ s, P s t) x (spaceDirections a) = _
  rw [(hd.hasLineDerivAt _).lineDeriv,sum_apply,
    slice_sum i (h.grad_smooth i a) (h.grad_compact i a)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(H s).2.2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  unfold fragment
  dsimp only
  rw [fderiv_comp _ ((h.smooth _).differentiable (by simp) _) (insertSpace i).differentiableAt,
    (insertSpace i).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    insertSpace_dir,h.deriv]
  rfl

variable {ι : Type}
theorem finite_spin_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) :
    θ * (∑ m ∈ s, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      (τ₀-θ)*(formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ s, qBetaScreened Z β S (sliceFn i u.value (e m) σ) := by
  classical
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  let v := fun m => project (H m).1 (H m).2.1
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  let ρ := (Fintype.equivFin s).symm
  have sum (g : ι → ℝ) : (∑ m, g (ρ m).val) = ∑ m ∈ s, g m := by
    rw [Finset.sum_subtype s (p := fun m => m ∈ s) (fun _ => Iff.rfl)]
    exact Equiv.sum_comp ρ (fun k => g k.val)
  have hp (p : Profile) (hn : ‖p‖ = 1) :
      ∑ m, ‖⟪p,v (ρ m).val⟫_ℂ‖^2 ≤ μ := by
    rw [sum (fun j => ‖⟪p,v j⟫_ℂ‖^2)]
    simp only [v,project_pair]
    exact spin_bound h.sobolev (fun t => (h.smooth t).continuous) i he s σ p hn
  have hR := radial_occupation hβ hS ht
    (show 0 ≤ μ from div_nonneg (formMass_nonneg u) (by positivity))
    hlo hQ (fun m => v (ρ m).val) hp
  rw [sum (fun j => ‖v j‖^2),sum (fun j => qBetaScreened Z β S (spatial (v j)))] at hR
  have hA (m) : θ * (∫ x, ‖f m x‖^2) + qBetaScreened Z β S (spatial (v m)) ≤
      qBetaScreened Z β S (f m) + θ * ‖v m‖^2 := by
    have h1 := Angular.angular_lower hβ hS h₁ (H m).1 (H m).2.1
    have h2 := (mul_le_mul_of_nonneg_right htP
      (integral_nonneg (fun x => sq_nonneg ‖Angular.angPart (f m) x‖))).trans h1
    rw [profile_mass]
    change θ * (∫ x, ‖f m x‖^2) + qBetaScreened Z β S (Angular.radialPart (f m)) ≤
      qBetaScreened Z β S (f m) + θ * ∫ x, ‖Angular.radialPart (f m) x‖^2
    unfold f at h2 ⊢
    rw [Angular.mass_orthogonal (H m).1 (H m).2.1,
      Angular.qBetaScreened_orthogonal Z β hS (H m).1 (H m).2.1]
    linarith
  have h' := Finset.sum_le_sum (s := s) fun m _ => hA m
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h'
  change θ * (∑ m ∈ s, ∫ x, ‖f m x‖^2) + (τ₀-θ)*μ ≤ ∑ m ∈ s, qBetaScreened Z β S (f m)
  linarith

variable [Countable ι]

/-- Integrate one nonnegative Parseval identity at a time. -/
private theorem weighted_parseval
    (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n))
    {g : Spins (n+1) → Configuration (n+1) → ℂ}
    (hg : ∀ s, Continuous (g s)) (hc : ∀ s, HasCompactSupport (g s))
    {w : Space → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hi : ∀ s, Integrable fun x => w (x i) * ‖g s x‖^2) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i g (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i g (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖g s x‖^2) := by
  let F := fun p : Site × Sites n => joint g ((splitParticle i).symm p)
  let U := fun z : Sites (n+1) => w (z i).2 * ‖joint g z‖^2
  let V := fun p : Site × Sites n => w p.1.2 * ‖F p‖^2
  have hL : MemLp F 2 (siteMeasure.prod (sitesMeasure n)) :=
    (joint_mem (fun s => (hg s).memLp_of_hasCompactSupport (hc s)) hg).comp_measurePreserving
      (splitParticle_mp i).symm
  have hU : Integrable U (sitesMeasure (n+1)) := by
    let G := fun p : Spins (n+1) × Configuration (n+1) => w (p.2 i) * ‖g p.1 p.2‖^2
    have hG : Measurable G := measurable_from_prod_countable_right
      (fun s => (hw.comp (measurable_pi_apply i)).mul ((hg s).measurable.norm.pow_const 2))
    have ht : Integrable G (Measure.count.prod volume) :=
      (integrable_prod_iff hG.aestronglyMeasurable).mpr
        ⟨Measure.ae_count_iff.mpr hi,integrable_count_iff.mpr Summable.of_finite⟩
    exact (splitSite_mp _).integrable_comp_of_integrable ht
  have he : V = U ∘ (splitParticle i).symm := by
    funext p
    have he : (splitParticle i).symm p i = p.1 := by
      simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
    simp only [Function.comp_apply,V,U,F,he]
  have hV : Integrable V (siteMeasure.prod (sitesMeasure n)) :=
    he.symm ▸ (splitParticle_mp i).symm.integrable_comp_of_integrable hU
  let b := fun (m : ι) (z : Site) => w z.2 * ‖sliceFn i g (B m) z.1 z.2‖^2
  let v := fun z : Site => ∫ y, V (z,y) ∂sitesMeasure n
  have hm (m) : AEStronglyMeasurable (b m) siteMeasure :=
    (hw.comp measurable_snd).aestronglyMeasurable.mul
      ((OAI.Coulomb.fiberContract_memLp (Lp.memLp (B m)) hL).aestronglyMeasurable.norm.pow 2)
  have hb (m) (z) : 0 ≤ b m z := mul_nonneg (hn _) (sq_nonneg _)
  have hs : ∀ᵐ z ∂siteMeasure, HasSum (fun m => b m z) (v z) := by
    filter_upwards [OAI.Coulomb.memLp_fiber_ae hL] with z hz
    unfold v V
    dsimp only
    rw [integral_const_mul]
    exact (parseval B hz).mul_left _
  have hi' (m) : Integrable (b m) siteMeasure :=
    hV.integral_prod_left.mono_nonneg (hm m) (Eventually.of_forall (hb m))
      (hs.mono fun z h => le_hasSum h m (fun j _ => hb j z))
  refine ⟨fun m σ => Measure.ae_count_iff.mp (hi' m).prod_right_ae σ,?_⟩
  have ht := Angular.integral_nonneg_series hm
    (fun m => Eventually.of_forall (hb m)) hV.integral_prod_left hs
  rw [← integral_prod _ hV,he] at ht
  have hv : (∫ z, (U ∘ (splitParticle i).symm) z ∂siteMeasure.prod (sitesMeasure n)) =
      ∑ s, ∫ x, w (x i) * ‖g s x‖^2 :=
    ((splitParticle_mp i).symm.integral_comp' U).trans (site_integral hU)
  rw [hv] at ht
  exact ht.congr_fun fun m => by
    rw [integral_prod _ (hi' m),integral_count]

private lemma weighted_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) :
    Integrable (fun x => w x * ‖f x‖^2) := by
  refine (hw.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact ?_)
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem value_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n))
    {w : Space → ℝ} (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) :
    (∀ m σ, Integrable (fun x => w x * ‖sliceFn i u.value (B m) σ x‖^2)) ∧
      HasSum (fun m => ∑ σ, ∫ x, w x * ‖sliceFn i u.value (B m) σ x‖^2)
        (∑ s, ∫ x, w (x i) * ‖u.value s x‖^2) :=
  weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact hw.measurable hn
    (fun s => weighted_integrable (h.smooth s).continuous (h.compact s)
      (hw.comp (continuous_apply i)))

private theorem mass_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2) (formMass u) := by
  simpa only [one_mul,formMass] using (value_series h i B (w := fun _ => 1)
    continuous_const (fun _ => zero_le_one)).2

private theorem nuclear_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) :
    HasSum (fun m => ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2 / ‖x‖)
      (∑ s, ∫ x, ‖u.value s x‖^2 / ‖x i‖) := by
  have hi (s) : Integrable fun x => ‖x i‖⁻¹ * ‖u.value s x‖^2 := by
    simpa only [div_eq_mul_inv, mul_comm] using nuclear_integrable i (h.sobolev.1 s)
      (h.sobolev.2.1 s i) (h.sobolev.2.2.1 s i)
  simpa only [div_eq_mul_inv, mul_comm] using
    (weighted_parseval i B (fun s => (h.smooth s).continuous) h.compact
      (w := fun x => ‖x‖⁻¹) (by fun_prop) (fun _ => by positivity) hi).2

private theorem potential_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, ∫ x, S ‖x‖ * ‖sliceFn i u.value (B m) σ x‖^2)
      (∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2) := by
  let w := fun x : Space => max (S ‖x‖) 0
  let v := fun x : Space => max (-S ‖x‖) 0
  have hw : Continuous w := by unfold w; fun_prop
  have hv : Continuous v := by unfold v; fun_prop
  obtain ⟨iw,sw⟩ := value_series h i B hw (fun _ => le_max_right _ _)
  obtain ⟨iv,sv⟩ := value_series h i B hv (fun _ => le_max_right _ _)
  have he (x : Space) (a : ℝ) : w x * a - v x * a = S ‖x‖ * a := by
    rw [← sub_mul]
    unfold w v
    congr 1
    rcases le_total 0 (S ‖x‖) with hx | hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_sub,neg_neg]
  have htop : (∑ s, ∫ x, w (x i)*‖u.value s x‖^2) -
      (∑ s, ∫ x, v (x i)*‖u.value s x‖^2) = ∑ s, ∫ x, S ‖x i‖ * ‖u.value s x‖^2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hw' := weighted_integrable (h.smooth s).continuous (h.compact s) (hw.comp (continuous_apply i))
    have hv' := weighted_integrable (h.smooth s).continuous (h.compact s) (hv.comp (continuous_apply i))
    simp only [Function.comp_def] at hw' hv'
    rw [← integral_sub hw' hv']
    simp_rw [he]
  rw [← htop]
  refine (sw.sub sv).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (iw m σ) (iv m σ)]
  simp_rw [he]

private def K (β : ℝ) (a : Fin 3) (x : Space) (g d : ℂ) :=
  (Real.sqrt (β + ‖x‖^2) : ℂ) * d + ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ) * g

private def correction (β : ℝ) (a : Fin 3) (x : Space) :=
  (x a)^2 / (β+‖x‖^2)

private def weightedGradient (u : FormVector (n+1)) (β : ℝ) (i : Fin (n+1)) (a : Fin 3)
    (s : Spins (n+1)) (x : Configuration (n+1)) :=
  K β a (x i) (u.value s x) (u.gradient s i a x)

private theorem weightedGradient_regular (h : SmoothState u) {β : ℝ} (hβ : 0 < β)
    (i : Fin (n+1)) (a : Fin 3) (s) :
    Continuous (weightedGradient u β i a s) ∧ HasCompactSupport (weightedGradient u β i a s) := by
  have h1 := (h.smooth s).continuous
  have h2 := (h.grad_smooth i a s).continuous
  constructor
  · unfold weightedGradient K
    fun_prop (disch := intros; positivity)
  refine HasCompactSupport.intro ((h.compact s).isCompact.union (h.grad_compact i a s).isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [weightedGradient,K,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

private lemma weightedGradient_slice (h : SmoothState u) (β : ℝ)
    (i : Fin (n+1)) (a : Fin 3) (e : TailL2 n) (σ : Fin 2) (x : Space) :
    sliceFn i (weightedGradient u β i a) e σ x =
      K β a x (sliceFn i u.value e σ x) (lineDeriv ℝ (sliceFn i u.value e σ) x (spaceDirections a)) := by
  rw [(h.slice_regular i e σ).2.2]
  let c := (Real.sqrt (β + ‖x‖^2) : ℂ)
  let d := ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ)
  have i1 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i (h.grad_smooth i a) (h.grad_compact i a) σ x)).const_mul c
  have i2 := (OAI.Coulomb.integrable_star_mul (Lp.memLp e)
    (row_mem i h.smooth h.compact σ x)).const_mul d
  unfold sliceFn K
  rw [← integral_const_mul,← integral_const_mul,← integral_add i1 i2]
  apply integral_congr_ae
  filter_upwards with y
  have he : ((splitParticle i).symm ((σ,x),y) i).2 = x := by
    simp [splitParticle,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply]
  simp only [joint,weightedGradient, K,he,c,d]
  ring

private theorem kinetic_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) {β : ℝ} (hβ : 0 < β) (a : Fin 3) :
    HasSum (fun m => ∑ σ, ∫ x, betaKinetic β x a (sliceFn i u.value (B m) σ x)
      (lineDeriv ℝ (sliceFn i u.value (B m) σ) x (spaceDirections a)))
      (∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x)) := by
  let G := weightedGradient u β i a
  have hG (s) := weightedGradient_regular h hβ i a s
  have hIG (s) : Integrable (fun x => ‖G s x‖^2) :=
    ((hG s).1.memLp_of_hasCompactSupport (hG s).2).norm.integrable_sq
  have hk := weighted_parseval i B (g := G) (fun s => (hG s).1) (fun s => (hG s).2)
    (w := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun s => by simpa using hIG s)
  simp only [one_mul] at hk
  have hW : Continuous (correction β a) := by
    unfold correction
    fun_prop (disch := intros; positivity)
  obtain ⟨iC,sC⟩ := value_series h i B hW (fun x => by unfold correction; positivity)
  have htop : (∑ s, ∫ x, ‖G s x‖^2) -
      (∑ s, ∫ x, correction β a (x i) * ‖u.value s x‖^2) =
      ∑ s, ∫ x, betaKinetic β (x i) a (u.value s x) (u.gradient s i a x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hC := weighted_integrable (h.smooth s).continuous (h.compact s)
      (hW.comp (continuous_apply i))
    simp only [Function.comp_def] at hC
    rw [← integral_sub (hIG s) hC]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (betaKinetic_sqrt hβ (x i) a (u.value s x) (u.gradient s i a x)).symm)
  rw [← htop]
  refine (hk.2.sub sC).congr_fun fun m => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_sub (hk.1 m σ) (iC m σ)]
  unfold G
  simp_rw [weightedGradient_slice h, betaKinetic_sqrt hβ]
  rfl

private theorem energy_series (h : SmoothState u) (i : Fin (n+1))
    (B : HilbertBasis ι ℂ (TailL2 n)) (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S) :
    HasSum (fun m => ∑ σ, qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      (qBetaScreenedAt Z β S u i) := by
  have hk := hasSum_sum (s := Finset.univ) (fun a _ => kinetic_series h i B hβ a)
  have H := (((hk.mul_left (1/2 : ℝ)).sub
    ((nuclear_series h i B).mul_left (Z*β))).add (potential_series h i B hS))
  unfold qBetaScreenedAt qBetaAt
  rw [Finset.sum_comm]
  refine H.congr_fun fun m => ?_
  simp only [qBetaScreened,qBeta,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The limit is over all finite subsets of the tail basis. In particular it
covers every increasing exhaustive sequence, even if the tail is finite. -/
theorem particle_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    (h : SmoothState u) (i : Fin (n+1)) (B : HilbertBasis ι ℂ (TailL2 n)) :
    θ * formMass u + 2 * ((τ₀-θ)*(formMass u / ((n+1 : ℕ) : ℝ))) ≤
      qBetaScreenedAt Z β S u i := by
  have hm : Tendsto (fun s : Finset ι => ∑ m ∈ s, ∑ σ, ∫ x, ‖sliceFn i u.value (B m) σ x‖^2)
      atTop (𝓝 (formMass u)) := mass_series h i B
  have he : Tendsto (fun s : Finset ι => ∑ m ∈ s, ∑ σ,
      qBetaScreened Z β S (sliceFn i u.value (B m) σ))
      atTop (𝓝 (qBetaScreenedAt Z β S u i)) := energy_series h i B Z hβ hS
  refine le_of_tendsto_of_tendsto ((hm.const_mul θ).add_const _) he
    (Eventually.of_forall fun s => ?_)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    finite_spin_occupation hβ hS ht htP hlo hQ h₁ h i σ B.orthonormal s)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at H
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := s) (t := Finset.univ)]
  exact H

end Slices

theorem smooth_occupation {Z β τ₀ θ τP : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u, 0 ≤ radialFormComplex Z β S 1 τP u)
    {u : FormVector (n+1)} (h : SmoothState u) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * formMass u ≤
      ∑ i, qBetaScreenedAt Z β S u i := by
  obtain ⟨w,B,hB⟩ := exists_hilbertBasis ℂ (TailL2 n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsep : MeasureTheory.IsSeparable (sitesMeasure n) := isSeparable_of_sigmaFinite (sitesMeasure n)
  have hsc : SecondCountableTopology (TailL2 n) := Lp.SecondCountableTopology
  have : Countable w :=
    OAI.Coulomb.orthonormal_subtype_countable (hB ▸ B.orthonormal)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    particle_occupation hβ hS ht htP hlo hQ h₁ h i B)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (le_of_eq ?_) H
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp

end Occupation

/-- One exceptional spatial orbital with two possible spin states. Compact
support suffices for a continuous screen, without a global size bound. -/
theorem s_channel_occupation {Z β τ₀ θ τP : ℝ} {S : ℝ → ℝ} (hβ : 0 < β)
    (hS : Continuous S) (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τP u)
    (u : fermionGraph (n+1)) {R : ℝ} (hs : SupportedInBox (graphFormVector u) R) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * ‖fermionGraphValue (n+1) u‖^2 ≤
      ∑ i, qBetaScreenedAt Z β S (graphFormVector u) i :=
  screened_lower_of_smooth Z β _ hS u hs (fun _ hv hc hk hd =>
    Occupation.smooth_occupation hβ hS ht htP hlo hQ h₁ ⟨hv,hc,hk,hd⟩)

theorem s_channel_occupation_cutState {Z β τ₀ θ τP : ℝ} {S : ℝ → ℝ} (hβ : 0 < β)
    (hS : Continuous S) (ht : τ₀ ≤ θ) (htP : θ ≤ τP)
    (hlo : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 0 τ₀ u)
    (hQ : negIndexComplex (radialFormComplex Z β S 0 θ) ≤ 1)
    (h₁ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 1 τP u)
    (F : fermionGraph (n+1)) (k : ℕ) :
    (((n+1 : ℕ) : ℝ)*θ + 2*(τ₀-θ)) * ‖fermionGraphValue (n+1) (cutState F k)‖^2 ≤
      qBetaScreenedSum Z β S (cutState F k) := by
  apply s_channel_occupation hβ hS ht htP hlo hQ h₁ _ (R := 2 * truncationRadius k)
  intro s
  filter_upwards [cut_support F k s] with x hx h
  obtain ⟨i,hi⟩ := h
  exact (hx (fun h => hi.not_ge (h i))).1

end
end W4Ionization.Unconditional
