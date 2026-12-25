module

public import FormalChemResearch.UniversalIonization.Spectral.RealWeightedRemoval
public import FormalChemResearch.UniversalIonization.Spectral.RealMollifier
public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIndex
public import FormalChemResearch.UniversalIonization.Spectral.RealAngularS0
public import FormalChemResearch.UniversalIonization.Radii.Variational.PhysicalBridge
public import FormalChemResearch.UniversalIonization.Radii.FieldAnalysis.ConfigurationMeasurableEquiv

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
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

def densityPair (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) (r : ℝ) : ℂ :=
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

def pairing (Z β : ℝ) (S : ℝ → ℝ) (p q : Profile) : ℂ :=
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

lemma joint_mem {f : Spins N → Configuration N → ℂ} (h : ∀ s, MemLp (f s) 2)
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

def oneSpin (p : Profile) (σ : Fin 2) (z : Site) : ℂ :=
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

theorem joint_fragment (i : Fin (n+1))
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

theorem tail_mem (e : TailL2 n) (s : Spins n) : MemLp (tailComponent e s) 2 :=
  Measure.ae_count_iff.mp (OAI.Coulomb.memLp_fiber_ae
    ((Lp.memLp e).comp_measurePreserving (splitSite_mp n).symm)) s

section Weighted
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [IsLocallyFiniteMeasure (volume : Measure Y)]
  {w : Y → ℂ} {F : Space × Y → ℂ}

def partialIntegral (w : Y → ℂ) (F : Space × Y → ℂ) (x : Space) :=
  ∫ y, star (w y) * F (x,y)

end Weighted
end Slices
end Occupation
end
end AtomicIonization.Unconditional
