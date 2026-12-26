module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularS0

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
Complex spherical harmonics and the unit-charge Coulomb form in three dimensions.
The harmonic-polynomial method follows FormalChemPDE.OpenR3.HydrogenicCompleteness
and the indexing follows HydrogenicShells (Apache-2.0). We use orthogonal complements
of the lower homogeneous traces and derive Green's identity by rotating the sphere.
All reduced profiles extend smoothly through zero, where their value vanishes.
-/

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

theorem shellCapacity (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

def electronCount (m : ℕ) := ∑ n ∈ Finset.Icc 1 m, 2 * n ^ 2

theorem electronCount_succ (m : ℕ) :
    electronCount (m+1) = electronCount m + 2 * (m+1)^2 := by
  unfold electronCount
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem three_electronCount (m : ℕ) :
    3 * electronCount m = m * (m+1) * (2*m+1) := by
  induction m with
  | zero => simp [electronCount]
  | succ m ih => rw [electronCount_succ, mul_add, ih]; ring

theorem filledShellElectrons (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, 2 * n ^ 2 = m * (m + 1) * (2 * m + 1) / 3 := by
  rw [← three_electronCount, Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem filledShellEnergy (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (2 * n ^ 2 : ℝ) * (-(1 : ℝ) / (2 * n ^ 2)) = -(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    field_simp
    ring

theorem exists_filled_shell (N : ℕ) :
    ∃ m, electronCount m ≤ N ∧ N < electronCount (m+1) := by
  have h : StrictMono electronCount := strictMono_nat_of_lt_succ fun n => by
    rw [electronCount_succ]
    exact Nat.lt_add_of_pos_right (by positivity)
  have he : ∃ m, N < electronCount (m+1) := ⟨N, Nat.lt_succ_self N |>.trans_le (h.id_le _)⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases hm : Nat.find he with
  | zero => simp [electronCount]
  | succ m => exact le_of_not_gt (Nat.find_min he (show m < Nat.find he by omega))

def hydrogenFill (N m : ℕ) : ℝ :=
  -(m : ℝ) - ((N : ℝ) - electronCount m) / (2 * ((m : ℝ)+1)^2)

theorem hydrogenFill_lower {N m : ℕ} (lo : electronCount m ≤ N)
    (hi : N ≤ electronCount (m+1)) :
    -(11449/10000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ hydrogenFill N m := by
  let t := ((N : ℝ) - electronCount m) / (2 * ((m : ℝ)+1)^2)
  have ht : 0 ≤ t := div_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast lo)) (by positivity)
  have ht' : t ≤ 1 := by
    rw [electronCount_succ] at hi
    have h : (N : ℝ) ≤ electronCount m + 2 * ((m : ℝ)+1)^2 := by exact_mod_cast hi
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have eq : t * (2 * ((m : ℝ)+1)^2) = (N : ℝ) - electronCount m :=
    div_mul_cancel₀ _ (by positivity)
  have he : 3 * (electronCount m : ℝ) = m * ((m : ℝ)+1) * (2*m+1) := by
    exact_mod_cast three_electronCount m
  have hcu : ((m : ℝ)+t)^3 ≤ (3/2 : ℝ) * N := by
    have hc : (0 : ℝ) ≤ t * (1-t) * (3*m+t+1) := by
      have := sub_nonneg.mpr ht'
      positivity
    nlinarith [sq_nonneg (m : ℝ), mul_nonneg ht (show 0 ≤ 3*(m : ℝ)+2 by positivity)]
  have hr : ((N : ℝ)^((1 : ℝ)/3))^3 = N := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h : (m : ℝ)+t ≤ (11449/10000 : ℝ) * (N : ℝ)^((1 : ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, hr]
    exact hcu.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  change _ ≤ -(m : ℝ) - t
  linarith

/-- The slope of the segment after the last complete shell is the next orbital energy. -/
theorem hydrogenFill_eq (N m : ℕ) :
    hydrogenFill N m =
      -(1 / (2 * ((m : ℝ)+1)^2)) * N -
        ∑ n ∈ Finset.Icc 1 m, (-(1 / (2 * ((m : ℝ)+1)^2)) - -(1 / (2 * (n : ℝ)^2))) *
          (2 * n^2 : ℝ) := by
  have hc : ∑ n ∈ Finset.Icc 1 m, (2 * n^2 : ℝ) = (electronCount m : ℝ) := by
    simp [electronCount]
  have he : ∑ n ∈ Finset.Icc 1 m, -(1 / (2 * (n : ℝ)^2)) * (2 * n^2 : ℝ) = -(m : ℝ) := by
    simpa only [neg_div,mul_comm] using filledShellEnergy m
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hc,he,hydrogenFill]
  ring

/-- Any occupation within the spin-degenerate capacities, with all higher
levels charged at the first unfilled energy, obeys the interpolation bound. -/
theorem hydrogen_occupation_lower {N m : ℕ} (lo : electronCount m ≤ N)
    (hi : N ≤ electronCount (m+1)) {w : ℕ → ℝ}
    (hw : ∀ n ∈ Finset.Icc 1 m, w n ≤ 2 * (n : ℝ)^2) :
    -(11449/10000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤
      -(1 / (2 * ((m : ℝ)+1)^2)) * N -
        ∑ n ∈ Finset.Icc 1 m, (-(1 / (2 * ((m : ℝ)+1)^2)) - -(1 / (2 * (n : ℝ)^2))) *
          w n := by
  refine (hydrogenFill_lower lo hi).trans ?_
  rw [hydrogenFill_eq]
  refine sub_le_sub_left (Finset.sum_le_sum fun n hn => ?_) _
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  refine mul_le_mul_of_nonneg_left (hw n hn) (sub_nonneg.mpr (neg_le_neg ?_))
  have hpos : 0 < n := h₁
  have hnm : (n : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast h₂.trans (Nat.le_succ m)
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

namespace HydrogenAngular

abbrev Sphere := Metric.sphere (0 : Space) 1
abbrev surface : Measure Sphere := (volume : Measure Space).toSphere
abbrev H := Lp ℂ 2 surface
abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev Label := Σ l : ℕ, Fin (2*l+1)
abbrev I := Fin 3

theorem unit (s : Sphere) : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property

theorem sphere_int {E : Type} [NormedAddCommGroup E] {f : Sphere → E} (hf : Continuous f) :
    Integrable f surface := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Polynomials
open MvPolynomial

def value (p : Poly) (x : Space) := eval (fun i => (x i : ℂ)) p

theorem value_smooth (p : Poly) : ContDiff ℝ ∞ (value p) := by
  unfold value
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff)

def restrictAlg : Poly →ₐ[ℂ] C(Sphere,ℂ) where
  toFun p := ⟨fun s => value p s.val, (value_smooth p).continuous.comp continuous_subtype_val⟩
  map_one' := by ext s; simp [value]
  map_mul' := by intros; ext s; simp [value]
  map_zero' := by ext s; simp [value]
  map_add' := by intros; ext s; simp [value]
  commutes' := by intro c; ext s; simp [value, algebraMap_eq]

theorem restrict_apply (p : Poly) (s : Sphere) : restrictAlg p s = value p s.val := rfl

private theorem value_scale {p : Poly} {d : ℕ} (hp : p.IsHomogeneous d) (r : ℝ) (x : Space) :
    value p (r • x) = (r : ℂ)^d * value p x := by
  simp only [value, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm)
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.degree_apply]
  ring

def traceL2 : Poly →ₗ[ℂ] H :=
  (ContinuousMap.toLp 2 surface ℂ).toLinearMap.comp restrictAlg.toLinearMap

def homogeneous (l : ℕ) : Submodule ℂ H := (homogeneousSubmodule I ℂ l).map traceL2

instance (l : ℕ) : FiniteDimensional ℂ (homogeneous l) := by
  exact Module.Finite.of_fg ((homogeneousSubmodule_fg I ℂ l).map traceL2)

private theorem trace_injective {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l)
    (h : traceL2 p = 0) : p = 0 := by
  have he : restrictAlg p = 0 := (ContinuousMap.toLp_injective surface)
    (h.trans (map_zero (ContinuousMap.toLp 2 surface ℂ)).symm)
  have hv (x : Space) : value p x = 0 := by
    by_cases hx : x = 0
    · let s : Sphere := ⟨spaceDirections 0, by simp [spaceDirections]⟩
      have hz : value p s.val = 0 := DFunLike.congr_fun he s
      simpa [hz,hx] using value_scale hp 0 s.val
    let s : Sphere := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
    have hz : value p s.val = 0 := DFunLike.congr_fun he s
    have hs : ‖x‖ • s.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
    simpa [hz,hs] using value_scale hp ‖x‖ s.val
  apply MvPolynomial.funext_set (fun _ => range Complex.ofReal)
    (fun _ => infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  choose y hy using fun i => hx i (mem_univ i)
  rw [map_zero, ← _root_.funext hy]
  exact hv (WithLp.toLp 2 y)

theorem homogeneous_dim (l : ℕ) :
    Module.finrank ℂ (homogeneous l) = (l+2)*(l+1)/2 := by
  let V := homogeneousSubmodule I ℂ l
  have hi : Function.Injective (traceL2.domRestrict V) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p h
    exact Subtype.ext (trace_injective (l := l) p.property h)
  rw [homogeneous, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hi]
  have hd : Module.finrank ℂ V = Nat.card {d : I →₀ ℕ // d.degree = l} := by
    unfold V
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ {d : I →₀ ℕ | d.degree = l})
  let e : {d : I →₀ ℕ // d.degree = l} ≃ ↥(Finset.univ.finsuppAntidiag l : Finset (I →₀ ℕ)) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun d => by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])
  change Module.finrank ℂ V = _
  rw [hd, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    Nat.multichoose_eq, show 3+l-1 = l+2 by omega, Nat.choose_symm_add,
    Nat.choose_two_right, show l+2-1 = l+1 by omega]

private theorem poly_dense : DenseRange restrictAlg := by
  let A : StarSubalgebra ℂ C(Sphere, ℂ) := {
    toSubalgebra := restrictAlg.range
    star_mem' := by
      rintro _ ⟨p,rfl⟩
      change ∃ q, restrictAlg q = star (restrictAlg p)
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨MvPolynomial.C (conj c), ?_⟩
        ext s
        simp
      | add p q hp hq =>
        obtain ⟨a,ha⟩ := hp
        obtain ⟨b,hb⟩ := hq
        exact ⟨a+b, by rw [map_add,map_add,ha,hb,star_add]⟩
      | mul_X p i hp =>
        obtain ⟨a,ha⟩ := hp
        refine ⟨a * X i, ?_⟩
        rw [map_mul,map_mul,star_mul,ha,mul_comm]
        congr 1
        ext s
        simp [restrict_apply, value] }
  have hsep : A.SeparatesPoints := by
    intro s t h
    obtain ⟨i,hi⟩ : ∃ i, s.val i ≠ t.val i := by
      by_contra! he
      exact h (Subtype.ext (by ext i; exact he i))
    refine ⟨_, ⟨restrictAlg (X i), ⟨X i,rfl⟩, rfl⟩, ?_⟩
    simpa [restrict_apply,value] using hi
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]
  trivial

private theorem homogeneous_le (l : ℕ) : homogeneous l ≤ homogeneous (l+2) := by
  rintro _ ⟨p,hp,rfl⟩
  let b : Poly := ∑ i, X i ^ 2
  have hb : b.IsHomogeneous 2 := by
    apply (homogeneousSubmodule I ℂ 2).sum_mem
    intro i _
    simpa using (isHomogeneous_X ℂ i).pow 2
  refine ⟨p*b, IsHomogeneous.mul (show p.IsHomogeneous l from hp) hb, ?_⟩
  have he : restrictAlg b = 1 := by
    ext s
    have hs := EuclideanSpace.real_norm_sq_eq s.val
    rw [unit,one_pow] at hs
    rw [restrict_apply]
    simp only [value,b,map_sum,map_pow,eval_X, ContinuousMap.one_apply]
    exact_mod_cast hs.symm
  simp [traceL2,he]

-- On the sphere, multiplication by the sum of the coordinate squares is the identity.
def lower : ℕ → Submodule ℂ H
  | 0 | 1 => ⊥
  | l+2 => homogeneous l

theorem lower_le (l : ℕ) : lower l ≤ homogeneous l := by
  rcases l with _ | _ | l
  · exact bot_le
  · exact bot_le
  · exact homogeneous_le l

instance (l : ℕ) : FiniteDimensional ℂ (lower l) :=
  Submodule.finiteDimensional_of_le (lower_le l)

def channel (l : ℕ) : Submodule ℂ H := (lower l)ᗮ ⊓ homogeneous l

instance (l : ℕ) : FiniteDimensional ℂ (channel l) :=
  Submodule.finiteDimensional_of_le (show channel l ≤ homogeneous l from inf_le_right)

theorem split (l : ℕ) : lower l ⊔ channel l = homogeneous l :=
  Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (lower_le l)

theorem channel_dimension (l : ℕ) : Module.finrank ℂ (channel l) = 2*l+1 := by
  have hd : Disjoint (lower l) (channel l) :=
    (lower l).isCompl_orthogonal.disjoint.mono_right inf_le_left
  have he := Submodule.finrank_sup_add_finrank_inf_eq (lower l) (channel l)
  rw [split, hd.eq_bot, finrank_bot, homogeneous_dim] at he
  rcases l with _ | _ | l
  · rw [lower,finrank_bot] at he
    norm_num at he ⊢
    exact he.symm
  · rw [lower,finrank_bot] at he
    norm_num at he ⊢
    exact he.symm
  · rw [lower, homogeneous_dim] at he
    ring_nf at he
    omega

theorem channel_dense : (⨆ l, channel l).topologicalClosure = ⊤ := by
  have hd : DenseRange traceL2 :=
    (ContinuousMap.toLp_denseRange ℂ surface ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)).comp
      poly_dense (ContinuousMap.toLp 2 surface ℂ).continuous
  have hs (d : ℕ) : homogeneous d ≤ ⨆ l, channel l := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rw [← split]
      refine sup_le ?_ (le_iSup channel d)
      rcases d with _ | _ | d
      · exact bot_le
      · exact bot_le
      · exact ih d (by omega)
  apply top_unique
  intro f _
  refine closure_mono (t := (↑(⨆ l, channel l) : Set H)) ?_ (hd f)
  rintro _ ⟨p,rfl⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Submodule.sum_mem _ fun i _ => hs i ⟨_,homogeneousComponent_mem i p,rfl⟩

end Polynomials

section Calculus

open scoped Pointwise in
private theorem surface_isometry (A : Space ≃ₗᵢ[ℝ] Space)
    {f : Space → ℂ} (hf : Continuous f) :
    (∫ s : Sphere, f (A s.val) ∂surface) = ∫ s : Sphere, f s.val ∂surface := by
  let a : Sphere → Sphere := fun s => ⟨A s.val, by simp⟩
  have ha : Continuous a := (A.continuous.comp continuous_subtype_val).subtype_mk _
  have hm : Measure.map a surface = surface := by
    ext S hS
    rw [Measure.map_apply ha.measurable hS, Measure.toSphere_apply' _ (ha.measurable hS),
      Measure.toSphere_apply' _ hS]
    congr 1
    have he : Ioo (0:ℝ) 1 • (Subtype.val '' (a ⁻¹' S)) =
        A ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' S)) := by
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,rfl⟩
        exact ⟨r,hr,_,⟨a s,hs,rfl⟩,(map_smul A r s.val).symm⟩
      · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,he⟩
        let u : Sphere := ⟨A.symm s.val, by simp⟩
        have hu : a u = s := Subtype.ext (A.apply_symm_apply _)
        refine ⟨r,hr,_,⟨u,show a u ∈ S by rwa [hu],rfl⟩,A.injective ?_⟩
        rw [map_smul, show A u.val = s.val from A.apply_symm_apply _]
        exact he
    rw [he, A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]
  have hh := integral_map (μ := surface) ha.measurable.aemeasurable
    (hf.comp continuous_subtype_val).aestronglyMeasurable
  rw [hm] at hh
  exact hh.symm

def turn (i j : I) (t : ℝ) (x : Space) :=
  x + ((Real.cos t - 1) * x i + Real.sin t * x j) • spaceDirections i +
    ((Real.cos t - 1) * x j - Real.sin t * x i) • spaceDirections j

def rotation {i j : I} (hij : i ≠ j) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometry.toLinearIsometryEquiv {
    toFun := turn i j t
    map_add' := by
      intro x y
      simp only [turn, PiLp.add_apply, mul_add, add_smul, sub_smul]
      abel
    map_smul' := by
      intro r x
      simp only [turn, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
      congr 3 <;> ring
    norm_map' := by
      intro x
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [turn,norm_add_sq_real,inner_add_left,real_inner_smul_right,
        spaceDirections,EuclideanSpace.inner_single_right,hij.symm,norm_smul]
      linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t } rfl

theorem sphere_deriv {F : ℝ × Space → ℂ} {w : Sphere → ℂ} (hw : Continuous w)
    (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (fun t => ∫ s, w s * F (t,s.val) ∂surface)
      (∫ s, w s * Angular.firstPartial F (r,s.val) 1 ∂surface) r := by
  have h := (Angular.integral_partial isCompact_univ (μ := surface)
    (g := w) (sphere_int hw).integrableOn continuous_subtype_val hF r).hasDerivAt
  have hd : Continuous (fun s : Sphere => w s • Angular.firstPartial F (r,s.val)) :=
    hw.smul (((hF.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inl ℝ ℝ Space))).comp (continuous_const.prodMk continuous_subtype_val))
  simp only [Measure.restrict_univ, ContinuousLinearMap.integral_apply (sphere_int hd),
    smul_apply,smul_eq_mul] at h
  exact h

def d (i : I) (f : Space → ℂ) (x : Space) := fderiv ℝ f x (spaceDirections i)
def R (f : Space → ℂ) (x : Space) := fderiv ℝ f x x
-- Components of the orthogonal projection of the Euclidean derivative onto the tangent plane.
def T (i : I) (f : Space → ℂ) (x : Space) := d i f x - (x i : ℂ) * R f x

variable {f g : Space → ℂ}

theorem d_smooth (i : I) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (d i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem R_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (R f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_id

theorem T_smooth (i : I) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (T i f) :=
  (d_smooth i hf).sub ((Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff).mul (R_smooth hf))

theorem R_eq (f : Space → ℂ) (x : Space) : R f x = ∑ j, (x j : ℂ) * d j f x := by
  have he : ∑ j, x j • spaceDirections j = x := by
    ext i
    simp [spaceDirections, Pi.single_apply]
  exact (congrArg (fderiv ℝ f x) he.symm).trans (by
    simp [map_sum, map_smul,Complex.real_smul,d])

private theorem rotation_integral (i j : I) (hf : ContDiff ℝ ∞ f) :
    (∫ s : Sphere, ((s.val j : ℂ) * d i f s.val - (s.val i : ℂ) * d j f s.val)
      ∂surface) = 0 := by
  by_cases h : i = j
  · simp [h]
  let F : ℝ × Space → ℂ := fun z => f (turn i j z.1 z.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (by unfold turn; fun_prop)
  have hi := sphere_deriv (w := fun _ => 1) continuous_const hF 0
  have he (x : Space) :
      Angular.firstPartial F (0,x) 1 = (x j : ℂ) * d i f x - (x i : ℂ) * d j f x := by
    have hd : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have ht : HasDerivAt (fun t => turn i j t x)
        (x j • spaceDirections i - x i • spaceDirections j) 0 := by
      have hc := (Real.hasDerivAt_cos 0).sub_const 1
      have hs := Real.hasDerivAt_sin 0
      simpa [turn,sub_eq_add_neg] using! (((hasDerivAt_const (0:ℝ) x).add
        (((hc.mul_const (x i)).add (hs.mul_const (x j))).smul_const (spaceDirections i))).add
        (((hc.mul_const (x j)).sub (hs.mul_const (x i))).smul_const (spaceDirections j)))
    have ht' := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ht)
    simpa [Angular.firstPartial, turn, d, Complex.real_smul] using ht'
  simp only [one_mul, he] at hi
  have hi' : (fun t => ∫ s : Sphere, F (t,s.val) ∂surface) =
      fun _ => ∫ s : Sphere, f s.val ∂surface :=
    funext fun t => surface_isometry (rotation h t) hf.continuous
  rw [hi'] at hi
  exact hi.unique (hasDerivAt_const _ _)

def coord (i : I) : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)

theorem coord_apply (i : I) (x : Space) : coord i x = (x i : ℂ) := rfl

private theorem d_coord_mul (i j : I) (hf : ContDiff ℝ ∞ f) (x : Space) :
    d i (fun y => coord j y * f y) x =
      (x j : ℂ) * d i f x + f x * (if j = i then 1 else 0) := by
  unfold d
  rw [fderiv_fun_mul (coord j).differentiableAt (hf.differentiable (by simp) x),
    (coord j).fderiv]
  simp [smul_apply,coord_apply,spaceDirections,apply_ite Complex.ofReal]

theorem unit_sq (s : Sphere) : ∑ j, (s.val j : ℂ)^2 = 1 := by
  have hs := EuclideanSpace.real_norm_sq_eq s.val
  rw [unit,one_pow] at hs
  exact_mod_cast hs.symm

theorem sphere_div (i : I) (hf : ContDiff ℝ ∞ f) :
    (∫ s : Sphere, T i f s.val - 2 * (s.val i : ℂ) * f s.val ∂surface) = 0 := by
  let F (j : I) (x : Space) := coord j x * f x
  have hs j : ContDiff ℝ ∞ (F j) := (coord j).contDiff.mul hf
  let G (j : I) (s : Sphere) :=
    (s.val j : ℂ) * d i (F j) s.val - (s.val i : ℂ) * d j (F j) s.val
  have hi j : Integrable (G j) surface := by
    have h₁ := (d_smooth i (hs j)).continuous
    have h₂ := (d_smooth j (hs j)).continuous
    apply sphere_int
    unfold G
    fun_prop
  have he (s : Sphere) : T i f s.val - 2 * (s.val i : ℂ) * f s.val = ∑ j, G j s := by
    have h j : G j s = (s.val j : ℂ)^2 * d i f s.val +
        (if j = i then (s.val j : ℂ) * f s.val else 0) -
        ((s.val i : ℂ) * ((s.val j : ℂ) * d j f s.val) + (s.val i : ℂ) * f s.val) := by
      unfold G F
      rw [d_coord_mul i j hf, d_coord_mul j j hf, ite_eq_left rfl]
      split <;> ring
    simp only [h, Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum, unit_sq, ← R_eq, Finset.sum_ite_eq',Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul, T]
    norm_num [I]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_eq_zero fun j _ => rotation_integral i j (hs j)

theorem tangent_cancel (f : Space → ℂ) (s : Sphere) :
    ∑ i, (s.val i : ℂ) * T i f s.val = 0 := by
  simp only [T,mul_sub, ← mul_assoc, ← sq, Finset.sum_sub_distrib,← Finset.sum_mul,
    unit_sq, ← R_eq,one_mul,sub_self]

-- The positive spherical Laplacian on the restriction of an ambient smooth function.
def L (f : Space → ℂ) (x : Space) :=
  ∑ i, (2 * (x i : ℂ) * d i f x - T i (d i f) x)

theorem L_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (L f) := by
  apply ContDiff.sum
  intro i _
  exact ((contDiff_const.mul (coord i).contDiff).mul (d_smooth i hf)).sub (T_smooth i (d_smooth i hf))

def gradientPair (f g : Space → ℂ) : ℂ :=
  ∫ s : Sphere, ∑ i, T i g s.val * conj (T i f s.val) ∂surface

private theorem tangent_pair (f g : Space → ℂ) (s : Sphere) :
    ∑ i, T i g s.val * conj (T i f s.val) =
    ∑ i, T i g s.val * conj (d i f s.val) := by
  have he (i : I) : T i g s.val * conj (T i f s.val) =
      T i g s.val * conj (d i f s.val) -
      (s.val i : ℂ) * T i g s.val * conj (R f s.val) := by
    simp only [T,map_sub,map_mul,Complex.conj_ofReal]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,tangent_cancel,zero_mul,sub_zero]

theorem green (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradientPair f g = ∫ s : Sphere, g s.val * conj (L f s.val) ∂surface := by
  let F (i : I) (x : Space) := ⟪d i f x,g x⟫_ℂ
  have hs i : ContDiff ℝ ∞ (F i) := (d_smooth i hf).inner ℂ hg
  let G (i : I) (s : Sphere) := T i (F i) s.val - 2 * (s.val i : ℂ) * F i s.val
  have hi i : Integrable (G i) surface := by
    have h₁ := (T_smooth i (hs i)).continuous
    have h₂ := (hs i).continuous
    apply sphere_int
    unfold G
    fun_prop
  have hG : (∫ s, ∑ i, G i s ∂surface) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_eq_zero fun i _ => sphere_div i (hs i)
  have h₁ (i : I) := (T_smooth i hf).continuous
  have h₂ (i : I) := (T_smooth i hg).continuous
  have h₃ := (L_smooth hf).continuous
  have h₄ := hg.continuous
  apply sub_eq_zero.mp
  unfold gradientPair
  rw [← integral_sub (sphere_int (by fun_prop)) (sphere_int (by fun_prop)), ← hG]
  apply integral_congr_ae
  filter_upwards with s
  rw [tangent_pair,L,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (v : Space) : fderiv ℝ (F i) s.val v =
      ⟪d i f s.val, fderiv ℝ g s.val v⟫_ℂ + ⟪fderiv ℝ (d i f) s.val v,g s.val⟫_ℂ :=
    fderiv_inner_apply ℂ ((d_smooth i hf).differentiable (by simp) _) (hg.differentiable (by simp) _) v
  simp only [G,T,d,R,hd]
  simp only [F,d,RCLike.inner_apply, map_sub,map_mul,Complex.conj_ofReal,map_ofNat]
  ring

end Calculus

section Spectrum
open MvPolynomial

def lift (f : Space → ℂ) (hf : Continuous f) : H :=
  ContinuousMap.toLp 2 surface ℂ ⟨fun s => f s.val, hf.comp continuous_subtype_val⟩

variable {f g : Space → ℂ}

theorem lift_inner (hf : Continuous f) (hg : Continuous g) :
    ⟪lift f hf, lift g hg⟫_ℂ = ∫ s : Sphere, g s.val * conj (f s.val) ∂surface :=
  ContinuousMap.inner_toLp _ _ _

theorem green_lift (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ⟪lift (L f) (L_smooth hf).continuous,lift g hg.continuous⟫_ℂ = gradientPair f g :=
  (lift_inner _ _).trans (green hf hg).symm

theorem symmetric (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ⟪lift (L f) (L_smooth hf).continuous,lift g hg.continuous⟫_ℂ =
      ⟪lift f hf.continuous,lift (L g) (L_smooth hg).continuous⟫_ℂ := by
  rw [← inner_conj_symm (lift f hf.continuous) (lift (L g) (L_smooth hg).continuous),green_lift hg hf,green_lift hf hg]
  simp [gradientPair,← integral_conj, mul_comm]

theorem d_value (i : I) (p : Poly) : d i (value p) = value (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    funext x
    rw [show value (MvPolynomial.C c) = fun _ => c by ext; simp [value]]
    simp [value,d]
  | add p q hp hq =>
    funext x
    have he : value (p+q) = fun x => value p x + value q x := by ext; simp [value]
    rw [he, d, fderiv_fun_add ((value_smooth p).differentiable (by simp) _)
      ((value_smooth q).differentiable (by simp) _), add_apply]
    change d i (value p) x + d i (value q) x = _
    rw [hp,hq]
    simp [value]
  | mul_X p j hp =>
    have he : value (p * X j) = fun x => coord j x * value p x := by
      ext; simp [value,coord_apply,mul_comm]
    funext x
    rw [he,d_coord_mul _ _ (value_smooth p),hp]
    simp [value,Derivation.leibniz, pderiv_X,Pi.single_apply,add_comm]
    split <;> simp

theorem euler {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) (x : Space) :
    R (value p) x = (l : ℂ) * value p x := by
  rw [R_eq]
  simp_rw [d_value]
  simpa [value,nsmul_eq_mul] using congrArg (eval (fun i => (x i : ℂ))) hp.sum_X_mul_pderiv

def spectralWeight (l : ℕ) : ℝ := (l : ℝ) * (l+1)
def lap (p : Poly) : Poly := ∑ i, pderiv i (pderiv i p)

theorem L_value {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) (x : Space) :
    L (value p) x = (spectralWeight l : ℂ) * value p x - value (lap p) x := by
  have h (i : I) : 2 * (x i : ℂ) * d i (value p) x - T i (d i (value p)) x =
      (2 + ((l-1:ℕ) : ℂ)) * ((x i : ℂ) * d i (value p) x) -
        value (pderiv i (pderiv i p)) x := by
    simp only [T,d_value,euler (hp.pderiv (i := i))]
    ring
  unfold L
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← R_eq, euler hp]
  simp only [value,lap,map_sum,spectralWeight,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_one]
  cases l <;> simp
  ring

private theorem lap_lower {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) :
    traceL2 (lap p) ∈ lower l := by
  rcases l with _ | _ | l
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp]
    simp [lap]
  · have hh (i : I) : pderiv i (pderiv i p) = 0 := by
      have he : (pderiv i p).IsHomogeneous 0 := hp.pderiv
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at he
      rw [he,pderiv_C]
    simp [lap,hh]
  · refine ⟨lap p, ?_,rfl⟩
    exact Submodule.sum_mem _ fun i _ => (hp.pderiv (i := i)).pderiv

theorem lift_L {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) :
    lift (L (value p)) (L_smooth (value_smooth p)).continuous =
      (spectralWeight l : ℂ) • traceL2 p - traceL2 (lap p) := by
  unfold lift traceL2
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, AlgHom.toLinearMap_apply,
    ← map_smul, ← map_sub]
  congr 1
  ext s
  rw [map_sub,map_smul]
  exact L_value hp s.val

private theorem L_preserves {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l) :
    lift (L (value p)) (L_smooth (value_smooth p)).continuous ∈ homogeneous l := by
  rw [lift_L hp]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ⟨p,hp,rfl⟩) (lower_le l (lap_lower hp))

theorem harmonic {l : ℕ} {p : Poly} (hp : p.IsHomogeneous l)
    (ho : traceL2 p ∈ (lower l)ᗮ) : lap p = 0 := by
  have hl := lap_lower hp
  have hh : (lap p).IsHomogeneous (l-1-1) :=
    Submodule.sum_mem (homogeneousSubmodule I ℂ (l-1-1)) fun i _ => (hp.pderiv (i := i)).pderiv
  apply trace_injective hh
  by_cases h : l < 2
  · interval_cases l <;> rw [lower,Submodule.mem_bot] at hl <;> exact hl
  have hm : lift (L (value (lap p))) (L_smooth (value_smooth (lap p))).continuous ∈ lower l := by
    rcases l with _ | _ | l
    · omega
    · omega
    · exact L_preserves hh
  have he := symmetric (value_smooth p) (value_smooth (lap p))
  rw [lift_L hp,inner_sub_left,inner_smul_left] at he
  change _ * ⟪traceL2 p, traceL2 (lap p)⟫_ℂ - ⟪traceL2 (lap p),traceL2 (lap p)⟫_ℂ =
      ⟪traceL2 p,_⟫_ℂ at he
  rw [Submodule.inner_left_of_mem_orthogonal hl ho,Submodule.inner_left_of_mem_orthogonal hm ho,
    mul_zero,zero_sub,neg_eq_zero] at he
  exact inner_self_eq_zero.mp he

end Spectrum

def basis (l : ℕ) : OrthonormalBasis (Fin (2*l+1)) ℂ (channel l) :=
  (stdOrthonormalBasis ℂ (channel l)).reindex (finCongr (channel_dimension l))

def Y (a : Label) : H := (channel a.1).subtypeₗᵢ (basis a.1 a.2)

theorem representative (a : Label) :
    ∃ p : Poly, p.IsHomogeneous a.1 ∧ lap p = 0 ∧ traceL2 p = Y a := by
  have h : Y a ∈ channel a.1 := (basis a.1 a.2).property
  obtain ⟨p,hp,he⟩ := h.2
  exact ⟨p,hp,harmonic (l := a.1) hp (he.symm ▸ h.1),he⟩

def solid (a : Label) := (representative a).choose
def wave (a : Label) : Space → ℂ := value (solid a)

theorem solid_spec (a : Label) :
    (solid a).IsHomogeneous a.1 ∧ lap (solid a) = 0 ∧ traceL2 (solid a) = Y a :=
  (representative a).choose_spec

theorem wave_smooth (a : Label) : ContDiff ℝ ∞ (wave a) := value_smooth _

theorem wave_lift (a : Label) : lift (wave a) (wave_smooth a).continuous = Y a :=
  (solid_spec a).2.2

theorem eigen (a : Label) :
    lift (L (wave a)) (L_smooth (wave_smooth a)).continuous = (spectralWeight a.1 : ℂ) • Y a := by
  unfold wave
  rw [lift_L (solid_spec a).1, (solid_spec a).2.1, (solid_spec a).2.2, map_zero, sub_zero]

theorem channel_orthogonal :
    OrthogonalFamily ℂ (fun l => ↥(channel l)) (fun l => (channel l).subtypeₗᵢ) := by
  intro l k hlk u v
  change ⟪u.val,v.val⟫_ℂ = 0
  obtain ⟨p,hp,hpu⟩ := u.property.2
  obtain ⟨q,hq,hqv⟩ := v.property.2
  have h₁ := harmonic (l := l) hp (show traceL2 p ∈ (lower l)ᗮ by rw [hpu]; exact u.property.1)
  have h₂ := harmonic (l := k) hq (show traceL2 q ∈ (lower k)ᗮ by rw [hqv]; exact v.property.1)
  have he := symmetric (value_smooth p) (value_smooth q)
  rw [lift_L (l := l) hp, lift_L (l := k) hq,h₁,h₂,map_zero,sub_zero,sub_zero,
    inner_smul_left, inner_smul_right,Complex.conj_ofReal] at he
  have hm : StrictMono spectralWeight := by
    intro x y h
    unfold spectralWeight
    exact_mod_cast (show x*(x+1) < y*(y+1) by nlinarith)
  rw [← hpu,← hqv]
  exact (mul_eq_mul_right_iff.mp he).resolve_left
    (fun h => hlk (hm.injective (Complex.ofReal_injective h)))

theorem Y_orthonormal : Orthonormal ℂ Y :=
  channel_orthogonal.orthonormal_sigma_orthonormal
    (α := fun l => Fin (2*l+1)) (v_family := fun l => ⇑(basis l))
    (fun l => (basis l).orthonormal)

theorem Y_complete : (Submodule.span ℂ (range Y)).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← channel_dense]
  apply Submodule.topologicalClosure_mono
  refine iSup_le fun l => ?_
  intro f hf
  have he := congrArg (channel l).subtype ((basis l).sum_repr ⟨f,hf⟩)
  rw [map_sum] at he
  change _ = f at he
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩, rfl⟩)

def harmonics : HilbertBasis Label ℂ H := HilbertBasis.mk Y_orthonormal Y_complete.ge

theorem wave_orthonormal (a b : Label) :
    (∫ s : Sphere, wave b s.val * conj (wave a s.val) ∂surface) = if a = b then 1 else 0 := by
  rw [← lift_inner (wave_smooth a).continuous (wave_smooth b).continuous, wave_lift, wave_lift]
  exact orthonormal_iff_ite.mp Y_orthonormal a b

theorem gradient_orthogonal (a b : Label) :
    gradientPair (wave a) (wave b) = if a = b then (spectralWeight a.1 : ℂ) else 0 := by
  rw [← green_lift (wave_smooth a) (wave_smooth b), eigen, wave_lift, inner_smul_left,
    orthonormal_iff_ite.mp Y_orthonormal,Complex.conj_ofReal]
  split <;> simp

def mass (g : Sphere → ℂ) := ∫ s, ‖g s‖^2 ∂surface
def angularEnergy (f : Space → ℂ) := ∫ s : Sphere, ∑ i, ‖T i f s.val‖^2 ∂surface
def coefficient (a : Label) (g : Sphere → ℂ) :=
  ∫ s, g s * conj (wave a s.val) ∂surface

end HydrogenAngular
end
end AtomicIonization.Unconditional
