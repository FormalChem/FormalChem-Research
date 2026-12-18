import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularS0

/-!
Complex spherical harmonics and the unit-charge Coulomb form in three dimensions.
The harmonic-polynomial method follows FormalChemPDE.OpenR3.HydrogenicCompleteness
and the indexing follows HydrogenicShells (Apache-2.0). We use orthogonal complements
of the lower homogeneous traces and derive Green's identity by rotating the sphere.
All reduced profiles extend smoothly through zero, where their value vanishes.
-/

namespace W4Ionization.Unconditional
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

private def turn (i j : I) (t : ℝ) (x : Space) :=
  x + ((Real.cos t - 1) * x i + Real.sin t * x j) • spaceDirections i +
    ((Real.cos t - 1) * x j - Real.sin t * x i) • spaceDirections j

private def rotation {i j : I} (hij : i ≠ j) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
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

private theorem sphere_div (i : I) (hf : ContDiff ℝ ∞ f) :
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

private theorem tangent_cancel (f : Space → ℂ) (s : Sphere) :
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

private theorem representative (a : Label) :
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

theorem gradient_self (f : Space → ℂ) :
    (gradientPair f f).re = angularEnergy f := by
  unfold gradientPair angularEnergy
  simp_rw [Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_sum]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem gradient_energy (a : Label) : angularEnergy (wave a) = spectralWeight a.1 := by
  rw [← gradient_self,gradient_orthogonal,ite_eq_left rfl,Complex.ofReal_re]

section Parseval

variable {u : Sphere → ℂ} {f : Space → ℂ}

def asL2 (u : Sphere → ℂ) (hu : Continuous u) : H :=
  ContinuousMap.toLp 2 surface ℂ ⟨u,hu⟩

theorem asL2_norm (hu : Continuous u) : ‖asL2 u hu‖^2 = mass u := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  unfold asL2
  rw [ContinuousMap.inner_toLp]
  change (∫ s, u s * conj (u s) ∂surface).re = mass u
  simp_rw [Complex.mul_conj, ← Complex.sq_norm]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  rfl

theorem coefficient_eq (a : Label) (hu : Continuous u) :
    coefficient a u = ⟪Y a, asL2 u hu⟫_ℂ := by
  rw [← wave_lift]
  exact (ContinuousMap.inner_toLp surface
    ⟨_,(wave_smooth a).continuous.comp continuous_subtype_val⟩ ⟨_, hu⟩).symm

private theorem norm_product (a : Label) (v : H) :
    (⟪v,Y a⟫_ℂ * ⟪Y a,v⟫_ℂ).re = ‖⟪Y a,v⟫_ℂ‖^2 := by
  rw [← inner_conj_symm v (Y a),mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem parseval (hu : Continuous u) :
    HasSum (fun a => ‖coefficient a u‖^2) (mass u) := by
  let v := asL2 u hu
  have h := (harmonics.hasSum_inner_mul_inner v v).mapL Complex.reCLM
  rw [← asL2_norm hu]
  simp_rw [fun a => coefficient_eq a hu]
  simpa only [Function.comp_def,Complex.reCLM_apply,harmonics,HilbertBasis.coe_mk,norm_product,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re,v] using h

theorem energy_parseval (hf : ContDiff ℝ ∞ f) :
    HasSum (fun a => spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2)
      (angularEnergy f) := by
  let v := lift f hf.continuous
  let w := lift (L f) (L_smooth hf).continuous
  have h := (harmonics.hasSum_inner_mul_inner w v).mapL Complex.reCLM
  have hw (a : Label) : ⟪w,Y a⟫_ℂ = (spectralWeight a.1 : ℂ) * ⟪v,Y a⟫_ℂ := by
    have he := symmetric hf (wave_smooth a)
    rw [wave_lift, eigen, inner_smul_right] at he
    exact he
  have he (a : Label) :
      (⟪w,Y a⟫_ℂ * ⟪Y a,v⟫_ℂ).re =
        spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2 := by
    rw [hw, mul_assoc,Complex.re_ofReal_mul, norm_product,
      coefficient_eq (u := fun s => f s.val) _ (hf.continuous.comp continuous_subtype_val)]
    rfl
  have hv : (⟪w,v⟫_ℂ).re = angularEnergy f := by
    rw [show ⟪w,v⟫_ℂ = gradientPair f f from green_lift hf hf,gradient_self]
  simpa only [Function.comp_def,Complex.reCLM_apply,harmonics,HilbertBasis.coe_mk,he,hv] using h

def below (M : ℕ) : Finset Label := (Finset.range M).sigma fun _ => Finset.univ

@[simp] theorem mem_below (a : Label) (M : ℕ) : a ∈ below M ↔ a.1 < M := by
  simp [below]

@[simp] theorem card_below (M : ℕ) : (below M).card = M^2 := by
  simp [below,Finset.card_sigma,shellCapacity]

theorem spin_capacity (M : ℕ) :
    Fintype.card (↥(below M) × Fin 2) = 2 * M^2 := by
  simp [mul_comm]

theorem weight_mono : Monotone spectralWeight := by
  intro l k h
  unfold spectralWeight
  gcongr

theorem poincare (M : ℕ) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ a : Label, a.1 < M → coefficient a (fun s => f s.val) = 0) :
    spectralWeight M * mass (fun s => f s.val) ≤ angularEnergy f := by
  refine hasSum_le (fun a => ?_)
    ((parseval (u := fun s => f s.val) (hf.continuous.comp continuous_subtype_val)).mul_left _) (energy_parseval hf)
  by_cases h : a.1 < M
  · simp [ho a h]
  exact mul_le_mul_of_nonneg_right (weight_mono (le_of_not_gt h)) (sq_nonneg _)

theorem poincare_attained (M : ℕ) :
    ∃ g : Space → ℂ, ContDiff ℝ ∞ g ∧ mass (fun s => g s.val) = 1 ∧
      (∀ a : Label, a.1 < M → coefficient a (fun s => g s.val) = 0) ∧
      angularEnergy g = spectralWeight M := by
  let b : Label := ⟨M,⟨0,by omega⟩⟩
  refine ⟨wave b,wave_smooth b,?_,?_,gradient_energy b⟩
  · have hu : Continuous (fun s : Sphere => wave b s.val) := (wave_smooth b).continuous.comp
      continuous_subtype_val
    rw [← asL2_norm hu]
    change ‖lift (wave b) (wave_smooth b).continuous‖^2 = 1
    rw [wave_lift,Y_orthonormal.1 b,one_pow]
  · intro a ha
    have h : a ≠ b := fun e => ha.ne (congrArg Sigma.fst e)
    exact (wave_orthonormal a b).trans (ite_eq_right h)

end Parseval

section Projections

variable {u : Sphere → ℂ} {f : Space → ℂ}

def residue (M : ℕ) (u : Sphere → ℂ) (s : Sphere) : ℂ :=
  u s - ∑ a ∈ below M, coefficient a u * wave a s.val

theorem wave_cont (a : Label) : Continuous (fun s : Sphere => wave a s.val) :=
  (wave_smooth a).continuous.comp continuous_subtype_val

theorem residue_cont (M : ℕ) (hu : Continuous u) : Continuous (residue M u) :=
  hu.sub (continuous_finsetSum _ fun a _ => continuous_const.mul (wave_cont a))

theorem coefficient_residue (a : Label) (M : ℕ) (hu : Continuous u) :
    coefficient a (residue M u) = if a.1 < M then 0 else coefficient a u := by
  have hw := wave_cont a
  have hi (b : Label) (_ : b ∈ below M) :
      Integrable (fun s : Sphere => coefficient b u * wave b s.val * conj (wave a s.val)) surface :=
    sphere_int ((continuous_const.mul (wave_cont b)).mul (continuous_star.comp hw))
  unfold residue
  rw [coefficient]
  simp only [sub_mul, Finset.sum_mul]
  rw [integral_sub (sphere_int (f := fun s : Sphere => u s * conj (wave a s.val))
      (hu.mul (continuous_star.comp hw)))
    (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  simp_rw [mul_assoc, integral_const_mul,wave_orthonormal]
  simp [coefficient,sub_ite]

private theorem sum_split {x y : Label → ℝ} {X Y : ℝ} (M : ℕ)
    (hx : HasSum x X) (hy : HasSum y Y)
    (he : ∀ a, y a = if a.1 < M then 0 else x a) :
    X = (∑ a ∈ below M, x a) + Y := by
  have h : HasSum (x - y) (∑ a ∈ below M, (x-y) a) :=
    hasSum_sum_of_ne_finset_zero fun a ha => by
      simp only [mem_below] at ha
      simp [he,ha]
  rw [← sub_eq_iff_eq_add, (hx.sub hy).unique h]
  exact Finset.sum_congr rfl fun a ha => by simp [he,(mem_below a M).mp ha]

theorem mass_split (M : ℕ) (hu : Continuous u) :
    mass u = (∑ a ∈ below M, ‖coefficient a u‖^2) + mass (residue M u) := by
  refine sum_split M (parseval hu) (parseval (residue_cont M hu)) fun a => ?_
  rw [coefficient_residue _ _ hu]
  split <;> simp

theorem angular_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    (∑ a ∈ below M, spectralWeight a.1 * ‖coefficient a (fun s => f s.val)‖^2) +
      spectralWeight M * mass (residue M (fun s => f s.val)) ≤ angularEnergy f := by
  let u : Sphere → ℂ := fun s => f s.val
  have hu : Continuous u := hf.continuous.comp continuous_subtype_val
  let x (a : Label) := spectralWeight a.1 * ‖coefficient a u‖^2
  let y (a : Label) := if a.1 < M then x a else 0
  have h : HasSum y (∑ a ∈ below M, x a) := by
    have hy : HasSum y (∑ a ∈ below M, y a) := hasSum_sum_of_ne_finset_zero
      fun a ha => ite_eq_right (mt (mem_below a M).mpr ha)
    rwa [Finset.sum_congr rfl (show ∀ a ∈ below M, y a = x a from
      fun a ha => ite_eq_left ((mem_below a M).mp ha))] at hy
  refine hasSum_le (fun a => ?_) (h.add
    ((parseval (residue_cont M hu)).mul_left (spectralWeight M))) (energy_parseval hf)
  change y a + spectralWeight M * ‖coefficient a (residue M u)‖^2 ≤ x a
  rw [coefficient_residue _ _ hu]
  unfold y
  split
  · simp
  · rename_i ha
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (weight_mono (le_of_not_gt ha)) (sq_nonneg _)

end Projections

section Rays

variable {f : Space → ℂ}

def slice (f : Space → ℂ) (r : ℝ) (s : Sphere) := f (r • s.val)
def velocity (f : Space → ℂ) (r : ℝ) (s : Sphere) := fderiv ℝ f (r • s.val) s.val
def amp (a : Label) (f : Space → ℂ) (r : ℝ) := coefficient a (slice f r)
def high (M : ℕ) (f : Space → ℂ) (s : Sphere) (r : ℝ) := residue M (slice f r) s

theorem slice_cont (hf : Continuous f) (r : ℝ) : Continuous (slice f r) :=
  hf.comp (continuous_subtype_val.const_smul r)

theorem velocity_cont (hf : ContDiff ℝ ∞ f) (r : ℝ) : Continuous (velocity f r) :=
  ((hf.continuous_fderiv (by simp)).comp
    (continuous_subtype_val.const_smul r)).clm_apply continuous_subtype_val

theorem amp_smooth (a : Label) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (amp a f) := by
  have h := Angular.smooth_integral isCompact_univ (μ := surface)
    (g := fun s => conj (wave a s.val)) (sphere_int (continuous_star.comp (wave_cont a))).integrableOn
    continuous_subtype_val (hf.comp (contDiff_fst.smul contDiff_snd :
      ContDiff ℝ ∞ (fun z : ℝ × Space => z.1 • z.2)))
  unfold amp coefficient slice
  simpa only [Measure.restrict_univ, smul_eq_mul, Function.comp_def,mul_comm]
    using! h

theorem amp_deriv (a : Label) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (amp a f) (coefficient a (velocity f r)) r := by
  let F : ℝ × Space → ℂ := fun z => f (z.1 • z.2)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_fst.smul contDiff_snd)
  have h := sphere_deriv (w := fun s => conj (wave a s.val)) (continuous_star.comp (wave_cont a)) hF r
  have he (s : Sphere) : Angular.firstPartial F (r,s.val) 1 = velocity f r s := by
    have hd : HasDerivAt (fun t : ℝ => (t,s.val)) (1,0) r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const _ _)
    have ht : HasDerivAt (fun t : ℝ => t • s.val) s.val r := by
      simpa using (hasDerivAt_id' r).smul_const s.val
    exact (((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hd).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht))
  simp_rw [he] at h
  unfold amp coefficient slice
  simpa only [F,mul_comm] using h

theorem high_smooth (M : ℕ) (hf : ContDiff ℝ ∞ f) (s : Sphere) :
    ContDiff ℝ ∞ (high M f s) :=
  (hf.comp (contDiff_id.smul contDiff_const)).sub
    (ContDiff.sum fun a _ => (amp_smooth a hf).mul contDiff_const)

theorem high_deriv (M : ℕ) (hf : ContDiff ℝ ∞ f) (s : Sphere) (r : ℝ) :
    HasDerivAt (high M f s) (residue M (velocity f r) s) r := by
  have ht : HasDerivAt (fun t : ℝ => t • s.val) s.val r := by
    simpa using (hasDerivAt_id' r).smul_const s.val
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r ht).sub
    (HasDerivAt.fun_sum (u := below M) (fun a _ => (amp_deriv a hf r).mul_const (wave a s.val))))

theorem slice_vanish (hc : HasCompactSupport f) :
    ∃ B : ℝ, ∀ r : ℝ, B < ‖r‖ → ∀ s : Sphere, slice f r s = 0 ∧ velocity f r s = 0 := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine ⟨B,fun r hr s => ?_⟩
  have hx : r • s.val ∉ tsupport f := by
    intro hm
    have hh := hB hm
    simp [norm_smul] at hh
    exact hr.not_ge (by simpa using hh)
  exact ⟨image_eq_zero_of_notMem_tsupport (f := f) hx,by simp [velocity,fderiv_of_notMem_tsupport ℝ hx]⟩

theorem amp_compact (a : Label) (hc : HasCompactSupport f) : HasCompactSupport (amp a f) := by
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) B) fun r hr => ?_
  have h : B < ‖r‖ := by simpa using hr
  simp [amp,coefficient,fun s => (hB r h s).1]

theorem high_compact (M : ℕ) (s : Sphere) (hc : HasCompactSupport f) :
    HasCompactSupport (high M f s) := by
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) B) fun r hr => ?_
  have h : B < ‖r‖ := by simpa using hr
  simp [high,residue,coefficient,fun s => (hB r h s).1]

def profile (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RadialTestComplex :=
  ⟨fun r => r • amp a f r, contDiff_id.smul (amp_smooth a hf),
    (amp_compact a hc).smul_left (f := id), by simp⟩

def tailProfile (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (s : Sphere) : RadialTestComplex :=
  ⟨fun r => r • high M f s r, contDiff_id.smul (high_smooth M hf s),
    (high_compact M s hc).smul_left (f := id), by simp⟩

theorem profile_eq (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℝ) :
    (profile a hf hc).val r = (r : ℂ) * ∫ s : Sphere, conj (wave a s.val) * f (r • s.val) ∂surface := by
  simp only [profile,Complex.real_smul,amp,coefficient,slice,mul_comm]

theorem decompose (M : ℕ) (f : Space → ℂ) (r : ℝ) (s : Sphere) :
    f (r • s.val) = (∑ a ∈ below M, amp a f r * wave a s.val) + high M f s r := by
  unfold high residue amp slice
  abel

theorem high_orthogonal (M : ℕ) (hf : Continuous f) (r : ℝ) (a : Label) (ha : a.1 < M) :
    (∫ s : Sphere, high M f s r * conj (wave a s.val) ∂surface) = 0 :=
  (coefficient_residue a M (slice_cont hf r)).trans (ite_eq_left ha)

end Rays

section Polar

abbrev dr : Measure ℝ := volume.restrict (Ioi 0)
abbrev product : Measure (Sphere × ℝ) := surface.prod dr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pull (g : Space → E) (p : Sphere × ℝ) := p.2^2 • g (p.2 • p.1.val)

theorem polar_data (g : Space → E) :
    (Integrable g ↔ Integrable (pull g) product) ∧
    (∫ x, g x) = ∫ p, pull g p ∂product := by
  let F : Sphere × Ioi (0 : ℝ) → E := fun z => g (z.2.val • z.1.val)
  have he : F ∘ homeomorphUnitSphereProd Space = g ∘ Subtype.val := by
    funext x
    exact congrArg g ((homeomorphUnitSphereProd_symm_apply_coe Space
      (homeomorphUnitSphereProd Space x)).symm.trans
      (congrArg Subtype.val ((homeomorphUnitSphereProd Space).symm_apply_apply x)))
  have hm := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hi := hm.integrable_comp_emb (g := F) (Homeomorph.measurableEmbedding _)
  rw [he,← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl,
    IntegrableOn,restrict_compl_singleton] at hi
  have h := hm.integral_comp (Homeomorph.measurableEmbedding _) F
  change (∫ x, (F ∘ homeomorphUnitSphereProd Space) x ∂_) = _ at h
  rw [he,Function.comp_def,integral_subtype_comap (measurableSet_singleton _).compl,
    restrict_compl_singleton] at h
  let j : Sphere × Ioi (0:ℝ) → Sphere × ℝ := Prod.map id Subtype.val
  let μ : Measure (Ioi (0:ℝ)) := Measure.comap Subtype.val volume
  have hj' : MeasurePreserving (Subtype.val : Ioi (0:ℝ) → ℝ) μ dr :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Ioi volume⟩
  have : SigmaFinite μ := SigmaFinite.of_map μ hj'.measurable.aemeasurable (by
    rw [hj'.map_eq]; infer_instance)
  have hj : MeasurePreserving j (surface.prod μ) product :=
    (MeasurePreserving.id surface).prod hj'
  have hb : MeasurableEmbedding j :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  rw [← hj.integrable_comp_emb (g := pull g) hb,← hj.integral_comp hb (pull g)]
  have hd : Measurable (fun t : Ioi (0:ℝ) => ENNReal.ofReal (t.val^2)) := by fun_prop
  have hd' : Measurable (fun z : Sphere × Ioi (0:ℝ) => Real.toNNReal (z.2.val^2)) := by fun_prop
  rw [show Module.finrank ℝ Space - 1 = 2 by simp [Space],Measure.volumeIoiPow,
    prod_withDensity_right hd] at hi h
  simp only [ENNReal.ofReal] at hi h
  rw [integrable_withDensity_iff_integrable_smul hd'] at hi
  rw [integral_withDensity_eq_integral_smul hd'] at h
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)] at hi h
  exact ⟨hi,h⟩

theorem polar_integral [CompleteSpace E] {g : Space → E} (hg : Integrable g) :
    (∫ x, g x) = ∫ r in Ioi (0:ℝ), r^2 • ∫ s : Sphere, g (r • s.val) ∂surface := by
  rw [(polar_data g).2,integral_prod_symm _ ((polar_data g).1.mp hg)]
  simp only [pull,integral_smul,dr]

theorem polar_integrable [CompleteSpace E] {g : Space → E} (hg : Integrable g) :
    Integrable (fun r : ℝ => r^2 • ∫ s : Sphere, g (r • s.val) ∂surface) dr := by
  simpa only [pull,integral_smul] using ((polar_data g).1.mp hg).integral_prod_right

end Polar

section Forms

-- This expression is definitionally equal to hydrogenFormComplex in the radial module.
def radialForm (l : ℕ) (u : ℝ → ℂ) :=
  ∫ r in Ioi (0:ℝ), ‖deriv u r‖^2 / 2 +
    (l * ((l : ℝ) + 1) / (2 * r^2) - 1/r) * ‖u r‖^2

def rayCost (l : ℕ) (p : ℝ → ℂ) (r : ℝ) :=
  r^2 / 2 * ‖deriv p r‖^2 + (spectralWeight l / 2 - r) * ‖p r‖^2

theorem rayCost_integrable (l : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) : Integrable (rayCost l p) dr := by
  have hv := hp.continuous
  have hd := hp.continuous_deriv (by simp)
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport (by unfold rayCost; fun_prop)
  refine HasCompactSupport.intro hc.isCompact fun r hr => ?_
  simp [rayCost,image_eq_zero_of_notMem_tsupport hr,deriv_of_notMem_tsupport hr]

theorem rayCost_form (l : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    (∫ r, rayCost l p r ∂dr) = radialForm l (fun r => r • p r) := by
  let B := fun r : ℝ => r/2 * ‖p r‖^2
  have hb : ContDiff ℝ 1 B := ((contDiff_id.div_const (2:ℝ)).mul (hp.norm_sq ℂ)).of_le (by simp)
  have hk : HasCompactSupport B := HasCompactSupport.intro hc.isCompact fun r hr => by
    simp [B,image_eq_zero_of_notMem_tsupport hr]
  have h := hk.integral_Ioi_deriv_eq hb 0
  rw [show B 0 = 0 by simp [B],neg_zero] at h
  have hi : Integrable (deriv B) dr :=
    ((hb.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv).integrableOn
  unfold radialForm
  conv_lhs => rw [← add_zero (∫ r, rayCost l p r ∂dr),← h,← integral_add
    (rayCost_integrable l hp hc) hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have hB : HasDerivAt B (1 / 2 * ‖p r‖^2 + r/2 * (2 * ⟪p r,deriv p r⟫_ℝ)) r :=
    ((hasDerivAt_id' r).div_const 2).mul hd.norm_sq
  have he : HasDerivAt (fun t : ℝ => t • p t) (r • deriv p r + (1:ℝ) • p r) r :=
    (hasDerivAt_id' r).smul hd
  rw [hB.deriv, he.deriv,one_smul,norm_add_sq_real,real_inner_smul_left,real_inner_comm (p r)]
  simp only [rayCost,spectralWeight,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change 0 < r at hr
  field_simp
  ring

def kinetic (f : Space → ℂ) (x : Space) := ∑ i, ‖d i f x‖^2
def potential (f : Space → ℂ) (x : Space) := ‖f x‖^2 / ‖x‖
def form (f : Space → ℂ) := (∫ x, kinetic f x) / 2 - ∫ x, potential f x

variable {f : Space → ℂ}

theorem kinetic_cont (hf : ContDiff ℝ ∞ f) : Continuous (kinetic f) :=
  continuous_finsetSum _ fun i _ => (d_smooth i hf).continuous.norm.pow 2

theorem kinetic_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (kinetic f) := by
  apply (kinetic_cont hf).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro hc.isCompact fun x hx => ?_
  simp [kinetic,d,fderiv_of_notMem_tsupport ℝ hx]

theorem potential_integrable (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (potential f) := by
  rw [(polar_data _).1]
  obtain ⟨B,hB⟩ := slice_vanish hc
  have h : Integrable (fun z : Sphere × ℝ => z.2 * ‖slice f z.2 z.1‖^2) product := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold slice; fun_prop)
    refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0:ℝ) B)) ?_
    rintro ⟨s,r⟩ hr
    have hl : B < ‖r‖ := by simpa using hr
    simp [(hB r hl s).1]
  refine h.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae (ae_restrict_mem (μ := volume)
    (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp [pull,potential,slice,norm_smul,abs_of_pos hz]
  field_simp

private theorem tangent_norm (f : Space → ℂ) (s : Sphere) :
    ∑ i, ‖T i f s.val‖^2 = kinetic f s.val - ‖R f s.val‖^2 := by
  have hs : ∑ i, (s.val i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,unit,one_pow]
  have h (i : I) : ‖T i f s.val‖^2 = ‖d i f s.val‖^2 -
      2 * ⟪s.val i • d i f s.val,R f s.val⟫_ℝ + (s.val i)^2 * ‖R f s.val‖^2 := by
    rw [T,← Complex.real_smul,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_left,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have he : ∑ i, s.val i • d i f s.val = R f s.val := by
    simp only [Complex.real_smul,← R_eq]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← sum_inner,he,
    ← Finset.sum_mul,hs,real_inner_self_eq_norm_sq]
  unfold kinetic
  ring

def stretch (f : Space → ℂ) (r : ℝ) (x : Space) := f (r • x)

theorem stretch_smooth (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (stretch f r) :=
  hf.comp ((contDiff_const (c := r)).smul contDiff_id)

private theorem tangent_stretch (hf : ContDiff ℝ ∞ f) (r : ℝ) (s : Sphere) :
    ∑ i, ‖T i (stretch f r) s.val‖^2 =
      r^2 * kinetic f (r • s.val) - r^2 * ‖velocity f r s‖^2 := by
  let A := r • ContinuousLinearMap.id ℝ Space
  have he (v : Space) : fderiv ℝ (stretch f r) s.val v = r • fderiv ℝ f (r • s.val) v := by
    change fderiv ℝ (f ∘ A) s.val v = _
    rw [fderiv_comp _ (hf.differentiable (by simp) _) A.differentiableAt, A.fderiv]
    exact map_smul (fderiv ℝ f (r • s.val)) r v
  rw [tangent_norm]
  simp only [kinetic,d,R,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum,velocity]

theorem kinetic_sphere (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    r^2 * (∫ s : Sphere, kinetic f (r • s.val) ∂surface) =
      angularEnergy (stretch f r) + r^2 * mass (velocity f r) := by
  have hi : Integrable (fun s : Sphere => r^2 * kinetic f (r • s.val)) surface :=
    sphere_int (continuous_const.mul ((kinetic_cont hf).comp (continuous_subtype_val.const_smul r)))
  have hj : Integrable (fun s : Sphere => r^2 * ‖velocity f r s‖^2) surface :=
    sphere_int (continuous_const.mul ((velocity_cont hf r).norm.pow 2))
  unfold angularEnergy mass
  simp_rw [tangent_stretch hf]
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,sub_add_cancel]

end Forms

section Integration

variable {f : Space → ℂ}

theorem high_cont (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Sphere × ℝ => high M f z.1 z.2) := by
  have h := hf.continuous
  change Continuous (fun z : Sphere × ℝ => f (z.2 • z.1.val) -
    ∑ a ∈ below M, amp a f z.2 * wave a z.1.val)
  exact (by fun_prop : Continuous (fun z : Sphere × ℝ => f (z.2 • z.1.val))).sub
    (continuous_finsetSum _ fun a _ =>
      ((amp_smooth a hf).continuous.comp continuous_snd).mul ((wave_cont a).comp continuous_fst))

theorem high_deriv_cont (M : ℕ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Sphere × ℝ => deriv (high M f z.1) z.2) := by
  have he (s : Sphere) (r : ℝ) : deriv (high M f s) r =
      velocity f r s - ∑ a ∈ below M, deriv (amp a f) r * wave a s.val := by
    rw [(high_deriv M hf s r).deriv]
    simp only [residue,fun a => (amp_deriv a hf r).deriv]
  simp_rw [he]
  have h := hf.continuous_fderiv (by simp)
  have hv : Continuous (fun z : Sphere × ℝ => velocity f z.2 z.1) := by
    unfold velocity
    fun_prop
  exact hv.sub (continuous_finsetSum _ fun a _ =>
    (((amp_smooth a hf).continuous_deriv (by simp)).comp continuous_snd).mul
      ((wave_cont a).comp continuous_fst))

theorem high_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {G : ℝ → ℂ → ℂ → ℝ} (hg : Continuous (fun z : ℝ × ℂ × ℂ => G z.1 z.2.1 z.2.2))
    (hz : ∀ r, G r 0 0 = 0) :
    Integrable (fun z : Sphere × ℝ => G z.2 (high M f z.1 z.2) (deriv (high M f z.1) z.2))
      product := by
  apply Continuous.integrable_of_hasCompactSupport
    (hg.comp (continuous_snd.prodMk ((high_cont M hf).prodMk (high_deriv_cont M hf))))
  obtain ⟨B,hB⟩ := slice_vanish hc
  refine HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0:ℝ) B)) ?_
  rintro ⟨s,r⟩ hr
  have hl : B < ‖r‖ := by simpa using hr
  change G r (high M f s r) (deriv (high M f s) r) = 0
  rw [(high_deriv M hf s r).deriv]
  simp [high,residue,coefficient,fun t => (hB r hl t).1,fun t => (hB r hl t).2,hz]

theorem high_cost_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z : Sphere × ℝ => rayCost M (high M f z.1) z.2) product :=
  high_integrable M hf hc
    (G := fun r u v => r^2 / 2 * ‖v‖^2 + (spectralWeight M / 2 - r) * ‖u‖^2)
    (by fun_prop) (by simp)

theorem high_mass_integrable (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun z : Sphere × ℝ => ‖z.2 • high M f z.1 z.2‖^2) product :=
  high_integrable M hf hc (G := fun r u _ => ‖r • u‖^2) (by fun_prop) (by simp)

theorem high_cost (M : ℕ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (∫ s : Sphere, rayCost M (high M f s) r ∂surface) =
      r^2/2 * mass (residue M (velocity f r)) +
      (spectralWeight M / 2 - r) * mass (residue M (slice f r)) := by
  have h₁ := residue_cont M (velocity_cont hf r)
  have h₂ := residue_cont M (slice_cont hf.continuous r)
  unfold rayCost mass
  simp_rw [fun s => (high_deriv M hf s r).deriv, high]
  rw [integral_add (sphere_int (by fun_prop)) (sphere_int (by fun_prop)),
    integral_const_mul,integral_const_mul]

theorem sphere_form_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (∑ a ∈ below M, rayCost a.1 (amp a f) r) +
      (∫ s : Sphere, rayCost M (high M f s) r ∂surface) ≤
      r^2 * (∫ s : Sphere, kinetic f (r • s.val) ∂surface) / 2 - r * mass (slice f r) := by
  have ha := angular_lower M (stretch_smooth hf r)
  change (∑ a ∈ below M, spectralWeight a.1 * ‖coefficient a (slice f r)‖^2) +
      spectralWeight M * mass (residue M (slice f r)) ≤ angularEnergy (stretch f r) at ha
  rw [kinetic_sphere hf, high_cost M hf, mass_split M (slice_cont hf.continuous r),
    mass_split M (velocity_cont hf r)]
  have he (a : Label) : rayCost a.1 (amp a f) r =
      r^2 / 2 * ‖coefficient a (velocity f r)‖^2 +
      (1/2 * (spectralWeight a.1 * ‖coefficient a (slice f r)‖^2) -
        r * ‖coefficient a (slice f r)‖^2) := by
    rw [rayCost,(amp_deriv a hf r).deriv,amp]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [ha]

theorem potential_sphere {r : ℝ} (hr : 0 < r) (f : Space → ℂ) :
    r^2 • (∫ s : Sphere, potential f (r • s.val) ∂surface) = r * mass (slice f r) := by
  simp [potential,norm_smul,abs_of_pos hr,integral_div,mass,slice]
  field_simp

theorem form_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑ a ∈ below M, radialForm a.1 (profile a hf hc).val) +
      (∫ s : Sphere, radialForm M (tailProfile M hf hc s).val ∂surface) ≤ form f := by
  have hi := kinetic_integrable hf hc
  have hj := potential_integrable hf.continuous hc
  have hk := high_cost_integrable M hf hc
  have hl (a : Label) (_ : a ∈ below M) := rayCost_integrable a.1 (amp_smooth a hf) (amp_compact a hc)
  have hL (a : Label) : radialForm a.1 (profile a hf hc).val =
      ∫ r, rayCost a.1 (amp a f) r ∂dr :=
    (rayCost_form _ (amp_smooth a hf) (amp_compact a hc)).symm
  have hH (s : Sphere) : radialForm M (tailProfile M hf hc s).val =
      ∫ r, rayCost M (high M f s) r ∂dr :=
    (rayCost_form _ (high_smooth M hf s) (high_compact M s hc)).symm
  simp_rw [hL,hH]
  rw [← integral_finsetSum _ hl, ← integral_prod _ hk, integral_prod_symm _ hk,
    ← integral_add (integrable_finsetSum _ hl) hk.integral_prod_right, form,
    polar_integral hi,polar_integral hj,← integral_div,
    ← integral_sub ((polar_integrable hi).div_const 2) (polar_integrable hj)]
  refine integral_mono_ae ((integrable_finsetSum _ hl).add hk.integral_prod_right)
    (((polar_integrable hi).div_const 2).sub (polar_integrable hj)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  rw [potential_sphere hr]
  exact sphere_form_lower M hf r

end Integration

section Spatial

variable {f : Space → ℂ} {u v : ℝ → ℂ}

/-- The radial input uses Lebesgue measure dr. The value at the origin is zero. -/
def orbital (a : Label) (u : ℝ → ℂ) (x : Space) :=
  (u ‖x‖ / (‖x‖ : ℂ)) * wave a (‖x‖⁻¹ • x)

theorem orbital_ray (a : Label) (u : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    orbital a u (r • s.val) = (u r / (r : ℂ)) * wave a s.val := by
  simp [orbital,norm_smul,abs_of_pos hr,inv_smul_smul₀ hr.ne']

theorem orbital_mem (a : Label) (hu : Measurable u)
    (hi : Integrable (fun r => ‖u r‖^2) dr) : MemLp (orbital a u) 2 volume := by
  have hw := (wave_smooth a).continuous
  have hm : Measurable (orbital a u) := by unfold orbital; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, (polar_data _).1]
  refine ((sphere_int ((wave_cont a).norm.pow 2)).mul_prod hi).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp only [pull,orbital_ray a u hz,smul_eq_mul,norm_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hz]
  field_simp
  exact mul_comm _ _

theorem orbital_test_mem (a : Label) (p : RadialTestComplex) :
    MemLp (orbital a p.val) 2 volume :=
  orbital_mem a p.property.1.continuous.measurable
    ((p.property.1.continuous.memLp_of_hasCompactSupport
      (μ := volume) (p := 2) p.property.2.1).norm.integrable_sq.integrableOn)

theorem orbital_pair (a b : Label) (hu : MemLp (orbital a u) 2 volume)
    (hv : MemLp (orbital b v) 2 volume) :
    (∫ x, conj (orbital a u x) * orbital b v x) =
      if a = b then ∫ r, conj (u r) * v r ∂dr else 0 := by
  have h : Integrable (fun x => conj (orbital a u x) * orbital b v x) :=
    OAI.Coulomb.integrable_star_mul hu hv
  rw [polar_integral h]
  have he (r : ℝ) (hr : 0 < r) :
      r^2 • (∫ s : Sphere, conj (orbital a u (r • s.val)) * orbital b v (r • s.val) ∂surface) =
        (conj (u r) * v r) * (if a = b then 1 else 0) := by
    have hh (s : Sphere) : conj (orbital a u (r • s.val)) * orbital b v (r • s.val) =
        (conj (u r) * v r / (r : ℂ)^2) * (wave b s.val * conj (wave a s.val)) := by
      rw [orbital_ray _ _ hr,orbital_ray _ _ hr,map_mul,map_div₀, Complex.conj_ofReal]
      ring
    simp_rw [hh]
    rw [integral_const_mul,wave_orthonormal,Complex.real_smul,Complex.ofReal_pow]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  refine (setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun {r} hr => he r hr)).trans ?_
  by_cases hab : a = b <;> simp [hab,dr]

theorem orbital_overlap (a : Label) (hu : MemLp (orbital a u) 2 volume)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, conj (orbital a u x) * f x) =
      ∫ r, conj (u r) * (profile a hf hc).val r ∂dr := by
  have h : Integrable (fun x => conj (orbital a u x) * f x) :=
    OAI.Coulomb.integrable_star_mul hu (hf.continuous.memLp_of_hasCompactSupport hc)
  rw [polar_integral h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  simp_rw [orbital_ray _ _ hr,map_mul,map_div₀,Complex.conj_ofReal,mul_assoc]
  rw [integral_const_mul,profile_eq,Complex.real_smul,Complex.ofReal_pow]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

def part (a : Label) (f : Space → ℂ) := orbital a (fun r => r • amp a f r)

def remainder (M : ℕ) (f : Space → ℂ) (x : Space) :=
  f x - ∑ a ∈ below M, part a f x

theorem spatial_decomposition (M : ℕ) (f : Space → ℂ) :
    f = (∑ a ∈ below M, part a f) + remainder M f := by
  funext x
  rw [Pi.add_apply,Finset.sum_apply,remainder]
  abel

theorem part_mem (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (part a f) 2 volume := orbital_test_mem a (profile a hf hc)

theorem remainder_mem (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (remainder M f) 2 volume :=
  (hf.continuous.memLp_of_hasCompactSupport hc).sub
    (memLp_finsetSum _ (fun a _ => part_mem a hf hc))

theorem part_ray (a : Label) (f : Space → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    part a f (r • s.val) = amp a f r * wave a s.val := by
  rw [part,orbital_ray _ _ hr,Complex.real_smul,mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

theorem remainder_ray (M : ℕ) (f : Space → ℂ) {r : ℝ} (hr : 0 < r) (s : Sphere) :
    remainder M f (r • s.val) = high M f s r := by
  unfold remainder
  simp_rw [part_ray _ _ hr]
  rfl

theorem part_orthogonal {a b : Label} (hab : a ≠ b) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (∫ x, conj (part a f x) * part b f x) = 0 :=
  (orbital_pair a b (orbital_test_mem a (profile a hf hc))
    (orbital_test_mem b (profile b hf hc))).trans (ite_eq_right hab)

theorem remainder_orthogonal (M : ℕ) (a : Label) (ha : a.1 < M)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, conj (part a f x) * remainder M f x) = 0 := by
  have h : Integrable (fun x => conj (part a f x) * remainder M f x) :=
    OAI.Coulomb.integrable_star_mul (part_mem a hf hc) (remainder_mem M hf hc)
  rw [polar_integral h]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  change 0 < r at hr
  simp_rw [part_ray _ _ hr,remainder_ray _ _ hr,map_mul,mul_assoc,
    mul_comm (conj (wave a _)) (high M f _ r)]
  rw [integral_const_mul,high_orthogonal M hf.continuous _ _ ha,mul_zero,smul_zero]

end Spatial

section Physical
variable {f : Space → ℂ}

theorem part_mass (a : Label) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖part a f x‖^2) = ∫ r, ‖(profile a hf hc).val r‖^2 ∂dr := by
  have h := orbital_pair a a (orbital_test_mem a (profile a hf hc))
    (orbital_test_mem a (profile a hf hc))
  rw [ite_eq_left rfl] at h
  simp only [Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem remainder_mass (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖remainder M f x‖^2) =
      ∫ s : Sphere, ∫ r, ‖(tailProfile M hf hc s).val r‖^2 ∂dr ∂surface := by
  rw [(polar_data _).2]
  refine Eq.trans ?_ (integral_prod _ (high_mass_integrable M hf hc))
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := surface)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  change 0 < z.2 at hz
  simp only [pull,smul_eq_mul,remainder_ray _ _ hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mass_decomposition (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) =
      (∑ a ∈ below M, ∫ r, ‖(profile a hf hc).val r‖^2 ∂dr) +
      (∫ x, ‖remainder M f x‖^2) := by
  have h (a : Label) (_ : a ∈ below M) :
      Integrable (fun r => ‖(profile a hf hc).val r‖^2) dr :=
    (((profile a hf hc).property.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (profile a hf hc).property.2.1).norm.integrable_sq).integrableOn
  have hi := (remainder_mem M hf hc).norm.integrable_sq
  have hj := (hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq
  rw [polar_integral hj,polar_integral hi,← integral_finsetSum _ h,← integral_add
    (integrable_finsetSum _ h) (polar_integrable hi)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  simp only [remainder_ray M f hr,smul_eq_mul,profile,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.mul_sum,← mul_add]
  exact congrArg (r^2 * ·) (mass_split M (slice_cont hf.continuous r))

theorem spatial_mass (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) =
      (∑ a ∈ below M, ∫ x, ‖part a f x‖^2) + (∫ x, ‖remainder M f x‖^2) := by
  simp_rw [fun a => part_mass a hf hc]
  exact mass_decomposition M hf hc

-- Complete the square before integrating in the direction variable.
theorem ray_lower (M : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ r : ℝ, ‖r • p r‖^2 ∂dr) ≤
      radialForm M (fun r => r • p r) := by
  let k := (M : ℝ)+1
  let B := fun r : ℝ => (r^2 / k - M*r)/2 * ‖p r‖^2
  have hs : ContDiff ℝ 1 B := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => (r^2 / k - M*r)/2) := by fun_prop
    exact (h.mul (hp.norm_sq ℂ)).of_le (by simp)
  have hb : HasCompactSupport B := HasCompactSupport.intro hc.isCompact fun r hr => by
    simp [B,image_eq_zero_of_notMem_tsupport hr]
  have h := hb.integral_Ioi_deriv_eq hs 0
  rw [show B 0 = 0 by simp [B],neg_zero] at h
  have hi : Integrable (deriv B) dr :=
    ((hs.continuous_deriv le_rfl).integrable_of_hasCompactSupport hb.deriv).integrableOn
  have hm : Integrable (fun r : ℝ => ‖r • p r‖^2) dr :=
    (((continuous_id.smul hp.continuous).memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (hc.smul_left (f := id))).norm.integrable_sq).integrableOn
  rw [← rayCost_form M hp hc, ← integral_const_mul]
  conv_rhs => rw [← add_zero (∫ r, rayCost M p r ∂dr),← h,← integral_add
    (rayCost_integrable M hp hc) hi]
  refine integral_mono (hm.const_mul _) ((rayCost_integrable M hp hc).add hi) fun r => ?_
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have hB : HasDerivAt B ((2*r/k - M)/2 * ‖p r‖^2 +
      (r^2 / k - M*r)/2 * (2 * ⟪p r,deriv p r⟫_ℝ)) r := by
    have h₁ : HasDerivAt (fun t : ℝ => (t^2/k-M*t)/2) ((2*r/k-M)/2) r := by
      simpa using ((((hasDerivAt_id' r).pow 2).div_const k).sub
        ((hasDerivAt_id' r).const_mul (M : ℝ))).div_const 2
    exact h₁.mul hd.norm_sq
  have hsq := sq_nonneg ‖(r/k-M) • p r + r • deriv p r‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right] at hsq
  change -(1 / (2 * k^2)) * ‖r • p r‖^2 ≤ rayCost M p r + deriv B r
  rw [hB.deriv]
  simp only [rayCost,spectralWeight,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hsq ⊢
  have hk' : 0 < k := by unfold k; positivity
  field_simp at hsq ⊢
  unfold k at hsq ⊢
  linarith only [hsq]

theorem remainder_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖remainder M f x‖^2) ≤
      ∫ s : Sphere, radialForm M (tailProfile M hf hc s).val ∂surface := by
  have hi := (high_mass_integrable M hf hc).integral_prod_left
  have hj := (high_cost_integrable M hf hc).integral_prod_left
  have he (s : Sphere) : radialForm M (tailProfile M hf hc s).val =
      ∫ r, rayCost M (high M f s) r ∂dr :=
    (rayCost_form _ (high_smooth M hf s) (high_compact M s hc)).symm
  rw [remainder_mass M hf hc,← integral_const_mul]
  simp_rw [he]
  refine integral_mono (hi.const_mul _) hj fun s => ?_
  exact (ray_lower M (high_smooth M hf s) (high_compact M s hc)).trans_eq (he s)

theorem hydrogen_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑ a ∈ below M, radialForm a.1 (profile a hf hc).val) +
      -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖remainder M f x‖^2) ≤ form f :=
  (add_le_add le_rfl (remainder_lower M hf hc)).trans (form_lower M hf hc)

end Physical

/-- Summing the radial inequalities leaves exactly the losses from the low channels. -/
theorem projected {f : Space → ℂ} (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (loss : Label → ℝ)
    (h : ∀ a ∈ below M, -(1 / (2 * ((M : ℝ)+1)^2)) *
      (∫ r, ‖(profile a hf hc).val r‖^2 ∂dr) ≤ radialForm a.1 (profile a hf hc).val + loss a) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖f x‖^2) ≤
      form f + ∑ a ∈ below M, loss a := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at hh
  rw [mass_decomposition M hf hc,mul_add,Finset.mul_sum]
  linarith only [hh,hydrogen_lower M hf hc]

theorem form_eq {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    form f = (∑ i, ∫ x, ‖lineDeriv ℝ f x (spaceDirections i)‖^2) / 2 -
      ∫ x, ‖f x‖^2 / ‖x‖ := by
  have h (i : I) (_ : i ∈ Finset.univ) : Integrable (fun x => ‖d i f x‖^2) :=
    (((d_smooth i hf).continuous.memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (hc.fderiv_apply ℝ (spaceDirections i))).norm.integrable_sq)
  unfold form kinetic potential
  rw [integral_finsetSum _ h]
  have he (x : Space) (i : I) : lineDeriv ℝ f x (spaceDirections i) = d i f x :=
    (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp only [he]

end HydrogenAngular

end
end W4Ionization.Unconditional

