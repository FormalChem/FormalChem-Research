module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularP1.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace MultiLevel
open SecondPeriod (ChannelBounds OccupationBounds occupationLower)
variable {index : ℝ → ℕ → ℝ → ℕ∞} {β θ : ℚ} {ell : ℕ} {levels : List ℚ}
private theorem at_offset (hb : ChannelBounds index β θ ell levels) (i : ℕ) :
    index β ell (θ + offset θ levels i) ≤ i := by
  unfold offset
  split
  · rename_i h
    have hi : i < (levels.zipIdx).length := by simpa
    have H := hb.1 _ (List.getElem_mem hi)
    rw [List.getElem_zipIdx] at H
    simpa using H
  rename_i h
  rw [add_zero]
  exact hb.2.1.trans (by exact_mod_cast le_of_not_gt h)

section Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →ₗ[ℂ] E} {d : ℕ} {B : OrthonormalBasis (Fin d) ℂ E} {ev : Fin d → ℝ}
  {Q : RadialTestComplex → ℝ} {R : E →ₗ[ℂ] RadialTestComplex}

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

/-- Finite-dimensional min-max in increasing eigenvalue order. -/
theorem eigen_bound (hB : ∀ i, T (B i) = (ev i : ℂ) • B i)
    (hm : Monotone ev) (i : Fin d) {w t : ℝ} (hw : 0 < w)
    (hQ : negIndexComplex Q ≤ (i.val : ℕ∞))
    (hR : ∀ x, w * Q (R x) = (⟪x,T x⟫_ℂ).re - t*‖x‖^2) :
    t ≤ ev i := by
  classical
  by_contra! hlt
  let j : Fin (i.val+1) → Fin d := Fin.castLE i.isLt
  have hj : Function.Injective j := Fin.castLE_injective _
  let P : (Fin (i.val+1) → ℂ) →ₗ[ℂ] E :=
    { toFun := fun x => ∑ k, x k • B (j k)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have hP : Function.Injective P := by
    intro x y h
    funext k
    have he (z) : ⟪B (j k),P z⟫_ℂ = z k :=
      (B.orthonormal.comp j hj).inner_right_sum z (Finset.mem_univ k)
    rw [← he x,h,he y]
  have hneg (x) (hx : x ≠ 0) : Q (R (P x)) < 0 := by
    apply neg_of_mul_neg_right _ hw.le
    rw [hR,sub_neg,spectral_diagonal hB]
    refine lt_of_le_of_lt (b := ev i * ‖P x‖^2) ?_
      (mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr
        (fun h => hx (hP (h.trans (map_zero P).symm))))))
    rw [← B.sum_sq_norm_inner_right (P x),Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases le_or_gt k i with hki | hki
    · exact mul_le_mul_of_nonneg_right (hm hki) (sq_nonneg _)
    have hz : ⟪B k,P x⟫_ℂ = 0 := by
      have hne (l) : k ≠ j l := (lt_of_le_of_lt
        (show j l ≤ i from Nat.le_of_lt_succ l.isLt) hki).ne'
      change ⟪B k,∑ l, x l • B (j l)⟫_ℂ = 0
      simp only [inner_sum,inner_smul_right,B.orthonormal.inner_eq_zero (hne _),
        mul_zero,Finset.sum_const_zero]
    simp [hz]
  have hz := hR 0
  simp only [map_zero,inner_zero_left,Complex.zero_re,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left hw.ne'
  let A := R.comp P
  have ha : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact (hneg x hn).ne ((congrArg Q hx).trans h0)
  have hn : ∀ x : LinearMap.range A, x ≠ 0 → Q x.val < 0 := by
    rintro ⟨_,x,rfl⟩ hx
    apply hneg
    rintro rfl
    exact hx (Subtype.ext (map_zero A))
  have he : (Module.finrank ℂ (LinearMap.range A) : ℕ∞) ≤ negIndexComplex Q :=
    le_iSup_of_le (LinearMap.range A) (le_iSup_of_le (inferInstance :
      FiniteDimensional ℂ (LinearMap.range A)) (le_iSup_of_le hn le_rfl))
  rw [LinearMap.finrank_range_of_inj ha,Module.finrank_pi,Fintype.card_fin] at he
  exact (Nat.not_succ_le_self i.val) (by exact_mod_cast he.trans hQ)

theorem finite_occupation [FiniteDimensional ℂ E] (hT : T.IsSymmetric)
    {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (hb : ChannelBounds index β θ ell levels)
    (Q : ℝ → RadialTestComplex → ℝ)
    (hQ : ∀ t, negIndexComplex (Q t) ≤ index β ell t)
    (hR : ∀ t x, w * Q t (R x) = (⟪x,T x⟫_ℂ).re - t*‖x‖^2)
    {ι : Type} (s : Finset ι) (f : ι → E)
    (hp : ∀ e : E, ‖e‖ = 1 → ∑ m ∈ s, ‖⟪e,f m⟫_ℂ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, ((⟪f m,T (f m)⟫_ℂ).re - θ*‖f m‖^2) := by
  classical
  generalize hd : Module.finrank ℂ E = d
  let b := (hT.eigenvectorBasis hd).reindex Fin.revPerm.symm
  let l := fun i => hT.eigenvalues hd (Fin.revPerm i)
  have he (i) : T (b i) = (l i : ℂ) • b i := by
    simp only [b,l,OrthonormalBasis.reindex_apply, Equiv.symm_symm,hT.apply_eigenvectorBasis]
    rfl
  have hmono : Monotone l :=
    fun _ _ hij => hT.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)
  have hl (i : Fin d) : θ + offset θ levels i.val ≤ l i :=
    eigen_bound he hmono i hw ((hQ _).trans (at_offset hb i.val)) (hR _)
  have hx (x : E) : (∑ i, offset θ levels i.val * ‖⟪b i,x⟫_ℂ‖^2) ≤
      (⟪x,T x⟫_ℂ).re - θ*‖x‖^2 := by
    rw [spectral_diagonal he,← b.sum_sq_norm_inner_right x,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hl i]) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (offset_sum hb d) hμ)
    (le_trans ?_ (Finset.sum_le_sum fun m _ => hx (f m)))
  rw [Finset.sum_mul,Finset.sum_comm (s := s)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left (hp (b i) (b.orthonormal.norm_eq_one _)) (offset_nonpos hb _)

end Spectral

open Occupation
open OAI.Coulomb (inner_toLp_complex norm_toLp_sq_complex integrable_star_mul)
open scoped ComplexConjugate

def rays : Submodule ℂ (ℝ → ℂ) where
  carrier := {p | ContDiff ℝ ∞ p ∧ HasCompactSupport p}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := by
    rintro p q ⟨hp,hc⟩ ⟨hq,hd⟩
    exact ⟨hp.add hq,hc.add hd⟩
  smul_mem' := by
    rintro a p ⟨hp,hc⟩
    exact ⟨hp.const_smul a,hc.comp_left (g := (a • ·)) (smul_zero a)⟩

abbrev Ray := ↥rays

def rayMap {b : ℝ} (hb : 0 < b) : Ray →ₗ[ℂ] RadialTestComplex where
  toFun p := Angular.rayTest hb p.val p.property.1 p.property.2
  map_add' p q := Subtype.ext (funext fun r => smul_add _ (p.val r) (q.val r))
  map_smul' a p := Subtype.ext (funext fun r => smul_comm _ a (p.val r))

section Pairing
variable {S : ℝ → ℝ}

def densityPair (ell : ℕ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) (r : ℝ) : ℂ :=
  (r^2*(β+r^2)/2 : ℝ) • ⟪deriv p.val r,deriv q.val r⟫_ℂ +
  (r^3/2 : ℝ) • (⟪deriv p.val r,q.val r⟫_ℂ + ⟪p.val r,deriv q.val r⟫_ℂ) +
  (r^2*S r-Z*β*r + ell*((ell:ℝ)+1)/2*(β+r^2)) • ⟪p.val r,q.val r⟫_ℂ

private theorem pair_int (ell : ℕ) (Z β : ℝ) (hS : Continuous S) (p q : Ray) :
    IntegrableOn (densityPair ell Z β S p q) (Set.Ioi 0) := by
  apply Integrable.integrableOn
  apply Continuous.integrable_of_hasCompactSupport
  · have h1 := p.property.1.continuous
    have h2 := q.property.1.continuous
    have h3 := p.property.1.continuous_deriv (by simp)
    have h4 := q.property.1.continuous_deriv (by simp)
    unfold densityPair
    fun_prop
  refine HasCompactSupport.intro (p.property.2.isCompact.union
    p.property.2.deriv.isCompact) ?_
  intro x hx
  rw [Set.mem_union,not_or] at hx
  simp [densityPair,image_eq_zero_of_notMem_tsupport hx.1,
    image_eq_zero_of_notMem_tsupport hx.2]

def pairing (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) : ℂ :=
  w • ∫ r in Set.Ioi 0, densityPair ell Z β S p q r

private theorem pairing_conj (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) :
    conj (pairing ell w Z β S p q) = pairing ell w Z β S q p := by
  simp only [pairing,Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Complex.real_smul,map_add,map_mul,Complex.conj_ofReal,
    inner_conj_symm,add_comm]

private theorem pairing_add (ell : ℕ) (w : ℝ) (Z β : ℝ) (hS : Continuous S) (p q u : Ray) :
    pairing ell w Z β S p (q+u) = pairing ell w Z β S p q + pairing ell w Z β S p u := by
  unfold pairing
  rw [← smul_add,← integral_add (pair_int ell Z β hS p q) (pair_int ell Z β hS p u)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_add,Pi.add_apply,deriv_add
    (q.property.1.differentiable (by simp) r) (u.property.1.differentiable (by simp) r),
    inner_add_right,smul_add]
  abel

private theorem pairing_smul (ell : ℕ) (w : ℝ) (Z β : ℝ) (S : ℝ → ℝ) (p q : Ray) (a : ℂ) :
    pairing ell w Z β S p (a • q) = a • pairing ell w Z β S p q := by
  unfold pairing
  rw [smul_comm a,← integral_smul (𝕜 := ℂ) a]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [densityPair,Submodule.coe_smul_of_tower,Pi.smul_apply,deriv_const_smul a
    (q.property.1.differentiable (by simp) r),inner_smul_right]
  simp only [Complex.real_smul,smul_eq_mul]
  ring

private theorem pairing_diag (ell : ℕ) (w : ℝ) (Z : ℝ) {β : ℝ} (hβ : 0 < β) (hS : Continuous S)
    (p : Ray) : (pairing ell w Z β S p p).re =
      w * radialFormComplex Z β S ell 0 (rayMap hβ p) := by
  change _ = w * radialFormComplex Z β S ell 0 (Angular.rayTest hβ p.val p.property.1 p.property.2)
  rw [Angular.radialForm_eq_rayEnergy hβ Z hS,pairing,Complex.real_smul,Complex.re_ofReal_mul,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm (pair_int ell Z β hS p p)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have h (u v : ℂ) : (⟪u,v⟫_ℂ).re = ⟪u,v⟫_ℝ := (real_inner_eq_re_inner ℂ u v).symm
  simp only [Complex.reCLM_apply,densityPair,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,h,
    real_inner_self_eq_norm_sq,real_inner_comm (deriv p.val r) (p.val r),
    Angular.rayEnergy,Angular.rayKinetic]
  ring

private theorem riesz_operator (ell : ℕ) (w : ℝ) (Z β : ℝ) (hS : Continuous S) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (j : W →ₗ[ℂ] Ray)
    [FiniteDimensional ℂ W] :
    ∃ T : W →ₗ[ℂ] W, T.IsSymmetric ∧ ∀ p q : W, ⟪T p,q⟫_ℂ = pairing ell w Z β S (j p) (j q) := by
  classical
  let B (p : W) : W →ₗ[ℂ] ℂ :=
    { toFun := fun q => pairing ell w Z β S (j p) (j q)
      map_add' := fun q u => by simp only [map_add,pairing_add ell w Z β hS]
      map_smul' := fun a q => by simp only [map_smul, RingHom.id_apply,pairing_smul] }
  let functional (p : W) : StrongDual ℂ W := by exact (B p).toContinuousLinearMap
  let A (p : W) := (InnerProductSpace.toDual ℂ W).symm (functional p)
  have hA (p q : W) : ⟪A p,q⟫_ℂ = pairing ell w Z β S (j p) (j q) :=
    by unfold A; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hB (p q : W) : ⟪p,A q⟫_ℂ = pairing ell w Z β S (j p) (j q) := by
    rw [← inner_conj_symm, hA, pairing_conj]
  let T : W →ₗ[ℂ] W :=
    { toFun := A
      map_add' := fun q u => ext_inner_left ℂ fun p => by
        simp only [inner_add_right,hB,map_add]
        exact pairing_add ell w Z β hS (j p) (j q) (j u)
      map_smul' := fun a q => ext_inner_left ℂ fun p => by
        simp only [RingHom.id_apply,inner_smul_right,hB,map_smul]
        exact pairing_smul ell w Z β S (j p) (j q) a }
  exact ⟨T,fun p q => (hA p q).trans (hB p q).symm,hA⟩

end Pairing
variable {S : ℝ → ℝ} {Z : ℝ} {ι : Type} {n N : ℕ} {u : FormVector (n+1)}

theorem projected_occupation (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hb : ChannelBounds (screenedIndex Z S) β θ ell levels)
    {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 < w)
    (A : Profile →ₗ[ℂ] OneL2) (ha : Function.Injective A)
    (F : Profile → Space → ℂ) (J : Profile →ₗ[ℂ] Ray)
    (hF : ∀ p, ‖A p‖^2 = ∫ x, ‖F p x‖^2)
    (hid : ∀ t p, w * radialFormComplex Z β S ell t (rayMap hβ (J p)) =
      Angular.shifted Z β S t (F p))
    (s : Finset ι) (v : ι → Profile)
    (hp : ∀ p, ‖A p‖ = 1 → ∑ m ∈ s, ‖⟪A p,A (v m)⟫_ℂ‖^2 ≤ μ) :
    deficit θ levels * μ ≤ ∑ m ∈ s, Angular.shifted Z β S θ (F (v m)) := by
  classical
  obtain ⟨Y,hY⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have hy (p) : Y (A p) = p := DFunLike.congr_fun hY p
  let W := Submodule.span ℂ (Set.range fun m : s => A (v m.val))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hw' : W ≤ LinearMap.range A :=
    Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩; exact ⟨_,rfl⟩)
  have hA (x : W) : A (Y x.val) = x.val := by
    obtain ⟨p,hp⟩ := hw' x.property
    rw [← hp,hy]
  let j := J.comp (Y.comp W.subtype)
  let R := (rayMap hβ).comp j
  obtain ⟨T,hT,hB⟩ := riesz_operator ell w Z β hS j
  have he (x : W) : (⟪x,T x⟫_ℂ).re = qBetaScreened Z β S (F (Y x.val)) := by
    rw [← hT x x,hB,pairing_diag ell w Z hβ hS]
    change w * radialFormComplex Z β S ell 0 (rayMap hβ (J (Y x.val))) = _
    rw [hid,Angular.shifted,zero_mul,sub_zero]
  have hn (x : W) : ‖x‖^2 = ∫ y, ‖F (Y x.val) y‖^2 := by
    rw [← hF,hA]
    rfl
  have hR (t) (x : W) : w * radialFormComplex Z β S ell t (R x) =
      (⟪x,T x⟫_ℂ).re - t*‖x‖^2 := by
    rw [he,hn]
    exact hid t _
  let g (m : ι) : W := if h : m ∈ s then
    ⟨A (v m),Submodule.subset_span ⟨⟨m,h⟩,rfl⟩⟩ else 0
  have hg (m) (hm : m ∈ s) : (g m).val = A (v m) := by simp [g,hm]
  have hp' (x : W) (hx : ‖x‖ = 1) : ∑ m ∈ s, ‖⟪x,g m⟫_ℂ‖^2 ≤ μ := by
    refine le_trans (le_of_eq ?_) (hp (Y x.val) (by rw [hA]; exact hx))
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hA,← hg m hm]
    rfl
  refine (finite_occupation hT hμ hw hb (radialFormComplex Z β S ell)
    (fun _ => le_rfl) hR s g hp').trans_eq ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [he,hn,hg m hm,hy]
  rfl

def sRay : Profile →ₗ[ℂ] Ray where
  toFun p := ⟨p.val,p.property.1,p.property.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartesianRay : Profile →ₗ[ℂ] Ray where
  toFun p := ⟨Angular.pRay p,Angular.pRay_smooth p,Angular.pRay_compact p⟩
  map_add' p q := Subtype.ext (funext fun r => smul_add r (p.val r) (q.val r))
  map_smul' a p := Subtype.ext (funext fun r => smul_comm r a (p.val r))

theorem p_mem (i : Fin 3) (p : Profile) : MemLp (Angular.pSpatial i p) 2 volume :=
  (Angular.p_wave i p).value.memLp_of_hasCompactSupport (Angular.p_wave i p).compact

def pEmbed (i : Fin 3) : Profile →ₗ[ℂ] OneL2 where
  toFun p := (p_mem i p).toLp (Angular.pSpatial i p)
  map_add' p q := by
    have h : Angular.pSpatial i (p+q) = Angular.pSpatial i p + Angular.pSpatial i q :=
      funext fun x => smul_add (x i) (p.val ‖x‖) (q.val ‖x‖)
    apply Lp.ext
    refine (p_mem i (p+q)).coeFn_toLp.trans ?_
    rw [h]
    exact ((p_mem i p).coeFn_toLp.add (p_mem i q).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm
  map_smul' a p := by
    have h : Angular.pSpatial i (a • p) = a • Angular.pSpatial i p :=
      funext fun x => smul_comm (x i) a (p.val ‖x‖)
    apply Lp.ext
    refine (p_mem i (a • p)).coeFn_toLp.trans ?_
    rw [h]
    exact ((p_mem i p).coeFn_toLp.const_smul a).symm.trans (Lp.coeFn_smul _ _).symm

theorem p_injective (i : Fin 3) : Function.Injective (pEmbed i) := by
  intro p q he
  have ha : Angular.pSpatial i p =ᵐ[volume] Angular.pSpatial i q :=
    (p_mem i p).coeFn_toLp.symm.trans ((show pEmbed i p =ᵐ[volume] pEmbed i q by rw [he]).trans
      (p_mem i q).coeFn_toLp)
  have hv := ((Angular.p_wave i p).value.ae_eq_iff_eq (μ := volume) (Angular.p_wave i q).value).mp ha
  have hh : Angular.pRay p = Angular.pRay q := by
    funext r
    have hw : ‖spaceDirections i‖ = 1 := by simp [spaceDirections]
    have h := congrFun hv (r • spaceDirections i)
    rw [Angular.pSpatial_ray i p hw,Angular.pSpatial_ray i q hw] at h
    simpa [spaceDirections] using h
  apply Subtype.ext
  apply (p.property.1.continuous.ae_eq_iff_eq (μ := volume) q.property.1.continuous).mp
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by rw [ae_iff]; simp] with r hr
  exact smul_right_injective ℂ hr (congrFun hh r)

theorem p_mass (i : Fin 3) (p : Profile) : ‖pEmbed i p‖^2 = ∫ x, ‖Angular.pSpatial i p x‖^2 :=
  norm_toLp_sq_complex (p_mem i p)

theorem p_project_pair (i : Fin 3) (p : Profile) {f : Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ⟪pEmbed i p,pEmbed i (Angular.pProject i hf hc)⟫_ℂ =
      ∫ x, star (Angular.pSpatial i p x) * f x := by
  let P := Angular.pProject i hf hc
  have hm := hf.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  refine (inner_toLp_complex (p_mem i p) (p_mem i P)).trans ?_
  rw [Angular.polar_integral (integrable_star_mul (p_mem i p) (p_mem i P)),
    Angular.polar_integral (integrable_star_mul (p_mem i p) hm)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h (g : Space → ℂ) :
      (∫ z in Angular.angles, star (Angular.pSpatial i p (r • Angular.omegaVec z)) *
        g (r • Angular.omegaVec z)) = star (Angular.pRay p r) * Angular.moment i g r := by
    rw [Angular.moment,← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz => ?_
    rw [Angular.pSpatial_ray i p (show ‖Angular.omegaVec z‖ = 1 from Angular.unitVec_norm hz.1 _)]
    simp only [Angular.coord,Complex.real_smul,map_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [h,h,Angular.pSpatial_moment]
  simp only [↓reduceIte]
  rw [show Angular.pRay P = _ from
    Angular.pProject_ray i hf hc,Angular.pAvg,smul_smul,mul_inv_cancel₀ Angular.pWeight_pos.ne',one_smul]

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

private lemma chopped_mem {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1)) :
    MemLp (chopped i u) 2 (siteMeasure.prod (sitesMeasure n)) :=
  (joint_mem hu.1 hc).comp_measurePreserving (splitParticle_mp i).symm

private theorem site_pair {f g : Site → ℂ} (hf : MemLp f 2 siteMeasure)
    (hg : MemLp g 2 siteMeasure) :
    (∑ s, ∫ x, star (f (s,x)) * g (s,x)) = ∫ z, star (f z) * g z ∂siteMeasure := by
  rw [integral_prod _ (integrable_star_mul hf hg),integral_count]

open Angular (pSpatial)

def oneSpin (j : Fin 3) (p : Profile) (σ : Fin 2) (z : Site) : ℂ :=
  if z.1 = σ then pSpatial j p z.2 else 0

private lemma spin_mem (j : Fin 3) (p : Profile) (σ : Fin 2) : MemLp (oneSpin j p σ) 2 siteMeasure := by
  have hv : Continuous (pSpatial j p) := (Angular.p_wave j p).value
  have hc (s : Fin 2) : Continuous (fun x => oneSpin j p σ (s,x)) := by
    by_cases h : s = σ <;> simp [oneSpin,h,hv,continuous_const]
  have hm : Measurable (oneSpin j p σ) := measurable_from_prod_countable_right fun s =>
    (hc s).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.aestronglyMeasurable.norm.pow 2)).mpr
  refine ⟨Measure.ae_count_iff.mpr fun s => ?_,integrable_count_iff.mpr Summable.of_finite⟩
  by_cases h : s = σ
  · simpa only [oneSpin, h,ite_true,Pi.pow_apply] using (p_mem j p).norm.integrable_sq
  simp [oneSpin,h]

private lemma spin_norm (j : Fin 3) (p : Profile) (σ : Fin 2) :
    (∫ z, ‖oneSpin j p σ z‖^2 ∂siteMeasure) = ‖pEmbed j p‖^2 := by
  rw [integral_prod _ (spin_mem j p σ).norm.integrable_sq,integral_count,p_mass,
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

theorem p_spin_bound (j : Fin 3) {u : FormVector (n+1)} (hu : SobolevFermion u)
    (hc : ∀ s, Continuous (u.value s)) (i : Fin (n+1))
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (s : Finset ι) (σ : Fin 2)
    (p : Profile) (hp : ‖pEmbed j p‖ = 1) :
    ∑ m ∈ s, ‖∫ x, star (pSpatial j p x) * slice i u (e m) (σ,x)‖^2 ≤
      formMass u / ((n+1 : ℕ) : ℝ) := by
  refine le_trans (le_of_eq ?_) (finite_slice_pauli hu hc i he s (spin_mem j p σ)
    (by rw [spin_norm,hp,one_pow]))
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold slice
  rw [← site_pair (spin_mem j p σ)
    (OAI.Coulomb.fiberContract_memLp (Lp.memLp (e m)) (chopped_mem hu hc i)),
    Finset.sum_eq_single σ]
  · simp [oneSpin]
  · intro s _ hs
    simp [oneSpin,hs]
  simp

variable {s p : List ℚ}

theorem finite_spin (hβ : 0 < (β:ℝ)) (hS : Continuous S)
    (hs : ChannelBounds (screenedIndex Z S) β θ 0 s)
    (hp : ChannelBounds (screenedIndex Z S) β θ 1 p)
    (h₂ : ∀ v, 0 ≤ radialFormComplex Z β S 2 θ v)
    (h : SmoothState u) (i : Fin (n+1)) (σ : Fin 2)
    {e : ι → TailL2 n} (he : Orthonormal ℂ e) (t : Finset ι) :
    θ * (∑ m ∈ t, ∫ x, ‖sliceFn i u.value (e m) σ x‖^2) +
      (deficit θ s + 3 * deficit θ p) * (formMass u / ((n+1 : ℕ) : ℝ)) ≤
      ∑ m ∈ t, qBetaScreened Z β S (sliceFn i u.value (e m) σ) := by
  let f := fun m => sliceFn i u.value (e m) σ
  have H (m) := h.slice_regular i (e m) σ
  let μ := formMass u / ((n+1 : ℕ) : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (formMass_nonneg u) (by positivity)
  have h0 : deficit θ s * μ ≤ ∑ m ∈ t, Angular.shifted Z β S θ (Angular.radialPart (f m)) := by
    refine projected_occupation hβ hS hs hμ (show 0 < 4*Real.pi by positivity)
      embed embed_injective spatial sRay profile_mass (fun τ q =>
        Angular.radial_identity_profile hβ Z hS τ q.property.1 q.property.2.1)
      t (fun m => project (H m).1 (H m).2.1) ?_
    intro q hq
    refine le_trans (le_of_eq ?_) (spin_bound h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (project_pair q (H m).1 (H m).2.1)
  have h1 (j : Fin 3) : deficit θ p * μ ≤
      ∑ m ∈ t, Angular.shifted Z β S θ (Angular.pPart j (H m).1 (H m).2.1) := by
    refine projected_occupation hβ hS hp hμ Angular.pWeight_pos (pEmbed j)
      (p_injective j) (pSpatial j) cartesianRay (p_mass j)
      (fun τ q => Angular.p_radial_identity hβ Z hS τ j q)
      t (fun m => Angular.pProject j (H m).1 (H m).2.1) ?_
    intro q hq
    refine le_trans (le_of_eq ?_) (p_spin_bound j h.sobolev (fun s => (h.smooth s).continuous)
      i he t σ q hq)
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z : ℂ => ‖z‖^2)
      (p_project_pair j q (H m).1 (H m).2.1)
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h3
  have ha := add_le_add h0 h3
  rw [← Finset.sum_add_distrib] at ha
  have H' := ha.trans (Finset.sum_le_sum (s := t) fun m _ =>
    Angular.sp_lower hβ hS h₂ (H m).1 (H m).2.1)
  simp only [Angular.shifted,Finset.sum_sub_distrib,← Finset.mul_sum] at H'
  unfold μ at H'
  linarith

section Series

/- The scalar Parseval and gradient expansions in RealPauliOccupation are
private. Keep the signed energy as a difference of convergent series so that
the finite estimates can use a common set of tail indices. -/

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

private lemma fragment_regular (i : Fin (n+1))
    {v : Spins (n+1) → Configuration (n+1) → ℂ}
    (hv : ∀ s, ContDiff ℝ ∞ (v s)) (hc : ∀ s, HasCompactSupport (v s))
    (σ : Fin 2) (s : Spins n) :
    ContDiff ℝ ∞ (fragment i v σ s) ∧ HasCompactSupport (fragment i v σ s) :=
  ⟨(hv _).comp (insertSpace i).contDiff,(hc _).comp_homeomorph (insertSpace i).toHomeomorph⟩

lemma row_mem (i : Fin (n+1))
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

variable [Countable ι]

/-- Integrate one nonnegative Parseval identity at a time. -/
theorem weighted_parseval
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

lemma weighted_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem mass_series (h : SmoothState u) (i : Fin (n+1))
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

def K (β : ℝ) (a : Fin 3) (x : Space) (g d : ℂ) :=
  (Real.sqrt (β + ‖x‖^2) : ℂ) * d + ((x a / Real.sqrt (β + ‖x‖^2) : ℝ) : ℂ) * g

def correction (β : ℝ) (a : Fin 3) (x : Space) :=
  (x a)^2 / (β+‖x‖^2)

def weightedGradient (u : FormVector (n+1)) (β : ℝ) (i : Fin (n+1)) (a : Fin 3)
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

theorem energy_series (h : SmoothState u) (i : Fin (n+1))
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

end Series
end MultiLevel
end
end AtomicIonization.Unconditional
