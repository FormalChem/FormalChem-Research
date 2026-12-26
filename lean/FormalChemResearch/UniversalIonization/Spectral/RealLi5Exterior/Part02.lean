module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi5Exterior.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace AtomicIonization.Unconditional
set_option maxHeartbeats 1000000
open Li5Exterior
namespace Li5Exterior
structure Region where
  R : ℝ
  lam : ℝ
  σ : ℝ
  hR : 0 < R
  hl : 0 < lam

namespace Region
variable (p : Region)

def coeff (r : ℝ) := (-(r - p.R)⁻¹ + r⁻¹ + p.lam) / r

def coeffDeriv (r : ℝ) :=
  ((1 / (r - p.R)^2 - 1/r^2) * r - (-(r - p.R)⁻¹ + r⁻¹ + p.lam)) / r^2

def field (x : Space) : Space := p.coeff ‖x‖ • x

def smoothField (x : Space) : Space :=
  Real.smoothTransition (400000000 * (‖x‖ - (p.R + eps/4))) • p.field x

theorem smoothField_zero {x : Space} (hx : ‖x‖ ≤ (p.R + eps/4)) : p.smoothField x = 0 := by
  rw [smoothField, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem smoothField_eq {x : Space} (hx : (p.R + eps/2) ≤ ‖x‖) : p.smoothField x = p.field x := by
  rw [smoothField, Real.smoothTransition.one_of_one_le (by unfold eps at hx ⊢; linarith), one_smul]

theorem smoothField_smooth : ContDiff ℝ ∞ p.smoothField := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ‖x‖ < (p.R + eps/4)
  · apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact p.smoothField_zero (le_of_lt hy)
  have hr : 0 < ‖x‖ := by linarith [p.hR, show 0 < eps by norm_num [eps]]
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x :=
    contDiffAt_id.norm ℝ (norm_pos_iff.mp hr)
  have hc : ContDiffAt ℝ ∞ (fun y : Space => p.coeff ‖y‖) x := by
    have hd : ‖x‖ - p.R ≠ 0 := by linarith [p.hR, show 0 < eps by norm_num [eps]]
    exact ((((hn.sub contDiffAt_const).inv hd).neg.add
      (hn.inv hr.ne')).add contDiffAt_const).div hn hr.ne'
  have ht : ContDiffAt ℝ ∞ (fun y : Space => Real.smoothTransition (400000000 * (‖y‖ - (p.R + eps/4)))) x :=
    (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (contDiffAt_const.mul (hn.sub contDiffAt_const))
  exact ht.smul (hc.smul contDiffAt_id)

private lemma coeff_hasDerivAt {r : ℝ} (hr : p.R < r) :
    HasDerivAt p.coeff (p.coeffDeriv r) r := by
  have h : r ≠ 0 := (p.hR.trans hr).ne'
  have hd : r - p.R ≠ 0 := (sub_pos.mpr hr).ne'
  have hi := hasDerivAt_id r
  have hh := (((((hi.sub_const (p.R)).inv hd).neg.add (hi.inv h)).add_const
    (p.lam : ℝ)).div hi h)
  convert hh using 1
  · rfl
  change p.coeffDeriv r = ((-(-1 / (r - p.R)^2) + -1 / r^2) * r -
    (-(r - p.R)⁻¹ + r⁻¹ + p.lam) * 1) / r^2
  unfold coeffDeriv
  ring

def divergence (B : Space → Space) (x : Space) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun y => B y a) x (EuclideanSpace.single a 1)

private lemma field_diagonal (a : Fin 3) {x : Space} (hx : p.R < ‖x‖) :
    fderiv ℝ (fun y => p.field y a) x (EuclideanSpace.single a 1) =
      p.coeff ‖x‖ + p.coeffDeriv ‖x‖ / ‖x‖ * (x a)^2 := by
  have hr : 0 < ‖x‖ := p.hR.trans hx
  have hn := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hn
  have hd := (p.coeff_hasDerivAt hx).comp_hasFDerivAt x hn
  have hh := ((EuclideanSpace.proj a).hasFDerivAt (x := x)).mul hd
  have he : (fun y => p.field y a) = (EuclideanSpace.proj a : Space → ℝ) *
      (p.coeff ∘ fun y : Space => ‖y‖) := by
    funext y
    exact mul_comm _ _
  rw [he, hh.fderiv]
  have hsing : (EuclideanSpace.single a (1 : ℝ)) a = 1 := by simp
  simp only [add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, EuclideanSpace.proj, PiLp.proj_apply, hsing,
    Function.comp_apply, nsmul_eq_mul]
  push_cast
  ring

theorem field_identity {x : Space} (hx : p.R < ‖x‖) :
    (1/2 : ℝ) * (divergence p.field x - ‖p.field x‖ ^ 2) =
      p.lam / (‖x‖ - p.R) - p.lam^2 / 2 := by
  have hr : 0 < ‖x‖ := p.hR.trans hx
  have hd := sub_pos.mpr hx
  unfold divergence
  simp_rw [fun a => p.field_diagonal a hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate_sq, field, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  unfold coeff coeffDeriv
  generalize ‖x‖ - p.R = y at hd ⊢
  field_simp
  ring

theorem smoothField_identity {x : Space} (hx : (p.R + eps/2) < ‖x‖) :
    (1/2 : ℝ) * (divergence p.smoothField x - ‖p.smoothField x‖ ^ 2) =
      p.lam / (‖x‖ - p.R) - p.lam^2 / 2 := by
  have he : divergence p.smoothField x = divergence p.field x := by
    apply Finset.sum_congr rfl; intro a _
    have he' : (fun y => p.smoothField y a) =ᶠ[𝓝 x] fun y => p.field y a := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      rw [p.smoothField_eq (le_of_lt hy)]
    rw [he'.fderiv_eq]
  rw [he, p.smoothField_eq hx.le]
  exact p.field_identity (by linarith [p.hR, show 0 < eps by norm_num [eps]])

def liftField {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) : ℝ :=
  p.smoothField (x i) a

private lemma liftField_smooth {N : ℕ} (i : Fin N) (a : Fin 3) :
    ContDiff ℝ ∞ (p.liftField i a) :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp (p.smoothField_smooth.comp (electronProjection i).contDiff)

private lemma liftField_derivative {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) :
    fderiv ℝ (p.liftField i a) x (direction i a) =
      fderiv ℝ (fun z => p.smoothField z a) (x i) (EuclideanSpace.single a 1) := by
  have hd : ContDiff ℝ ∞ (fun z => p.smoothField z a) :=
    (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp p.smoothField_smooth
  change fderiv ℝ ((fun z => p.smoothField z a) ∘ electronProjection i) x _ = _
  rw [(((hd.differentiable (by simp)) (electronProjection i x)).hasFDerivAt.comp x
    (electronProjection i).hasFDerivAt).fderiv]
  simp [electronProjection, direction]

def remainder {N : ℕ} (f : Configuration N → ℂ) (i : Fin N) (a : Fin 3)
    (x : Configuration N) : ℝ :=
  ‖fderiv ℝ f x (direction i a)‖ ^ 2 -
    (fderiv ℝ (p.liftField i a) x (direction i a) - p.liftField i a x ^ 2) * ‖f x‖ ^ 2

private lemma remainder_integral {N : ℕ} {f : Configuration N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin N) (a : Fin 3) :
    Integrable (p.remainder f i a) ∧ 0 ≤ ∫ x, p.remainder f i a x := by
  let v := direction i a
  let b := p.liftField i a
  have hb : ContDiff ℝ ∞ b := p.liftField_smooth i a
  have ik : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2) :=
    ((smooth_derivative_continuous hf v).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc v))
  have hq : Continuous (fun x => ‖f x‖ ^ 2) := hf.continuous.norm.pow 2
  have ib : Integrable (fun x => b x ^ 2 * ‖f x‖ ^ 2) :=
    ((hb.continuous.pow 2).mul hq).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have idb : Integrable (fun x => fderiv ℝ b x v * ‖f x‖ ^ 2) :=
    (((hb.continuous_fderiv (by simp)).clm_apply continuous_const).mul hq
      ).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have he : p.remainder f i a = fun x =>
      ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2 - fderiv ℝ b x v * ‖f x‖ ^ 2 := by
    funext x
    unfold remainder
    dsimp [b, v]
    ring
  rw [he]
  refine ⟨(ik.add ib).sub idb, ?_⟩
  have hp : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2) := ik.add ib
  rw [integral_sub hp idb, integral_add ik ib, ← square_completion_integral hf hc hb v]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma remainder_sum {N : ℕ} (f : Configuration N → ℂ) (i : Fin N)
    (x : Configuration N) :
    (∑ a, p.remainder f i a x) = (∑ a, ‖fderiv ℝ f x (direction i a)‖ ^ 2) -
      (divergence p.smoothField (x i) - ‖p.smoothField (x i)‖ ^ 2) * ‖f x‖ ^ 2 := by
  simp only [remainder, liftField_derivative, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← sum_coordinate_sq (p.smoothField (x i))]
  rfl

def credit (z : Space) := (1/2 : ℝ) * (divergence p.smoothField z - ‖p.smoothField z‖^2)

def fee := p.lam^2/2 + p.lam*(p.σ-1)^2/p.R

def cost (m : ℕ) (Z : ℝ) :=
  m * p.fee + score m (Z - p.lam*p.σ^2) / p.R

private lemma radial (Z : ℝ) {z : Space} (hz : p.R + eps/2 < ‖z‖) :
    -p.fee + -((Z-p.lam*p.σ^2)/‖z‖) ≤ p.credit z + -(Z/‖z‖) := by
  have hr : p.R < ‖z‖ := by linarith [show 0 < eps by norm_num [eps]]
  have hh := sub_pos.mpr hr
  have hp := p.hR.trans hr
  have hR := p.hR
  rw [credit, p.smoothField_identity hz]
  unfold fee
  field_simp
  linarith only [mul_nonneg p.hl.le (sq_nonneg ((p.σ-1)*‖z‖ - p.σ*p.R))]

private lemma regional {s : Finset (Fin 5)} {x : Configuration 5}
    (Z : ℝ) (hx : Function.Injective x) (hr : ∀ i ∈ s, p.R + eps/2 < ‖x i‖) :
    -p.cost s.card Z ≤ (∑ i ∈ s, p.credit (x i)) + potential s x Z := by
  have hm : s.card ≤ 5 := by simpa using Finset.card_le_univ s
  have ht := potential_lower hm p.hR hx (fun i hi => by
    linarith [hr i hi, show 0 < eps by norm_num [eps]]) (Z-p.lam*p.σ^2)
  have hs := Finset.sum_le_sum fun i hi => p.radial Z (hr i hi)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hs
  unfold potential at ht ⊢
  rw [neg_div] at ht
  unfold cost
  linarith only [ht, hs]

private lemma check_cost {m : ℕ} {Z A : ℝ}
    (h : ∀ i : ℕ, i ≤ m → (Z - p.lam*p.σ^2) * i - dValues i ≤ (A-m*p.fee)*p.R) :
    p.cost m Z ≤ A := by
  rw [cost, add_comm, ← le_sub_iff_add_le, div_le_iff₀ p.hR]
  exact Finset.sup'_le _ _ fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end Region

def a : ℝ := 2918153/5000000
def one : Region :=
  ⟨23/20 - eps, 3051831/5000000, 17019211/10000000, by norm_num [eps], by norm_num⟩
def vacant : Region :=
  ⟨a - eps, 249547/250000, 15825731/10000000, by norm_num [a, eps], by norm_num⟩
def occupied : Region :=
  ⟨2 - eps, 1/2, 2, by norm_num [eps], by norm_num⟩
def screen := occupied.R/(occupied.R+2)
def localCost : ℝ := 499999996850000005/79999999400000001

lemma one_cost : one.cost 5 3 ≤ 197339/50000 := by
  refine le_trans (b := 1512932275191596217081/383333330000000000000) ?_ (by norm_num)
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [one, Region.fee, eps, dValues]

private lemma vacant_cost : vacant.cost 5 3 ≤ localCost := by
  refine le_trans (b := 91191924528056446711/14590764750000000000) ?_ (by norm_num [localCost])
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [vacant, a, Region.fee, eps, dValues]

private lemma occupied_cost : occupied.cost 4 (3-screen) ≤ localCost-9/2 := by
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [occupied, screen, Region.fee, eps, dValues, localCost]

abbrev X := Configuration 5
abbrev I := Fin 5
abbrev State := X → ℂ

def gradSq (f : State) (i : I) (x : X) :=
  ∑ a, ‖fderiv ℝ f x (direction i a)‖^2

def density (f : State) (x : X) :=
  (1/2 : ℝ) * (∑ i, gradSq f i x) + potential Finset.univ x 3 * ‖f x‖^2

def PositiveIntegral (g : X → ℝ) :=
  Integrable g ∧ 0 ≤ ∫ x, g x

private lemma sum_pos {α : Type} (s : Finset α) {g : α → X → ℝ}
    (h : ∀ i, PositiveIntegral (g i)) : PositiveIntegral (fun x => ∑ i ∈ s, g i x) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_nonneg fun i _ => (h i).2

/- Each spin component carries a remainder with nonnegative integral.
The components need no exchange symmetry. Only their sum is compared
with the density of the original fermionic form. -/
def Lower (f : State) (E : ℝ) :=
  ∃ g : X → ℝ, PositiveIntegral g ∧ ∀ x : X, Function.Injective x →
    E * ‖f x‖^2 + g x ≤ density f x

variable {f : State}

private lemma outer_remainder (p : Region) (s : Finset I)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : X → ℝ, PositiveIntegral g ∧ ∀ x, g x =
      1/2 * (∑ i ∈ s, gradSq f i x) - (∑ i ∈ s, p.credit (x i)) * ‖f x‖^2 := by
  have ht := sum_pos s (fun i => sum_pos Finset.univ (fun j => p.remainder_integral hf hc i j))
  refine ⟨_, ⟨ht.1.const_mul (1/2 : ℝ), ?_⟩, ?_⟩
  · rw [integral_const_mul]
    exact mul_nonneg (by norm_num) ht.2
  intro x
  simp_rw [Region.remainder_sum, Region.credit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold gradSq
  ring

lemma all_outer (p : Region) {C : ℝ} (hC : p.cost 5 3 ≤ C)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, f x ≠ 0 → ∀ i, p.R + eps/2 < ‖x i‖) : Lower f (-C) := by
  obtain ⟨g,hg,he⟩ := outer_remainder p Finset.univ hf hc
  refine ⟨g,hg,fun x hx => ?_⟩
  rw [he, density]
  by_cases hz : f x = 0
  · simp [hz]
  have h := p.regional (s := Finset.univ) 3 hx (fun i _ => hs x hz i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith only [mul_le_mul_of_nonneg_right ((neg_le_neg hC).trans h) (sq_nonneg ‖f x‖)]

private lemma nuclear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (P : E →L[ℝ] Space) (v : Fin 3 → E)
    (hv : ∀ j, P (v j) = EuclideanSpace.single j 1) :
    Integrable (fun x => ‖u x‖^2 / ‖P x‖) := by
  apply linear_coulomb_integrable P v hv (g := fun j x => fderiv ℝ u x (v j))
    (hu.continuous.memLp_of_hasCompactSupport hc)
  · exact fun j => (smooth_derivative_continuous hu _).memLp_of_hasCompactSupport
      (compact_derivative hc _)
  exact fun _ _ hφ hcφ => smooth_weak_gradient hu hc hφ hcφ _

private lemma hydrogen {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    0 ≤ ∫ x, (1/2 : ℝ) * (∑ j, ‖fderiv ℝ u x (spaceDirections j)‖^2) -
      3 * (‖u x‖^2 / ‖x‖) + 9/2 * ‖u x‖^2 := by
  have h := hydrogen_projected_gap_scaled (show (0 : ℝ) < 3 by norm_num) 0 hu hc
  have hm := (hu.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq
  have hn : Integrable (fun x => ‖u x‖^2 / ‖x‖) :=
    nuclear hu hc (ContinuousLinearMap.id ℝ Space) spaceDirections (fun _ => rfl)
  have hi (j : Fin 3) : Integrable (fun x => ‖fderiv ℝ u x (spaceDirections j)‖^2) :=
    ((smooth_derivative_continuous hu _).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc _))
  have ht := (integrable_finsetSum Finset.univ fun j _ => hi j).const_mul (1/2 : ℝ)
  have hsum := integral_add (ht.sub (hn.const_mul 3)) (hm.const_mul (9/2 : ℝ))
  simp only [Pi.sub_apply] at hsum
  rw [hsum,
    integral_sub ht (hn.const_mul 3), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hi j]
  have e (x v) := (hu.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
  norm_num [hydrogenEnergy, hydrogenQuadratic, e] at h
  linarith only [h]

def innerError (f : State) (i : I) (x : X) :=
  1/2 * gradSq f i x - 3 * (‖f x‖^2/‖x i‖) + 9/2 * ‖f x‖^2

private lemma inner_positive (i : I) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    PositiveIntegral (innerError f i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => Space) i
  have hp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => Space) i).symm
  have hn : Integrable (fun x => ‖f x‖^2 / ‖x i‖) :=
    nuclear hf hc (electronProjection i) (direction i) (fun j => by simp [electronProjection,direction])
  have ht : Integrable (gradSq f i) := integrable_finsetSum _ fun j _ =>
    ((smooth_derivative_continuous hf _).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc _))
  have hi : Integrable (innerError f i) := ((ht.const_mul _).sub (hn.const_mul _)).add
    ((hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_sq hc) |>.const_mul _)
  refine ⟨hi, ?_⟩
  have hj := (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  simp only [Function.comp_def] at hj
  rw [← hp.integral_comp', Measure.volume_eq_prod, integral_prod_symm _ hj]
  apply integral_nonneg
  intro y
  let P := ContinuousLinearMap.single ℝ (fun _ : I => Space) i
  let u := fun z : Space => e.symm (z,y)
  have eu (z) : u z i = z := by simp [u,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hu : u = fun z => P z + u 0 := by
    funext z j
    by_cases h : j = i
    · simp [h,eu,P]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [u,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,P,Fin.succAbove_ne]
  have hd (z) : HasFDerivAt u P z := by
    rw [hu]
    exact P.hasFDerivAt.add_const _
  have hs : ContDiff ℝ ∞ (f ∘ u) := hf.comp (by rw [hu]; exact P.contDiff.add contDiff_const)
  have hk : HasCompactSupport (f ∘ u) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply i))
    intro z hz
    exact ⟨u z,subset_tsupport _ hz,eu z⟩
  refine (hydrogen hs hk).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
  change _ = innerError f i (u z)
  dsimp only
  rw [innerError, gradSq, eu, ((hf.differentiable (by simp) (u z)).hasFDerivAt.comp z (hd z)).fderiv]
  rfl

private lemma screened (i : I) (x : X) (hx : Function.Injective x) (hi : ‖x i‖ ≤ 2)
    (ho : ∀ j, j ≠ i → occupied.R < ‖x j‖) :
    potential (Finset.univ.erase i) x (3-screen) - 3/‖x i‖ ≤ potential Finset.univ x 3 := by
  have he := insert_energy i (Finset.notMem_erase i Finset.univ) x 3
  rw [Finset.insert_erase (Finset.mem_univ i)] at he
  rw [he, single, neg_mul, mul_one_div]
  have h (j) (hj : j ∈ Finset.univ.erase i) :
      -((3-screen)/‖x j‖) ≤ -(3/‖x j‖) + 1/‖x i - x j‖ := by
    have hji := (Finset.mem_erase.mp hj).1
    have hr := ho j hji
    have hR := occupied.hR
    have hp := hR.trans hr
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hji.symm))
    rw [sub_div]
    have hl : screen / ‖x j‖ ≤ 1/‖x i - x j‖ := by
      unfold screen
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le (x i) (x j)) hR.le]
    linarith only [hl]
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at ht
  unfold potential
  linarith only [ht]

private lemma one_inner (i : I) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, f x ≠ 0 → ‖x i‖ ≤ 2 ∧ ∀ j, j ≠ i → occupied.R + eps/2 < ‖x j‖) :
    Lower f (-localCost) := by
  let s := Finset.univ.erase i
  obtain ⟨g,hg,he⟩ := outer_remainder occupied s hf hc
  have hi := inner_positive i hf hc
  refine ⟨fun x => g x + innerError f i x, ⟨hg.1.add hi.1, ?_⟩, fun x hx => ?_⟩
  · rw [integral_add hg.1 hi.1]
    exact add_nonneg hg.2 hi.2
  have ht : (∑ j ∈ s, gradSq f j x) + gradSq f i x = ∑ j, gradSq f j x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  dsimp only
  rw [he, innerError, density, ← ht]
  by_cases hz : f x = 0
  · simp [hz]; linarith
  obtain ⟨hix,ho⟩ := hs x hz
  have hr := occupied.regional (s := s) (3-screen) hx
    (fun j hj => ho j (Finset.mem_erase.mp hj).1)
  rw [show s.card = 4 by simp [s]] at hr
  have hp := screened i x hx hix (fun j hj => by linarith [ho j hj, show 0 < eps by norm_num [eps]])
  have ha : -localCost + 9/2 - 3/‖x i‖ ≤
      (∑ j ∈ s, occupied.credit (x j)) + potential Finset.univ x 3 := by
    change potential s x (3-screen) - 3/‖x i‖ ≤ _ at hp
    linarith only [hr,hp,occupied_cost]
  have hw := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖f x‖)
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc (3 : ℝ)] at hw
  linarith only [hw]

/- A flat-ended angular interpolation. Its derivative has a constant plateau
of length 2-a-2ε. The remaining space allows for the support of the convolution. -/
def c : ℝ := 2 - 3*eps/4
def width : ℝ := 2-a-2*eps
def slope : ℝ := (355/113) / (2*width)
def bump (r : ℝ) :=
  Real.smoothTransition (100000000*(r-a)) * Real.smoothTransition (400000000*(c-r))
def area (r : ℝ) := ∫ t in a..r, bump t
def phase (r : ℝ) := Real.pi/(2*area c) * area r
def angle (i : I) (x : X) := phase ‖x i‖

private lemma bump_smooth : ContDiff ℝ ∞ bump :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma bump_nonneg (r : ℝ) : 0 ≤ bump r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma area_bound : width ≤ area c := by
  have hle : a+eps ≤ 2-eps := by norm_num [a,eps]
  have he : (∫ t in a+eps..2-eps, bump t) = width := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · unfold width; ring
    rw [Set.uIcc_of_le hle]
    intro t ht
    obtain ⟨hl,hu⟩ := ht
    unfold eps at hl hu
    rw [bump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by unfold c eps; linarith), one_mul]
  rw [← he]
  exact intervalIntegral.integral_mono_interval (by norm_num [eps]) hle (by norm_num [c,eps])
    (Eventually.of_forall bump_nonneg) (bump_smooth.continuous.intervalIntegrable ..)

private lemma area_pos : 0 < area c :=
  lt_of_lt_of_le (by norm_num [width, a, eps]) area_bound

private lemma area_deriv (r : ℝ) : HasDerivAt area (bump r) r := by
  have hc := bump_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma phase_smooth : ContDiff ℝ ∞ phase := by
  have hs : ContDiff ℝ ∞ area := contDiff_infty_iff_deriv.mpr
    ⟨fun r => (area_deriv r).differentiableAt,
      (show deriv area = bump from funext fun r => (area_deriv r).deriv).symm ▸ bump_smooth⟩
  exact contDiff_const.mul hs

private lemma phase_zero {r : ℝ} (hr : r ≤ a) : phase r = 0 := by
  have he : area r = 0 := by
    unfold area
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    rw [Set.uIcc_of_ge hr]
    intro t ht
    rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), zero_mul]
  rw [phase, he, mul_zero]

private lemma phase_full {r : ℝ} (hr : c ≤ r) : phase r = Real.pi/2 := by
  have he : (∫ t in c..r, bump t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    rw [Set.uIcc_of_le hr]
    intro t ht
    rw [bump, Real.smoothTransition.zero_of_nonpos (show 400000000*(c-t) ≤ 0 by linarith [ht.1]), mul_zero]
  have hi := bump_smooth.continuous
  have ha : area r = area c := by
    unfold area
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a c)
      (hi.intervalIntegrable c r), he, add_zero]
  rw [phase, ha]
  have := area_pos
  field_simp

private lemma angle_smooth (i : I) : ContDiff ℝ ∞ (angle i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ‖x i‖ < a
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_apply i).norm.tendsto x).eventually (gt_mem_nhds h)] with y hy
    exact phase_zero (le_of_lt hy)
  have hz : x i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num [a]) (not_lt.mp h))
  exact phase_smooth.contDiffAt.comp x ((electronProjection i).contDiff.contDiffAt.norm ℝ hz)

private lemma angle_gradient (i : I) (x : X) :
    ∑ j, ∑ k, (fderiv ℝ (angle i) x (direction j k))^2 ≤ slope^2 := by
  by_cases h : ‖x i‖ < a
  · have he : angle i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [((continuous_apply i).norm.tendsto x).eventually (gt_mem_nhds h)] with y hy
      exact phase_zero (le_of_lt hy)
    rw [he.fderiv_eq]
    simpa using sq_nonneg slope
  have hz : 0 < ‖x i‖ := lt_of_lt_of_le (by norm_num [a]) (not_lt.mp h)
  let d := Real.pi/(2*area c) * bump ‖x i‖
  have hd : HasDerivAt phase d ‖x i‖ := (area_deriv _).const_mul _
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) i x).norm_sq.sqrt (pow_ne_zero 2 hz.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  have he (j : I) (k : Fin 3) : fderiv ℝ (angle i) x (direction j k) =
      if i = j then d * (x i k / ‖x i‖) else 0 := by
    change fderiv ℝ (phase ∘ fun y : X => ‖y i‖) x _ = _
    rw [(hd.comp_hasFDerivAt x hh).fderiv]
    by_cases hij : i = j
    · subst j
      simp [direction, EuclideanSpace.inner_single_right]
      ring_nf
      simp
    simp [direction,hij]
  have hm : d^2 ≤ slope^2 := by
    have ha := area_pos
    have hb := bump_nonneg ‖x i‖
    apply pow_le_pow_left₀ (by unfold d; positivity)
    have h1 : bump ‖x i‖ ≤ 1 := (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ Real.pi/(2*area c)) h1).trans ?_
    exact div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d20]) (by norm_num [width,a,eps])
      (mul_le_mul_of_nonneg_left area_bound (by norm_num))
  simp_rw [he]
  rw [Finset.sum_eq_single i]
  · simpa only [ite_true, mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div,
      ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero 2 hz.ne'), mul_one] using hm
  · intro j _ hj; simp [Ne.symm hj]
  · simp

def component (f : State) (p : X → ℝ) : State := fun x => p x • f x

private lemma component_smooth (hf : ContDiff ℝ ∞ f) {p : X → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (component f p) := hp.smul hf

private lemma component_compact (hc : HasCompactSupport f) (p : X → ℝ) :
    HasCompactSupport (component f p) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  apply subset_tsupport
  exact fun hz => hx (by change p x • f x = 0; rw [hz,smul_zero])

private lemma pair_deriv (hf : ContDiff ℝ ∞ f) (i : I) (x v : X) :
    ‖fderiv ℝ (component f (fun y => Real.sin (angle i y))) x v‖^2 +
    ‖fderiv ℝ (component f (fun y => Real.cos (angle i y))) x v‖^2 =
      ‖fderiv ℝ f x v‖^2 + (fderiv ℝ (angle i) x v)^2 * ‖f x‖^2 := by
  have hd := (angle_smooth i).differentiable (by simp) x
  have hu := hf.differentiable (by simp) x
  unfold component
  rw [fderiv_fun_smul hd.sin hu, fderiv_fun_smul hd.cos hu, fderiv_sin hd, fderiv_cos hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  linear_combination (‖fderiv ℝ f x v‖^2 + (fderiv ℝ (angle i) x v)^2 * ‖f x‖^2) *
    Real.sin_sq_add_cos_sq (angle i x)

private lemma pair_ims (hf : ContDiff ℝ ∞ f) (i : I) (x : X) :
    let u := component f (fun y => Real.sin (angle i y))
    let v := component f (fun y => Real.cos (angle i y))
    ‖u x‖^2 + ‖v x‖^2 = ‖f x‖^2 ∧
      density u x + density v x ≤ density f x + slope^2/2 * ‖f x‖^2 := by
  intro u v
  have hm : ‖u x‖^2 + ‖v x‖^2 = ‖f x‖^2 := by
    simp only [u,v,component,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      ← add_mul,Real.sin_sq_add_cos_sq,one_mul]
  refine ⟨hm, ?_⟩
  have he : (∑ j, gradSq u j x) + (∑ j, gradSq v j x) =
      (∑ j, gradSq f j x) + (∑ j, ∑ k, (fderiv ℝ (angle i) x (direction j k))^2) * ‖f x‖^2 := by
    simp only [gradSq,u,v,Finset.sum_mul,← Finset.sum_add_distrib,pair_deriv hf]
  unfold density
  rw [← hm]
  linarith only [mul_le_mul_of_nonneg_right (angle_gradient i x) (sq_nonneg ‖f x‖),
    he, congrArg (fun t => slope^2*t) hm]

def emptyCut (x : X) := ∏ j, Real.sin (angle j x)
def innerCut (i : I) (x : X) :=
  Real.cos (angle i x) * ∏ j ∈ Finset.univ.erase i, Real.sin (angle j x)

private lemma emptyCut_smooth : ContDiff ℝ ∞ emptyCut :=
  contDiff_prod fun j _ => (angle_smooth j).sin

private lemma innerCut_smooth (i : I) : ContDiff ℝ ∞ (innerCut i) :=
  (angle_smooth i).cos.mul (contDiff_prod fun j _ => (angle_smooth j).sin)

private lemma innerCut_zero (i : I) {x : X} (hx : c ≤ ‖x i‖) : innerCut i x = 0 := by
  rw [innerCut, angle, phase_full hx, Real.cos_pi_div_two, zero_mul]

def net (f : State) (x : X) := density f x + localCost * ‖f x‖^2

private lemma net_congr {u v : State} {x : X} (h : u =ᶠ[𝓝 x] v) : net u x = net v x := by
  simp only [net,density,gradSq,h.eq_of_nhds,h.fderiv_eq]

private lemma net_zero (x : X) : net (fun _ => 0) x = 0 := by
  simp [net,density,gradSq]

def cutoffRadius : ℝ := 2-eps/4

/- On the support, all but at most one angle are locally π/2. Thus the
six components reduce locally to a single sine and cosine pair. -/
private lemma localized_energy (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, secondMinRadius x ≤ cutoffRadius → f x = 0) (x : X) :
    net (component f emptyCut) x + (∑ i, net (component f (innerCut i)) x) ≤
      density f x + (localCost + slope^2/2)*‖f x‖^2 := by
  by_cases h : c < secondMinRadius x
  · let i := order x 0
    have hnear : ∀ᶠ y : X in 𝓝 x, ∀ j, j ≠ i → c ≤ ‖y j‖ := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ hne => (hne hj).elim
      exact (((continuous_apply j).norm.tendsto x).eventually
        (lt_mem_nhds (h.trans_le (second_le x j hj)))).mono fun _ hy _ => le_of_lt hy
    have hprod : ∀ᶠ y : X in 𝓝 x, (∏ j ∈ Finset.univ.erase i, Real.sin (angle j y)) = 1 := by
      filter_upwards [hnear] with y hy
      exact Finset.prod_eq_one fun j hj => by
        rw [angle, phase_full (hy j (Finset.mem_erase.mp hj).1), Real.sin_pi_div_two]
    have he : component f emptyCut =ᶠ[𝓝 x] component f (fun y => Real.sin (angle i y)) := by
      filter_upwards [hprod] with y hy
      rw [component,emptyCut,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hy,mul_one]
      rfl
    have hi : component f (innerCut i) =ᶠ[𝓝 x] component f (fun y => Real.cos (angle i y)) := by
      filter_upwards [hprod] with y hy
      rw [component,innerCut,hy,mul_one]
      rfl
    rw [Finset.sum_eq_single i, net_congr he, net_congr hi]
    · obtain ⟨hm,hp⟩ := pair_ims hf i x
      unfold net
      linarith only [hp,congrArg (fun z => localCost*z) hm]
    · intro j _ hj
      have hj' : component f (innerCut j) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hnear] with y hy
        rw [component,innerCut_zero j (hy j hj),zero_smul]
      exact (net_congr hj').trans (net_zero x)
    · simp
  · have ht : secondMinRadius x < cutoffRadius :=
      lt_of_le_of_lt (not_lt.mp h) (by norm_num [c, cutoffRadius, eps])
    have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(secondMinRadius_lipschitz.continuous.tendsto x).eventually
        (gt_mem_nhds ht)] with y hy
      exact hs y (le_of_lt hy)
    have he (p : X → ℝ) : net (component f p) x = 0 := by
      refine Eq.trans (net_congr (v := fun _ => 0) ?_) (net_zero x)
      filter_upwards [hz] with y hy
      rw [component,hy,smul_zero]
    simp only [he,Finset.sum_const_zero,zero_add]
    simp [density,gradSq,hz.eq_of_nhds,hz.fderiv_eq]

lemma second_lower (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, secondMinRadius x ≤ cutoffRadius → f x = 0) :
    Lower f (-(1372995/200000)) := by
  have h0 : Lower (component f emptyCut) (-localCost) := by
    apply all_outer vacant vacant_cost (component_smooth hf emptyCut_smooth) (component_compact hc _)
    intro x hx j
    have hj : a < ‖x j‖ := by
      by_contra! hj
      have he : emptyCut x = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [angle,phase_zero hj,Real.sin_zero])
      exact hx (by rw [component,he,zero_smul])
    simpa [vacant] using lt_trans (show a - eps + eps/2 < a by norm_num [a,eps]) hj
  have h1 (i : I) : Lower (component f (innerCut i)) (-localCost) := by
    apply one_inner i (component_smooth hf (innerCut_smooth i)) (component_compact hc _)
    intro x hx
    have hi : ‖x i‖ < c := by
      by_contra! hi
      exact hx (by rw [component,innerCut_zero i hi,zero_smul])
    have hn : cutoffRadius < secondMinRadius x := by
      by_contra! hn
      exact hx (by rw [component,hs x hn,smul_zero])
    refine ⟨hi.le.trans (by norm_num [c,eps]), fun j hj => ?_⟩
    have ht := lt_max_iff.mp (hn.trans_le (secondMinRadius_le_max x hj))
    exact lt_trans (by norm_num [occupied,eps,cutoffRadius]) (ht.resolve_right
      (not_lt.mpr (hi.le.trans (by norm_num [c,eps,cutoffRadius]))))
  obtain ⟨g,hg,hg'⟩ := h0
  choose w hw hw' using h1
  have ht := sum_pos Finset.univ hw
  refine ⟨fun x => g x + ∑ i, w i x, ⟨hg.1.add ht.1,?_⟩,fun x hx => ?_⟩
  · rw [integral_add hg.1 ht.1]
    exact add_nonneg hg.2 ht.2
  have hwx : (∑ i, w i x) ≤ ∑ i, net (component f (innerCut i)) x := by
    apply Finset.sum_le_sum
    intro i _
    unfold net
    linarith only [hw' i x hx]
  have hgx : g x ≤ net (component f emptyCut) x := by
    unfold net
    linarith only [hg' x hx]
  have hcost : localCost + slope^2/2 ≤ 1372995/200000 := by
    norm_num [localCost,slope,width,a,eps]
  linarith only [(add_le_add hgx hwx).trans (localized_energy hf hs x),
    mul_le_mul_of_nonneg_right hcost (sq_nonneg ‖f x‖)]

end Li5Exterior
end AtomicIonization.Unconditional
end
