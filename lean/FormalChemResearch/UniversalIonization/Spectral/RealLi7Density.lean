module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Projection
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Moments
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Mean

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial LiSTO LiScreen
open OAI.Coulomb (integrable_star_mul fiberContract_memLp fiberContract tensorPair_memLp
  memLp_fiber_ae integralInner_sq_le)

namespace LiSTO
variable {φ : Wave} {u : H1}

def residual (φ : Wave) : Wave := fun x y => φ x y - chi φ x * p y

def covariance (φ : Wave) (x y : Space) := ∫ z, φ x z * star (φ y z)

def exchangeKernel (φ : Wave) (x y : Space) :=
  ((4/11 - db ‖x-y‖ : ℝ) : ℂ) * covariance φ x y

def modelKernel (x y : Space) :=
  ((9967237/10000000 * (4/11 - db ‖x-y‖) : ℝ) : ℂ) * p x * star (p y)

def hsSq (φ : Wave) : ℝ := ∫ q : P, ‖exchangeKernel φ q.1 q.2‖^2

def form (k : Space → Space → ℂ) (v : Orb) : ℝ :=
  (∫ q : P, star (v q.1) * k q.1 q.2 * v q.2).re

theorem chi_ae (hm : MemLp (waveFn φ) 2) :
    ∀ᵐ x, chi φ x = ∫ y, star (p y) * φ x y := by
  have ha := fiberContract_memLp (Lp.memLp p) hm
  have he : chi φ = ha.toLp _ := by
    apply ext_inner_left ℂ
    intro f
    have hi : Integrable (fun q : P => waveFn φ q * (star (f q.1) * p q.2)) :=
      hm.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp p))
    rw [chi,ContinuousLinearMap.adjoint_inner_right,Rφ_pairing hm,orb_inner,Measure.volume_eq_prod,
      integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx,fiberContract,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [p_real] with y hy
    simp only [waveFn,hy]
    ring
  rw [he]
  exact ha.coeFn_toLp

theorem chi_rotate (h : CoreBound 3 u φ) (U : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ x, chi φ (U x) = chi φ x := by
  have ha := chi_ae (rep_mem h.2.2.2)
  filter_upwards [ha,U.measurePreserving.quasiMeasurePreserving.ae ha,
    Measure.ae_ae_of_ae_prod (li_core_rotation u φ h U)] with x hx hy he
  rw [hx,hy]
  conv_lhs => rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [p_ae,U.measurePreserving.quasiMeasurePreserving.ae p_ae,he] with y h1 h2 h3
  change φ (U x) (U y) = φ x y at h3
  rw [h1,h2,h3,orbital,orbital,U.norm_map]

theorem residual_mem (hm : MemLp (waveFn φ) 2) : MemLp (waveFn (residual φ)) 2 :=
  hm.sub (tensorPair_memLp (Lp.memLp (chi φ)) (Lp.memLp p))

theorem marginal (hm : MemLp (waveFn φ) 2) :
    ∀ᵐ x, liMarginal (residual φ) x = liMarginal φ x - ‖chi φ x‖^2 := by
  filter_upwards [memLp_fiber_ae hm,chi_ae hm] with x hx he
  let f : Space → ℂ := fun y => φ x y
  have hf : MemLp f 2 := hx
  have ht : ⟪p,hf.toLp f⟫_ℂ = chi φ x := by
    rw [orb_inner,he]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h1 => by simp only [h1];rfl)
  have hr : ((hf.toLp f - chi φ x • p : Orb) : Space → ℂ) =ᵐ[volume] (fun y => residual φ x y) := by
    filter_upwards [hf.coeFn_toLp,Lp.coeFn_sub (hf.toLp f) (chi φ x • p),
      Lp.coeFn_smul (chi φ x) p] with y h1 h2 h3
    rw [h2,Pi.sub_apply,h1,h3]
    rfl
  have hi : liMarginal (residual φ) x = ‖hf.toLp f - chi φ x • p‖^2 := by
    rw [lp_norm_sq]
    exact integral_congr_ae (hr.symm.mono fun _ e => by simp only [e])
  rw [hi,norm_sub_sq (𝕜 := ℂ),inner_re_symm,inner_smul_left,ht,Complex.conj_mul',
    ← Complex.ofReal_pow,norm_smul,mul_pow,p_norm,OAI.Coulomb.norm_toLp_sq_complex hf]
  change liMarginal φ x - 2 * ‖chi φ x‖^2 + ‖chi φ x‖^2 * 1 = _
  ring

theorem marginal_int (hm : MemLp (waveFn φ) 2) :
    Integrable (liMarginal φ) ∧ (∫ x, liMarginal φ x) = waveMass φ :=
  ⟨hm.norm.integrable_sq.integral_prod_left,(integral_prod _ hm.norm.integrable_sq).symm⟩

theorem marginal_R2 (h : CoreBound 3 u φ) :
    Integrable (fun x => ‖x‖^2 * liMarginal φ x) ∧
    (∫ x, ‖x‖^2 * liMarginal φ x) = heOneElectronR2 φ := by
  have hi := LiCore.radius_integrable h
  have he (x : Space) : ‖x‖^2 * liMarginal φ x = ∫ y, ‖x‖^2 * ‖φ x y‖^2 := by
    rw [liMarginal,integral_const_mul]
  simp_rw [he]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

theorem residual_moments (h : CoreBound 3 u φ) :
    waveMass (residual φ) = 1 - ‖chi φ‖^2 ∧
    Integrable (fun x => ‖x‖^2 * liMarginal (residual φ) x) ∧
    (∫ x, ‖x‖^2 * liMarginal (residual φ) x) = heOneElectronR2 φ - rSq (chi φ) := by
  have hm := rep_mem h.2.2.2
  have hc : Integrable (fun x => ‖x‖^2 * ‖chi φ x‖^2) := by
    refine Integrable.mono_nonneg (marginal_R2 h).1
      ((continuous_norm.pow 2).aestronglyMeasurable.mul (Lp.memLp _).norm.integrable_sq.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [marginal hm] with x hx
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact sub_nonneg.mp (hx ▸ (show 0 ≤ liMarginal (residual φ) x from
      integral_nonneg fun _ => sq_nonneg _))
  have he : (fun x => ‖x‖^2 * liMarginal (residual φ) x) =ᵐ[volume]
      fun x => ‖x‖^2 * liMarginal φ x - ‖x‖^2 * ‖chi φ x‖^2 :=
    (marginal hm).mono fun _ hx => by simp only [hx,mul_sub]
  refine ⟨?_,((marginal_R2 h).1.sub hc).congr he.symm,?_⟩
  · rw [← (marginal_int (residual_mem hm)).2,integral_congr_ae (marginal hm),
      integral_sub (marginal_int hm).1 (Lp.memLp (chi φ)).norm.integrable_sq,
      (marginal_int hm).2,h.mass,lp_norm_sq]
  rw [integral_congr_ae he,integral_sub (marginal_R2 h).1 hc,(marginal_R2 h).2,rSq]

theorem residual_even (h : CoreBound 3 u φ) :
    ∀ᵐ x, liMarginal (residual φ) (-x) = liMarginal (residual φ) x := by
  let O : Space ≃ₗᵢ[ℝ] Space := .neg ℝ
  have hr := marginal (rep_mem h.2.2.2)
  filter_upwards [hr,O.measurePreserving.quasiMeasurePreserving.ae hr,
    li_marginal_rotation h O,chi_rotate h O] with x hx hy hm hc
  change liMarginal (residual φ) (O x) = _
  rw [hx,hy,hm,hc]

theorem kernel_square {d : ℝ} (hd : 0 ≤ d) :
    (4/11 - db d)^2 ≤ (4/11:ℝ)^2 + d^2/3 := by
  have hh : 0 ≤ d^3/75 + 2*d^2/15 - 86*d/165 + 8/11 := by
    nlinarith only [show 0 ≤ d^3 by positivity,sq_nonneg (22*d-43)]
  unfold db
  have hp : 0 < 1+d/5 := by positivity
  field_simp
  linarith only [mul_nonneg hd hh]

theorem hs_major (hm : MemLp (waveFn φ) 2) :
    ∀ᵐ q : P, ‖exchangeKernel φ q.1 q.2‖^2 ≤
      ((4/11:ℝ)^2 + ‖q.1-q.2‖^2/3) * (liMarginal φ q.1 * liMarginal φ q.2) := by
  have hf := memLp_fiber_ae hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hf]
    with q hx hy
  have hc : ‖covariance φ q.1 q.2‖^2 ≤ liMarginal φ q.1 * liMarginal φ q.2 := by
    rw [covariance]
    simp_rw [mul_comm (φ q.1 _)]
    rw [mul_comm (liMarginal φ q.1)]
    exact integralInner_sq_le hy hx
  rw [exchangeKernel,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul (kernel_square (norm_nonneg _)) hc (sq_nonneg _) (by positivity)

theorem hs_bound (hm : MemLp (waveFn φ) 2)
    (he : ∀ᵐ x, liMarginal φ (-x) = liMarginal φ x)
    (hi : Integrable (fun x => ‖x‖^2 * liMarginal φ x)) :
    hsSq φ ≤ (4/11:ℝ)^2 * waveMass φ ^ 2 +
      2/3 * waveMass φ * (∫ x, ‖x‖^2 * liMarginal φ x) := by
  let m := liMarginal φ
  have hn : ∀ x, 0 ≤ m x := fun _ => integral_nonneg fun _ => sq_nonneg _
  have hu : Integrable m := (marginal_int hm).1
  let F := fun q : P => ‖exchangeKernel φ q.1 q.2‖^2
  let G := fun q : P => F (-q.1,q.2)
  have hmp : MeasurePreserving (fun q : P => (-q.1,q.2)) :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id _)
  have hg : (∫ q, G q) = ∫ q, F q :=
    hmp.integral_comp ((ContinuousLinearEquiv.neg ℝ : Space ≃L[ℝ] Space).prodCongr
      (ContinuousLinearEquiv.refl ℝ Space)).toHomeomorph.measurableEmbedding F
  by_cases hint : Integrable F
  · have hit : Integrable G := hmp.integrable_comp_of_integrable hint
    have h₁ := hu.mul_prod hu
    have h₂ := hi.mul_prod hu
    have h₃ := hu.mul_prod hi
    let a : ℝ := 2*(4/11)^2
    let b : ℝ := 2/3
    have hs := integral_mono_of_nonneg
      (f := fun q : P => F q + G q) (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      ((h₁.const_mul a).add ((h₂.add h₃).const_mul b)) (by
        filter_upwards [hs_major hm,hmp.quasiMeasurePreserving.ae (hs_major hm),
          Measure.quasiMeasurePreserving_fst.ae he] with q h1 h2 h3
        refine (add_le_add h1 h2).trans_eq ?_
        simp only [Pi.add_apply,h3,a,b,m,norm_sub_sq_real,norm_neg,inner_neg_left]
        ring)
    rw [Measure.volume_eq_prod] at hint hit hg
    rw [integral_add hint hit,hg,integral_add' (h₁.const_mul _) ((h₂.add h₃).const_mul _),
      integral_const_mul,integral_const_mul,integral_add' h₂ h₃] at hs
    rw [integral_prod_mul (fun x => ‖x‖^2 * liMarginal φ x) m,
      integral_prod_mul m (fun x => ‖x‖^2 * liMarginal φ x)] at hs
    simp only [integral_prod_mul,m,(marginal_int hm).2,a,b,F] at hs
    rw [hsSq,Measure.volume_eq_prod]
    linarith only [hs]
  rw [show hsSq φ = 0 from integral_undef hint]
  have hp : 0 ≤ waveMass φ := integral_nonneg fun _ => sq_nonneg _
  have hq : 0 ≤ ∫ x, ‖x‖^2 * liMarginal φ x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hn x)
  positivity

end LiSTO

def pExchange (v : Orb) := LiSTO.form modelKernel v
def modelError (φ : Wave) (v : Orb) := LiSTO.form (exchangeKernel φ) v - pExchange v
def residualHS (φ : Wave) := Real.sqrt (hsSq (residual φ)) +
  (5-4/11) * ((53/25000)^2 + |alpha^2 - 9967237/10000000|)

theorem li_hs_estimate {u : H1} {φ : Wave} (h : CoreBound 3 u φ) :
    hsSq (residual φ) ≤ (4/11:ℝ)^2 * (1 - ‖chi φ‖^2)^2 +
      2/3 * (1 - ‖chi φ‖^2) * (heOneElectronR2 φ - rSq (chi φ)) := by
  obtain ⟨hm,hi,he⟩ := residual_moments h
  have hh := hs_bound (residual_mem (rep_mem h.2.2.2)) (residual_even h) hi
  rwa [hm,he] at hh

theorem li_hs_budget {q m a : ℝ}
    (hq : 0 ≤ q) (hqt : q ≤ 352/100000) (hmt : m ≤ 102/10000)
    (ha : |a-9967237/10000000| ≤ 1/1000000) :
    Real.sqrt ((4/11:ℝ)^2 * q^2 + 2/3*q*m) +
      (5-4/11)*((53/25000)^2 + |a-9967237/10000000|) ≤ 51/10000 := by
  have hs : Real.sqrt ((4/11:ℝ)^2 * q^2 + 2/3*q*m) ≤ 507/100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hmt hq,pow_le_pow_left₀ hq hqt 2,hqt]
  linarith only [hs,ha]

namespace LiSTO

variable {u : H1} {φ : Wave}

def tensorP (X : HeSpatial.X) := p (X 0) * p (X 1)
theorem tensorP_mem : MemLp tensorP 2 :=
  (tensorPair_memLp (Lp.memLp p) (Lp.memLp p)).comp_measurePreserving
    (volume_preserving_finTwoArrow Space)
def pp : HeSpatial.L := tensorP_mem.toLp _

theorem pp_mass : ‖pp‖^2 = 1 := by
  rw [pp,OAI.Coulomb.norm_toLp_sq_complex tensorP_mem]
  simp only [tensorP,norm_mul,mul_pow]
  let f := fun x => ‖p x‖^2
  have h := (volume_preserving_finTwoArrow Space).integral_comp' (fun y => f y.1 * f y.2)
  exact (h.trans (integral_prod_mul f f)).trans (by
    unfold f
    rw [← lp_norm_sq,p_norm,one_mul])

theorem pp_inner (h : Represents u φ) :
    ⟪pp,val u⟫_ℂ = ⟪p,chi φ⟫_ℂ := by
  rw [chi,ContinuousLinearMap.adjoint_inner_right,Rφ_pairing (rep_mem h),L2.inner_def]
  rw [← (volume_preserving_finTwoArrow Space).integral_comp'
    (fun q => waveFn φ q * (star (p q.1) * p q.2))]
  have hp : ∀ᵐ X : HeSpatial.X, star (p (X 1)) = p (X 1) :=
    (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae p_real)
  apply integral_congr_ae
  filter_upwards [tensorP_mem.coeFn_toLp,h,hp] with x hx hy hz
  change pp x = _ at hx
  rw [RCLike.inner_apply,hx,hy]
  change amp φ x * star (p (x 0)*p (x 1)) = amp φ x * (star (p (x 0))*p (x 1))
  rw [star_mul',hz]

theorem trial_real : ⟪pp,val Li7.trialU⟫_ℂ = (alpha : ℂ) := by
  have h : conj ⟪pp,val Li7.trialU⟫_ℂ = ⟪pp,val Li7.trialU⟫_ℂ := by
    rw [pp_inner Li7.trial_rep,chi,ContinuousLinearMap.adjoint_inner_right,
      Rφ_pairing Li7.trial_mem,← integral_conj]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae p_real,
      Measure.quasiMeasurePreserving_snd.ae p_real] with q hx hy
    simp only [waveFn,Li7.trialPhi,hx,hy,map_mul,Complex.conj_ofReal,← Complex.star_def]
  have h1 : (⟪pp,val Li7.trialU⟫_ℂ).re = alpha := by
    rw [pp_inner Li7.trial_rep,chi,ContinuousLinearMap.adjoint_inner_right,alpha]
  exact Complex.ext h1 (by
    have he := congrArg Complex.im h
    rw [Complex.conj_im] at he
    exact neg_eq_self.mp he)

theorem trace_bound (h : CoreBound 3 u φ)
    (ha : |alpha^2-9967237/10000000| ≤ 1/1000000) :
    1 - ‖chi φ‖^2 ≤ 352/100000 := by
  obtain ⟨z,hz,hd⟩ := LiCore.close h
  have ht : 9967227/10000000 ≤ ‖⟪pp,val Li7.trialU⟫_ℂ‖^2 := by
    rw [trial_real,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [(abs_le.mp ha).1]
  have he := LiCore.overlap_transfer (x := z • val u) (y := val Li7.trialU) (v := pp)
    (a := 99836/100000) (b := 5725/100000)
    (by rw [norm_smul,hz,one_mul,h.1]) Li7.trialU_norm pp_mass hd
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [ht]) (by linarith only [ht])
  rw [inner_smul_right,norm_mul,hz,one_mul,pp_inner h.2.2.2] at he
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) p (chi φ)) 2
  rw [mul_pow,p_norm,one_mul] at hb
  linarith only [hb,pow_le_pow_left₀ (by norm_num) he 2]

theorem chi_dist (h : CoreBound 3 u φ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • chi φ - chi Li7.trialPhi‖ ≤ 2065/1000000 := by
  obtain ⟨z,hz,hd⟩ := LiCore.close_ae h
  let w : Wave := fun x y => z * φ x y - Li7.trialPhi x y
  have hm : MemLp (waveFn w) 2 := ((rep_mem h.2.2.2).const_mul z).sub Li7.trial_mem
  have e : z • chi φ - chi Li7.trialPhi = chi w := by
    apply Lp.ext
    filter_upwards [chi_ae (rep_mem h.2.2.2),chi_ae Li7.trial_mem,chi_ae hm,
      Lp.coeFn_sub (z • chi φ) (chi Li7.trialPhi),Lp.coeFn_smul z (chi φ),
      memLp_fiber_ae (rep_mem h.2.2.2),memLp_fiber_ae Li7.trial_mem]
        with x hx hy hw hs hz' hm₁ hm₂
    rw [hs,Pi.sub_apply,hz',Pi.smul_apply,smul_eq_mul,hx,hy,hw,← integral_const_mul,
      ← integral_sub ((integrable_star_mul (Lp.memLp p) hm₁).const_mul z)
        (integrable_star_mul (Lp.memLp p) hm₂)]
    apply integral_congr_ae
    filter_upwards with y
    unfold w
    ring
  refine ⟨z,hz,?_⟩
  rw [e]
  have hi : ‖chi w‖^2 ≤ waveMass w := by
    rw [lp_norm_sq,integral_congr_ae ((chi_ae hm).mono fun _ hx => congrArg (fun t : ℂ => ‖t‖^2) hx)]
    have hr := OAI.Coulomb.fiberContract_norm_sq_le (Lp.memLp p) hm
    rw [← lp_norm_sq,p_norm,one_mul] at hr
    exact hr
  exact (Real.le_sqrt_of_sq_le hi).trans hd

theorem trial_chi : chi Li7.trialPhi = Rφ Li7.trialPhi p := by
  apply Lp.ext
  filter_upwards [chi_ae Li7.trial_mem,Rφ_ae Li7.trial_mem p] with x hx hy
  rw [hx,hy,kernelFn]
  apply integral_congr_ae
  filter_upwards [p_real] with y hp
  rw [hp,Li7.trial_symm x y]
  simp only [Li7.trialPhi,Complex.star_def,Complex.conj_ofReal,mul_comm]

theorem chi_error (h : CoreBound 3 u φ)
    (ht : ‖Rφ Li7.trialPhi p - (alpha:ℂ) • p‖ ≤ 48/1000000) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • chi φ - (alpha:ℂ) • p‖ ≤ 53/25000 := by
  obtain ⟨z,hz,hd⟩ := chi_dist h
  rw [trial_chi] at hd
  refine ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub _ (Rφ Li7.trialPhi p) _).trans ?_⟩
  linarith only [hd,ht]

end LiSTO

namespace LiSTO

variable {u : H1} {φ : Wave}

theorem radius_loss (h : CoreBound 3 u φ)
    (ha : |alpha^2-9967237/10000000| ≤ 1/1000000)
    (ht : ‖Rφ Li7.trialPhi p - (alpha:ℂ) • p‖ ≤ 48/1000000) :
    heOneElectronR2 φ - rSq (chi φ) ≤ 102/10000 := by
  obtain ⟨z,hz,hd⟩ := chi_error h ht
  let e := z • chi φ - (alpha:ℂ) • p
  have ha' := abs_le.mp ha
  have ha1 : |alpha| ≤ 1 := by nlinarith only [ha'.2,sq_abs alpha,abs_nonneg alpha]
  have hi : Integrable (fun x => ‖x‖^2 * ‖chi φ x‖^2) := by
    refine ((marginal_R2 h).1.sub (residual_moments h).2.1).congr ?_
    filter_upwards [marginal (rep_mem h.2.2.2)] with x hx
    simp only [hx,Pi.sub_apply]
    ring
  have he := (Lp.memLp e).norm.integrable_sq
  have hr := integral_mono_ae ((p_moment 2).1.const_mul (alpha^2))
    ((hi.add (he.const_mul 343)).add ((p_moment 4).1.div_const 343)) (by
      filter_upwards [Lp.coeFn_sub (z • chi φ) ((alpha:ℂ) • p),Lp.coeFn_smul z (chi φ),
        Lp.coeFn_smul (alpha:ℂ) p] with x hx hy hw
      have hm : |alpha| * ‖p x‖ ≤ ‖chi φ x‖ + ‖e x‖ := by
        have he' := norm_sub_norm_le ((alpha:ℂ)*p x) (z*chi φ x)
        rw [norm_sub_rev,norm_mul,norm_mul,hz,Complex.norm_real,Real.norm_eq_abs] at he'
        unfold e
        rw [hx,Pi.sub_apply,hy,hw,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        linarith only [he']
      have hk : alpha^2*‖p x‖^2 ≤ ‖chi φ x‖^2 + 2*‖p x‖*‖e x‖ := by
        have hm' := mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg alpha) (norm_nonneg (p x)))
        nlinarith only [hm',sq_nonneg (‖chi φ x‖ - |alpha| * ‖p x‖),
          mul_le_mul_of_nonneg_right ha1 (mul_nonneg (norm_nonneg (p x)) (norm_nonneg (e x))),
          congrArg (· * ‖p x‖^2) (sq_abs alpha)]
      simp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg ‖x‖),
        sq_nonneg (343*‖e x‖-‖x‖^2*‖p x‖)])
  rw [integral_add' (hi.add (he.const_mul _)) ((p_moment 4).1.div_const _),
    integral_add' hi (he.const_mul _),integral_const_mul,integral_const_mul,
    integral_div,← lp_norm_sq] at hr
  change alpha^2*rSq p ≤ rSq (chi φ) + 343*‖e‖^2 + (∫ x, ‖x‖^4 * ‖p x‖^2)/343 at hr
  have hn : 9967227/10000000 ≤ alpha^2 := by linarith only [ha'.1]
  have ht' : ‖e‖^2 ≤ (53/25000:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  linarith only [hr,ht',p_bounds.2.2.2,(LiCore.bounds h).1,
    mul_le_mul hn p_bounds.2.1 (by norm_num) (sq_nonneg alpha)]

end LiSTO

theorem li_hs_error_of_projection {u : H1} {φ : Wave} (h : CoreBound 3 u φ)
    (ha : |alpha^2-9967237/10000000| ≤ 1/1000000)
    (ht : ‖Rφ Li7.trialPhi p - (alpha:ℂ) • p‖ ≤ 48/1000000) :
    residualHS φ ≤ 51/10000 := by
  have hq : 0 ≤ 1 - ‖chi φ‖^2 := by
    rw [← (residual_moments h).1]
    exact integral_nonneg fun _ => sq_nonneg _
  exact (add_le_add (Real.sqrt_le_sqrt (li_hs_estimate h)) le_rfl).trans
    (li_hs_budget hq (trace_bound h ha) (radius_loss h ha ht) ha)

namespace LiSTO

def weighted (n : ℕ) : ℚ :=
  moment n + 4*moment (n+1) + 6*moment (n+2) + 4*moment (n+3) + moment (n+4)

def W (x : Space) := (1+‖x‖)^4 * ‖p x‖^2

theorem weighted_eq (n : ℕ) :
    Integrable (fun x : Space => ‖x‖^n * W x) ∧
    (∫ x : Space, ‖x‖^n * W x) = (weighted n:ℝ) / moment 0 := by
  let f (m : ℕ) (x : Space) := ‖x‖^m * ‖p x‖^2
  have hi (m) : Integrable (f m) := (p_moment m).1
  have h (x : Space) : ‖x‖^n * W x =
      f n x + 4 * f (n+1) x + 6 * f (n+2) x + 4 * f (n+3) x + f (n+4) x := by
    unfold W f
    simp only [pow_add,pow_one]
    ring
  simp_rw [h]
  have h₁ := (hi n).add ((hi (n+1)).const_mul 4)
  have h₂ := h₁.add ((hi (n+2)).const_mul 6)
  have h₃ := h₂.add ((hi (n+3)).const_mul 4)
  refine ⟨h₃.add (hi _),?_⟩
  change (∫ x, (((f n + fun y => 4*f (n+1) y) + fun y => 6*f (n+2) y) +
    fun y => 4*f (n+3) y) x + f (n+4) x) = _
  rw [integral_add h₃ (hi (n+4)),integral_add' h₂ ((hi (n+3)).const_mul 4),
    integral_add' h₁ ((hi (n+2)).const_mul 6),integral_add' (hi n) ((hi (n+1)).const_mul 4)]
  simp only [f,integral_const_mul,fun i => (p_moment i).2,weighted]
  push_cast
  ring

set_option maxRecDepth 8000 in
theorem weighted_bounds :
    Integrable W ∧ Integrable (fun x => ‖x‖^2 * W x) ∧
    (∫ x, W x) ≤ 33/4 ∧ (∫ x, ‖x‖^2 * W x) ≤ 239/25 := by
  have h : weighted 0 * 4 ≤ moment 0 * 33 ∧ weighted 2 * 25 ≤ moment 0 * 239 := by
    decide +kernel
  have h₀ := weighted_eq 0
  simp only [pow_zero,one_mul] at h₀
  refine ⟨h₀.1,(weighted_eq 2).1,?_,?_⟩
  · rw [h₀.2,div_le_div_iff₀ positive (by norm_num),mul_comm (33:ℝ)]
    exact_mod_cast h.1
  rw [(weighted_eq 2).2,div_le_div_iff₀ positive (by norm_num),mul_comm (239:ℝ)]
  exact_mod_cast h.2

theorem W_even : ∀ᵐ x, W (-x) = W x := by
  filter_upwards [p_ae,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae p_ae]
    with x h1 h2
  simp only [W,h1,h2,orbital,norm_neg]

def envelope (x : Space) := min 180 (43/10+11/4*‖x‖^2)
def H (x y : Space) := (4/11 - db ‖x-y‖)^2 * W y

theorem pointwise (x y : Space) : H x y ≤ (5-4/11)^2 * W y := by
  have he : |4/11-db ‖x-y‖| ≤ 5-4/11 := by
    rw [abs_le]
    constructor <;> linarith only [db_nonneg (norm_nonneg (x-y)),db_le (norm_nonneg (x-y))]
  have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hp
  exact mul_le_mul_of_nonneg_right hp (by unfold W;positivity)

theorem weighted_kernel (x : Space) :
    Integrable (H x) ∧ (∫ y, H x y) ≤ envelope x := by
  obtain ⟨hi,hm,h₀,h₂⟩ := weighted_bounds
  have hc := db_cont (show Continuous (fun y : Space => ‖x-y‖) by fun_prop) (fun _ => norm_nonneg _)
  have hj : Integrable (H x) :=
    Integrable.mono_nonneg (hi.const_mul ((5-4/11)^2))
      ((((continuous_const (y := (4/11:ℝ))).sub hc).pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by unfold H W; positivity)
      (Eventually.of_forall (pointwise x))
  refine ⟨hj, le_min ?_ ?_⟩
  · have he := integral_mono hj (hi.const_mul ((5-4/11)^2)) (pointwise x)
    rw [integral_const_mul] at he
    linarith only [he,h₀]
  have hk := (Measure.measurePreserving_neg (volume : Measure Space)).integrable_comp_of_integrable hj
  change Integrable (fun y : Space => H x (-y)) at hk
  let c : ℝ := 2*((4/11)^2+‖x‖^2/3)
  have he := integral_mono_ae (hj.add hk) ((hi.const_mul c).add (hm.const_mul (2/3))) (by
    filter_upwards [W_even] with y hy
    have hp : 0 ≤ W y := by unfold W; positivity
    simp only [Pi.add_apply,H,hy,c]
    have h1 := kernel_square (norm_nonneg (x-y))
    have h2 := kernel_square (norm_nonneg (x- -y))
    rw [norm_sub_sq_real] at h1 h2
    rw [norm_neg,inner_neg_right] at h2
    linarith only [mul_le_mul_of_nonneg_right h1 hp,mul_le_mul_of_nonneg_right h2 hp])
  rw [integral_add' hj hk,integral_neg_eq_self,integral_add' (hi.const_mul _) (hm.const_mul _),
    integral_const_mul,integral_const_mul] at he
  unfold c at he
  linarith only [he,h₀,h₂,mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖x‖)]

def inverseMoment (v : Orb) := ∫ y, ‖v y‖^2 / (1+‖y‖)^4

theorem weighted_cauchy (x : Space) (v : Orb) :
    ‖∫ y, ((4/11-db ‖x-y‖ : ℝ) : ℂ) * star (p y) * v y‖^2 ≤
      envelope x * inverseMoment v := by
  let f (y : Space) := (((4/11-db ‖x-y‖) * (1+‖y‖)^2 : ℝ) : ℂ) * p y
  let g (y : Space) := v y / (((1+‖y‖)^2 : ℝ):ℂ)
  have hf (y : Space) : ‖f y‖^2 = H x y := by
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold H W
    ring
  have hg (y : Space) : ‖g y‖^2 = ‖v y‖^2/(1+‖y‖)^4 := by
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
    ring
  have hm : MemLp f 2 := by
    have hc := db_cont (show Continuous (fun y : Space => ‖x-y‖) by fun_prop)
      (fun _ => norm_nonneg _)
    have ha : Continuous (fun y : Space => (((4/11-db ‖x-y‖)*(1+‖y‖)^2 : ℝ):ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_const (y := (4/11:ℝ))).sub hc).mul
        ((continuous_const.add continuous_norm).pow 2))
    refine (memLp_two_iff_integrable_sq_norm
      (ha.aestronglyMeasurable.mul (Lp.memLp p).aestronglyMeasurable)).mpr ?_
    change Integrable (fun y => ‖f y‖^2)
    simp_rw [hf]
    exact (weighted_kernel x).1
  have hn : MemLp g 2 := by
    have ha : Continuous (fun y : Space => (((1+‖y‖)^2:ℝ):ℂ)) := by fun_prop
    refine (Lp.memLp v).norm.mono' (((Lp.memLp v).aemeasurable.div
      ha.measurable.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with y
    change ‖g y‖ ≤ ‖v y‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hg]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (by simp))
  have he (y) : ((4/11-db ‖x-y‖ : ℝ) : ℂ) * star (p y) * v y = star (f y) * g y := by
    simp only [f,g,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    have hy : (((1+‖y‖)^2:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  have hh := integralInner_sq_le hm hn
  simp_rw [hf,hg] at hh
  simp_rw [he]
  exact hh.trans (mul_le_mul_of_nonneg_right (weighted_kernel x).2
    (integral_nonneg fun _ => by positivity))
end LiSTO

theorem li_hs_error (u : H1) (φ : Wave) (h : CoreBound 3 u φ) : residualHS φ ≤ 51/10000 :=
  li_hs_error_of_projection h li_project_trial.2.1 li_project_trial.2.2

end
end AtomicIonization.Unconditional
