module

public import FormalChemResearch.UniversalIonization.Spectral.RealAngularP1.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
namespace Angular
open Occupation
variable {f g : Space → ℂ} {D L : Space → Deriv3}
private theorem frame_orth (t : ℝ) (φ : ℝ) :
    ⟪unitVec t φ,meridian t φ⟫_ℝ = 0 ∧ ⟪unitVec t φ,parallelVec φ⟫_ℝ = 0 := by
  simp [unitVec,meridian,parallelVec,PiLp.inner_apply,Fin.sum_univ_succ]
  constructor
  · linear_combination -t * Real.sqrt (1-t^2) * Real.sin_sq_add_cos_sq φ
  · ring

theorem energyDensity_eq (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (x : Space) (u : ℂ) (L : Deriv3) :
    energyDensity Z β S τ x u L = 1/2 * ((β+‖x‖^2) * (∑ i, ‖L (spaceDirections i)‖^2) +
      2*⟪u,L x⟫_ℝ) - Z*β*(‖u‖^2/‖x‖) + S ‖x‖*‖u‖^2 - τ*‖u‖^2 := by
  have he : (∑ i, x i • spaceDirections i) = x := by
    ext j
    simp [spaceDirections,Pi.single_apply]
  have hi (y : ℂ) : (⟪u,y⟫_ℂ).re = ⟪u,y⟫_ℝ := (real_inner_eq_re_inner ℂ u y).symm
  have hh : ∑ i, x i * ⟪u,L (spaceDirections i)⟫_ℝ = ⟪u,L x⟫_ℝ := by
    simp_rw [← real_inner_smul_right, ← map_smul]
    rw [← inner_sum,← map_sum,he]
  simp only [energyDensity,betaKinetic,hi,Finset.sum_add_distrib,
    mul_assoc (2:ℝ),← Finset.mul_sum,hh]

private theorem radialGrad_ray {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (he : Function.Even p)
    {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ = 1) (v : Space) :
    radialGrad p (r • w) v = ⟪w,v⟫_ℝ • deriv p r := by
  have hn : ‖r • w‖ = r := by simp [norm_smul, hw,abs_of_pos hr]
  rw [radialGrad_apply hp he (norm_pos_iff.mp (hn.symm ▸ hr)),hn,real_inner_smul_left,
    mul_div_cancel_left₀ _ hr.ne']

private lemma vec_deriv {x y z : ℝ → ℝ} {a b c t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => (!₂[x s, y s, z s] : Space)) (!₂[a,b,c] : Space) t := by
  have h : HasDerivAt (fun s => ![x s,y s,z s]) ![a,b,c] t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

private lemma unitVec_dlat {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun u => unitVec u φ) ((Real.sqrt (1-t^2))⁻¹ • meridian t φ) t := by
  have ha : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hs := Real.sqrt_pos.mpr ha
  have h := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt ha.ne'
  convert! vec_deriv (hasDerivAt_id' t) (h.mul_const (Real.cos φ)) (h.mul_const (Real.sin φ)) using 1
  ext i
  fin_cases i <;> simp [meridian] <;> field_simp

private lemma unitVec_dlng (t φ : ℝ) :
    HasDerivAt (unitVec t) (Real.sqrt (1-t^2) • parallelVec φ) φ := by
  convert! vec_deriv (hasDerivAt_const φ t)
    ((Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1-t^2)))
    ((Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1-t^2))) using 1
  ext i
  fin_cases i <;> simp [parallelVec]

abbrev latVec := Function.uncurry meridian
abbrev lngVec (z : Angle) := parallelVec z.2

def angularNorm (u : Angle → ℂ) := ∫ z in angles, ‖u z‖^2
def evalSphere (f : Space → ℂ) (r : ℝ) (z : Angle) := f (r • omegaVec z)
def evalDir (D : Space → Deriv3) (r : ℝ) (v : Angle → Space) (z : Angle) :=
  D (r • omegaVec z) (v z)

private lemma dir_cont (hd : Continuous D) (r : ℝ) {v : Angle → Space} (hv : Continuous v) :
    Continuous (evalDir D r v) := (hd.comp (unitVec_cont.const_smul r)).clm_apply hv

private lemma val_cont (hf : Continuous f) (r : ℝ) : Continuous (evalSphere f r) :=
  hf.comp (unitVec_cont.const_smul r)

private lemma lng_cont : Continuous lngVec := parallelVec_cont.comp continuous_snd

theorem wave_poincare (h : Wave f D) (h0 : MeanZero f) {r : ℝ} (hr : 0 < r)
    (k : ℝ) (hk : k = 2 ∨ (k = 6 ∧ ∀ i, moment i f r = 0)) :
    k * angularNorm (evalSphere f r) ≤
      r^2 * (angularNorm (evalDir D r latVec) + angularNorm (evalDir D r lngVec)) := by
  let F := fun t φ => f (r • unitVec t φ)
  let B := fun t φ => r • D (r • unitVec t φ) (meridian t φ)
  let C := fun t φ => r • D (r • unitVec t φ) (parallelVec φ)
  have hF : Continuous (Function.uncurry F) := val_cont h.value r
  have hB : Continuous (Function.uncurry B) :=
    (dir_cont h.derivative r meridian_cont).const_smul r
  have hC : Continuous (Function.uncurry C) :=
    (dir_cont h.derivative r lng_cont).const_smul r
  have hz : sphereInt F = 0 := by rw [sphereInt_eq hF]; exact h0 r hr
  have hper (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : F t Real.pi = F t (-Real.pi) := by
    simp [F,unitVec]
  have hn (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) : r • unitVec t φ ≠ 0 :=
    norm_pos_iff.mp (by simpa [norm_smul,unitVec_norm ht,abs_of_pos hr] using hr)
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
      HasDerivAt (fun u => F u φ) ((Real.sqrt (1-t^2))⁻¹ • B t φ) t := by
    have H := (h.diff _ (hn _ (Ioo_subset_Icc_self ht) φ)).comp_hasDerivAt t
      ((unitVec_dlat ht φ).const_smul r)
    simpa only [F,B,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)⁻¹] using! H
  have hφ (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
      HasDerivAt (F t) (Real.sqrt (1-t^2) • C t φ) φ := by
    have H := (h.diff _ (hn t ht φ)).comp_hasDerivAt φ ((unitVec_dlng t φ).const_smul r)
    simpa only [F,C,Function.comp_apply,Pi.smul_apply,map_smul,smul_comm r (Real.sqrt _)] using! H
  have H : k * sphereInt (fun t x => ‖F t x‖^2) ≤ sphereInt (fun t x => ‖B t x‖^2) +
      sphereInt (fun t x => ‖C t x‖^2) := by
    rcases hk with rfl | ⟨rfl,hm⟩
    · exact sphere_poincare hF hB hC hz hper ht hφ
    exact sphere_poincare_six hF hB hC hz hm hper ht hφ
  rw [sphereInt_eq (F := fun t φ => ‖F t φ‖^2) (by exact hF.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖B t φ‖^2) (by exact hB.norm.pow 2),
    sphereInt_eq (F := fun t φ => ‖C t φ‖^2) (by exact hC.norm.pow 2)] at H
  simp only [Function.uncurry,B,C,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul,← mul_add] at H
  exact H

private lemma p_grad_dir (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r)
    {w : Space} (hw : ‖w‖ = 1) (v : Space) :
    pGrad i p (r • w) v =
      (r * w i) • (⟪w,v⟫_ℝ • deriv p.val r) + v i • p.val r := by
  simp only [pGrad,add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,radialGrad_ray p.property.1 p.property.2.2 hr hw,
    spatial,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  rfl

private lemma p_grad_ray (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r)
    {w : Space} (hw : ‖w‖ = 1) :
    pGrad i p (r • w) w = w i • deriv (pRay p) r := by
  have hd : HasDerivAt (pRay p) (r • deriv p.val r + (1 : ℝ) • p.val r) r :=
    (hasDerivAt_id' r).smul (p.property.1.differentiable (by simp) r).hasDerivAt
  rw [p_grad_dir i p hr hw,real_inner_self_eq_norm_sq,hw,one_pow,one_smul,hd.deriv,
    one_smul,smul_add,mul_smul,smul_comm r (w i)]

private lemma tangent_sq (i : Fin 3) {z : Angle} (hz : z ∈ angles) :
    latVec z i ^ 2 + lngVec z i ^ 2 = 1 - coord i z ^ 2 := by
  rcases z with ⟨t,φ⟩
  have h : 0 ≤ 1-t^2 := by nlinarith [hz.1.1,hz.1.2]
  fin_cases i <;> simp [latVec,lngVec,coord,omegaVec,meridian,parallelVec,unitVec,
    mul_pow,Real.sq_sqrt h] <;> nlinarith [Real.sin_sq_add_cos_sq φ]

private lemma p_tangent (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r) {z : Angle}
    (hz : z ∈ angles) :
    ‖evalDir (pGrad i p) r latVec z‖^2 + ‖evalDir (pGrad i p) r lngVec z‖^2 =
      (1-coord i z^2) * ‖p.val r‖^2 := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have h₁ : ⟪omegaVec z,latVec z⟫_ℝ = 0 := (frame_orth _ _).1
  have h₂ : ⟪omegaVec z,lngVec z⟫_ℝ = 0 := (frame_orth _ _).2
  simp only [evalDir,p_grad_dir i p hr hw,h₁,h₂,zero_smul,smul_zero,zero_add,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← add_mul,tangent_sq i hz]

private theorem area_eq : volume.real angles = 4 * Real.pi := by
  rw [Measure.volume_eq_prod,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by norm_num),max_eq_left (sub_pos.mpr lng_lt).le]
  ring

private lemma sq_int {u : Angle → ℂ} (hu : Continuous u) :
    IntegrableOn (fun z => ‖u z‖^2) angles := angle_int (by fun_prop)

private lemma coord_sq (i : Fin 3) : (∫ z in angles, coord i z ^ 2) = pWeight := by
  simp only [sq,coord_gram,ite_true,pWeight]

private lemma coord_integral (i : Fin 3) (a b : ℝ) :
    (∫ z in angles, coord i z^2 * a + (1-coord i z^2) * b) =
      pWeight * a + 2 * pWeight * b := by
  have hc := coord_cont i
  have : IsFiniteMeasure (volume.restrict angles) :=
    ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  rw [integral_add (angle_int (by fun_prop)) (angle_int (by fun_prop)),integral_mul_const,
    integral_mul_const, integral_sub (integrable_const _) (angle_int (by fun_prop)),
    coord_sq,setIntegral_const,area_eq,smul_eq_mul]
  unfold pWeight
  ring

theorem p_angular_mass (i : Fin 3) (p : Profile) (r : ℝ) :
    angularNorm (evalSphere (pSpatial i p) r) = pWeight * ‖pRay p r‖^2 := by
  rw [← coord_sq i,← integral_mul_const]
  refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
  rw [evalSphere,pSpatial_ray i p (show ‖omegaVec z‖ = 1 from unitVec_norm hz.1 _),
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

private lemma p_equality (i : Fin 3) (p : Profile) {r : ℝ} (hr : 0 < r) :
    2 * angularNorm (evalSphere (pSpatial i p) r) =
      r^2 * (angularNorm (evalDir (pGrad i p) r latVec) +
        angularNorm (evalDir (pGrad i p) r lngVec)) := by
  have hd := (p_wave i p).derivative
  rw [p_angular_mass,angularNorm,angularNorm,
    ← integral_add (sq_int (dir_cont hd r meridian_cont)) (sq_int (dir_cont hd r lng_cont))]
  have h := coord_integral i 0 (‖p.val r‖^2)
  simp only [mul_zero,zero_add] at h
  rw [setIntegral_congr_fun angle_compact.measurableSet (fun z hz => p_tangent i p hr hz),h,
    pRay,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def pTransform {β : ℝ} (hβ : 0 < β) : Profile →ₗ[ℂ] RadialTestComplex where
  toFun p := rayTest hβ (pRay p) (pRay_smooth p) (pRay_compact p)
  map_add' p q := by
    apply Subtype.ext
    funext r
    simp only [rayTest,pRay,Submodule.coe_add,Pi.add_apply,smul_add]
  map_smul' a p := by
    apply Subtype.ext
    funext r
    simp only [rayTest,pRay,Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply,
      smul_comm _ a]

private lemma p_density {r : ℝ} (hr : 0 < r) (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ)
    (i : Fin 3) (p : Profile) {z : Angle} (hz : z ∈ angles) :
    let x := r • omegaVec z
    r^2 * energyDensity Z β S τ x (pSpatial i p x) (pGrad i p x) =
      coord i z ^ 2 * rayEnergy Z β S 0 τ (pRay p) r +
      (1-coord i z^2) * ((β+r^2)/2 * ‖pRay p r‖^2) := by
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  have H := p_tangent i p hr hz
  dsimp only [evalDir,latVec,lngVec,Function.uncurry] at H
  dsimp only
  rw [energyDensity_eq,hn,frame_energy _ hz.1 z.2,add_assoc (‖_‖^2),H,
    show unitVec z.1 z.2 = omegaVec z from rfl,
    map_smul,p_grad_ray i p hr hw,pSpatial_ray i p hw]
  simp only [rayEnergy,rayKinetic,Nat.cast_zero,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,coord]
  rw [show ‖pRay p r‖^2 = r^2 * ‖p.val r‖^2 by
    simp only [pRay,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]]
  field_simp
  ring

/-- Exact p-channel identity. The centrifugal term is 1/r². -/
theorem p_radial_identity {β : ℝ} (hβ : 0 < β) (Z : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (τ : ℝ) (i : Fin 3) (p : Profile) :
    pWeight * radialFormComplex Z β S 1 τ (pTransform hβ p) =
      qBetaScreened Z β S (pSpatial i p) - τ * ∫ x, ‖pSpatial i p x‖^2 := by
  obtain ⟨hi,he⟩ := (p_wave i p).energy_integral Z β hS τ
  rw [← he,polar_integral hi]
  change pWeight * radialFormComplex Z β S 1 τ
    (rayTest hβ (pRay p) (pRay_smooth p) (pRay_compact p)) = _
  rw [radialForm_eq_rayEnergy hβ Z hS,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [← integral_smul]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun angle_compact.measurableSet (fun z hz =>
    p_density hr Z β S τ i p hz),coord_integral]
  simp only [rayEnergy,Nat.cast_zero,Nat.cast_one]
  ring

lemma Wave.add_scaled (h : Wave f D) (k : Wave g L) (a : ℝ) :
    Wave (f+a • g) (D+a • L) := by
  have hd (x) (hx : x ≠ 0) : HasFDerivAt (f+a • g) ((D+a • L) x) x :=
    (h.diff x hx).add ((k.diff x hx).const_smul a)
  refine ⟨⟨h.value.add (k.value.const_smul a),
    h.compact.add (k.compact.comp_left (smul_zero a)), h.derivative.add
    (k.derivative.const_smul a),h.support.add (k.support.comp_left (smul_zero a)),
    fun x hx _ => (hd x hx).hasLineDerivAt _⟩,hd,?_⟩
  exact fun w hw => (h.ray w hw).add ((k.ray w hw).const_smul a)

def pairingAngle (u v : Angle → ℂ) := ∫ z in angles, ⟪u z,v z⟫_ℝ

private lemma quad_angle {u v : Angle → ℂ} (hu : Continuous u) (hv : Continuous v) (a : ℝ) :
    angularNorm (u+a • v) = angularNorm u + 2*a*pairingAngle v u + a^2*angularNorm v := by
  simp only [angularNorm,pairingAngle,← integral_const_mul]
  rw [← integral_add (sq_int hu) (angle_int (by fun_prop)),← integral_add
    (angle_int (by fun_prop)) (angle_int (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm]
  ring

private lemma pair_zero {u v : Angle → ℂ} (hu : Continuous u) (i : Fin 3)
    (hz : (∫ z in angles, coord i z • u z) = 0)
    (c : ℂ) (hv : ∀ z ∈ angles, v z = coord i z • c) :
    pairingAngle v u = 0 := by
  have hi : IntegrableOn (fun z => coord i z • u z) angles :=
    angle_int ((coord_cont i).smul hu)
  refine Eq.trans ?_ ((integral_inner (𝕜 := ℝ) (c := c) hi).trans (by rw [hz,inner_zero_right]))
  refine setIntegral_congr_fun angle_compact.measurableSet fun z h => ?_
  rw [hv z h,real_inner_smul_left,real_inner_smul_right]

private lemma affine_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hb
  have H := h ((-1-a)/b)
  rw [div_mul_cancel₀ _ hb] at H
  linarith

/-- The first eigenspace saturates the mean-zero inequality. Applying
it to f + t p for all real t forces the remaining linear term to vanish. -/
private lemma tangent_orthogonal (i : Fin 3) (p : Profile)
    (h : Wave f D) (h0 : MeanZero f) {r : ℝ} (hr : 0 < r) (hz : moment i f r = 0) :
    pairingAngle (evalDir (pGrad i p) r latVec) (evalDir D r latVec) +
    pairingAngle (evalDir (pGrad i p) r lngVec) (evalDir D r lngVec) = 0 := by
  have hp := p_wave i p
  have hm : pairingAngle (evalSphere (pSpatial i p) r) (evalSphere f r) = 0 :=
    pair_zero (val_cont h.value r) i hz (pRay p r)
      (fun _ hz => pSpatial_ray i p (unitVec_norm hz.1 _))
  apply affine_zero ((angularNorm (evalDir D r latVec) + angularNorm (evalDir D r lngVec)
    - 2*angularNorm (evalSphere f r)/r^2)/2)
  intro t
  have hmean : MeanZero (f + t • pSpatial i p) := by
    intro s hs
    simp only [Pi.add_apply,Pi.smul_apply]
    have H1 : IntegrableOn (fun z => f (s • omegaVec z)) angles := angle_int (val_cont h.value s)
    have H2 : IntegrableOn (fun z => t • pSpatial i p (s • omegaVec z)) angles :=
      angle_int ((val_cont hp.value s).const_smul t)
    rw [integral_add H1 H2,integral_smul,h0 s hs,pSpatial_mean i p s hs,smul_zero,add_zero]
  have H := wave_poincare (h.add_scaled hp t) hmean hr 2 (.inl rfl)
  have e (v : Angle → Space) :
      evalDir (D+t • pGrad i p) r v = evalDir D r v + t • evalDir (pGrad i p) r v := rfl
  change 2 * angularNorm (evalSphere f r + t • evalSphere (pSpatial i p) r) ≤ _ at H
  rw [e,e,quad_angle (val_cont h.value r) (val_cont hp.value r),
    quad_angle (dir_cont h.derivative r meridian_cont) (dir_cont hp.derivative r meridian_cont),
    quad_angle (dir_cont h.derivative r lng_cont) (dir_cont hp.derivative r lng_cont),hm] at H
  have he := congrArg (fun x => t^2 * x) (p_equality i p hr)
  field_simp
  linarith

theorem Wave.moment_derivative (h : Wave f D) (i : Fin 3) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (moment i f) (∫ z in angles, coord i z • evalDir D r omegaVec z) r := by
  let K := Icc (r/2) (r+1)
  have hk : K ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  let G := fun s z => coord i z • evalDir D s omegaVec z
  have hw : Continuous omegaVec := unitVec_cont
  have hd := h.derivative
  have hi := coord_cont i
  have hG : Continuous (Function.uncurry G) := by unfold Function.uncurry G evalDir; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := r/2) (b := r+1)).prod angle_compact).exists_bound_of_continuousOn
    hG.continuousOn
  have H (s) : IntegrableOn (fun z => coord i z • f (s • omegaVec z)) angles :=
    angle_int (hi.smul (val_cont h.value s))
  have : IsFiniteMeasure (volume.restrict angles) :=
    ⟨by simpa using angle_compact.measure_lt_top (μ := volume)⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict angles)
    (F := fun s z => coord i z • f (s • omegaVec z)) (F' := G) (bound := fun _ => C) hk
    (Eventually.of_forall fun s => (H s).aestronglyMeasurable) (H r)
    ((hi.smul (dir_cont hd r hw)).aestronglyMeasurable)
    ((ae_restrict_mem angle_compact.measurableSet).mono fun z hz s hs => hC (s,z) ⟨hs,hz⟩)
    (integrable_const _) ?_).2
  filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz s hs
  have hs' : 0 < s := by linarith [hs.1]
  have hn : s • omegaVec z ≠ 0 := smul_ne_zero hs'.ne'
    (norm_pos_iff.mp (by rw [show ‖omegaVec z‖ = 1 from unitVec_norm hz.1 _]; norm_num))
  have hray : HasDerivAt (fun t : ℝ => t • omegaVec z) (omegaVec z) s := by
    simpa using (hasDerivAt_id' s).smul_const (omegaVec z)
  exact ((h.diff _ hn).comp_hasDerivAt s hray).const_smul (coord i z)

private lemma energy_add (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (r : ℝ)
    (g : Space → ℂ) (L : Space → Deriv3) (z : Angle) (hz : z ∈ angles) (hr : 0 < r) :
    let F := evalSphere f r z
    let G := evalSphere g r z
    let A := evalDir D r omegaVec z
    let B := evalDir L r omegaVec z
    let x := r • omegaVec z
    energyDensity Z β S τ x (f x + g x) (D x + L x) -
    (energyDensity Z β S τ x (g x) (L x) + energyDensity Z β S τ x (f x) (D x)) =
      (β+r^2) * (⟪B,A⟫_ℝ + (⟪evalDir L r latVec z,evalDir D r latVec z⟫_ℝ +
        ⟪evalDir L r lngVec z,evalDir D r lngVec z⟫_ℝ)) +
      r * (⟪G,A⟫_ℝ + ⟪B,F⟫_ℝ) + (2*(S r-τ)-2*Z*β/r)*⟪G,F⟫_ℝ := by
  rcases z with ⟨t,φ⟩
  have hn : ‖r • unitVec t φ‖ = r := by simp [norm_smul,unitVec_norm hz.1,abs_of_pos hr]
  dsimp only [evalDir,evalSphere,omegaVec,latVec,lngVec,Function.uncurry]
  have hE (M) := frame_energy M hz.1 φ
  simp only [energyDensity_eq,hn,hE]
  simp only [add_apply,map_smul,
    norm_add_sq_real,real_inner_smul_right,inner_add_left,inner_add_right]
  simp only [real_inner_comm (D _ _) (L _ _),real_inner_comm (f _) (g _),
    real_inner_comm (f _) (L _ _)]
  ring

private lemma cross_int {u v : Angle → ℂ} (hu : Continuous u) (hv : Continuous v) :
    IntegrableOn (fun z => ⟪u z,v z⟫_ℝ) angles := angle_int (by fun_prop)

theorem shifted_p_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (i : Fin 3) (p : Profile) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ r, 0 < r → moment i (f - pSpatial i p) r = 0) :
    qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S (f - pSpatial i p) - τ * ∫ x, ‖(f - pSpatial i p) x‖^2) := by
  let g := f - pSpatial i p
  let L := D - pGrad i p
  have hp := p_wave i p
  have hg : Wave g L := h.sub hp
  obtain ⟨iF,eF⟩ := h.energy_integral Z β hS τ
  obtain ⟨iA,eA⟩ := hg.energy_integral Z β hS τ
  obtain ⟨iP,eP⟩ := hp.energy_integral Z β hS τ
  rw [← eF,← eP,← eA,← sub_eq_zero, ← integral_add iP iA]
  have es := integral_sub iF (iP.add iA)
  simp only [Pi.add_apply] at es
  rw [← es]
  have ep := polar_integral (iF.sub' (iP.add iA))
  simp only [Pi.add_apply] at ep
  rw [ep]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  change 0 < r at hr
  refine (congrArg ((r^2) • ·) ?_).trans (smul_zero _)
  have ht := tangent_orthogonal i p hg (hm.sub (pSpatial_mean i p) h.value hp.value) hr (hz r hr)
  have hd : (∫ z in angles, coord i z • evalDir L r omegaVec z) = 0 :=
    (hg.moment_derivative i hr).unique ((hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hr) hz))
  have hv (z) (hz : z ∈ angles) :
      evalSphere (pSpatial i p) r z = coord i z • pRay p r :=
    pSpatial_ray i p (unitVec_norm hz.1 _)
  have hb (z) (hz : z ∈ angles) :
      evalDir (pGrad i p) r omegaVec z = coord i z • deriv (pRay p) r :=
    p_grad_ray i p hr (unitVec_norm hz.1 _)
  have hc := val_cont hg.value r
  have hL := dir_cont hg.derivative r unitVec_cont
  have hc' := val_cont hp.value r
  have hL' := dir_cont hp.derivative r unitVec_cont
  have h1 := cross_int hL' hL
  have h2 := cross_int (dir_cont hp.derivative r meridian_cont) (dir_cont hg.derivative r meridian_cont)
  have h3 := cross_int (dir_cont hp.derivative r lng_cont) (dir_cont hg.derivative r lng_cont)
  have h4 := cross_int hc' hL
  have h5 := cross_int hL' hc
  have h6 := cross_int hc' hc
  have H := integral_add (((h1.add (h2.add h3)).const_mul (β+r^2)).add
    ((h4.add h5).const_mul r)) (h6.const_mul (2*(S r-τ)-2*Z*β/r))
  simp only [Pi.add_apply] at H
  refine Eq.trans ?_ (H.trans ?_)
  · refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
    have he := energy_add (f := g) (D := L) Z β S τ r (pSpatial i p) (pGrad i p) z hz hr
    dsimp only at he
    rw [show ∀ x, g x + pSpatial i p x = f x from fun x => sub_add_cancel ..,
      show ∀ x, L x + pGrad i p x = D x from fun x => sub_add_cancel ..] at he
    exact he
  have a := integral_add ((h1.add (h2.add h3)).const_mul (β+r^2)) ((h4.add h5).const_mul r)
  have b := integral_add h1 (h2.add h3)
  simp only [Pi.add_apply] at a b
  rw [a,integral_const_mul,integral_const_mul,integral_const_mul,b,integral_add h2 h3,
    integral_add h4 h5]
  have H1 := pair_zero hL i hd _ hb
  have H4 := pair_zero hL i hd _ hv
  have H5 := pair_zero hc i (hz r hr) _ hb
  have H6 := pair_zero hc i (hz r hr) _ hv
  unfold pairingAngle at H1 H4 H5 H6 ht
  rw [H1,H4,H5,H6,ht]
  ring

theorem shifted_add_p (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (i : Fin 3) (p : Profile) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ r, 0 < r → moment i f r = 0) :
    qBetaScreened Z β S (f + pSpatial i p) - τ * (∫ x, ‖(f + pSpatial i p) x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S f - τ * ∫ x, ‖f x‖^2) := by
  have hp := p_wave i p
  have ha := h.add_scaled hp 1
  rw [one_smul,one_smul] at ha
  have h0 : MeanZero (f + pSpatial i p) := by
    intro r hr
    have i1 : IntegrableOn (fun z => f (r • omegaVec z)) angles := angle_int (val_cont h.value r)
    have i2 : IntegrableOn (fun z => pSpatial i p (r • omegaVec z)) angles :=
      angle_int (val_cont hp.value r)
    simp only [Pi.add_apply]
    rw [integral_add i1 i2,hm r hr,pSpatial_mean i p r hr,zero_add]
  have H := shifted_p_orthogonal Z β hS τ i p ha h0 (by
    rw [add_sub_cancel_right]
    exact hz)
  rw [add_sub_cancel_right] at H
  exact H

theorem p_pair_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    {i j : Fin 3} (hij : i ≠ j) (p q : Profile) :
    qBetaScreened Z β S (pSpatial j q + pSpatial i p) -
        τ * (∫ x, ‖(pSpatial j q + pSpatial i p) x‖^2) =
      (qBetaScreened Z β S (pSpatial i p) - τ * (∫ x, ‖pSpatial i p x‖^2)) +
      (qBetaScreened Z β S (pSpatial j q) - τ * ∫ x, ‖pSpatial j q x‖^2) :=
  shifted_add_p Z β hS τ i p (p_wave j q) (pSpatial_mean j q) (fun r _ => by
    simp [pSpatial_moment,hij])

def excess (β : ℝ) (f : Space → ℂ) (D : Space → Deriv3) (p : Triple) :=
  (β+p.1^2)/2 * (p.1^2 * (‖evalDir D p.1 latVec p.2‖^2 +
    ‖evalDir D p.1 lngVec p.2‖^2) - 6 * ‖evalSphere f p.1 p.2‖^2)

lemma excess_int (β : ℝ) (h : Wave f D) :
    Integrable (excess β f D) ((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
  have hv := h.value
  have hd := h.derivative
  have hw : Continuous omegaVec := unitVec_cont
  have hl : Continuous latVec := meridian_cont
  have hm := lng_cont
  have hx : Continuous (fun p : Triple => p.1 • omegaVec p.2) :=
    continuous_fst.smul (hw.comp continuous_snd)
  have hg : Continuous (excess β f D) :=
    ((continuous_const.add (continuous_fst.pow 2)).div_const _).mul
      (((continuous_fst.pow 2).mul (((hd.comp hx).clm_apply (hl.comp continuous_snd)).norm.pow 2
      |>.add (((hd.comp hx).clm_apply (hm.comp continuous_snd)).norm.pow 2))).sub
        (continuous_const.mul ((hv.comp hx).norm.pow 2)))
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp
    (h.compact.isCompact.union h.support.isCompact).isBounded
  rw [Measure.prod_restrict]
  let K := Icc (-R) R ×ˢ angles
  have hK : IsCompact K := isCompact_Icc.prod angle_compact
  have hi : IntegrableOn (excess β f D) K (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact hK
  refine hi.integrable_indicator hK.measurableSet |>.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod angle_compact.measurableSet)] with p hp
  by_cases h : p ∈ K
  · exact indicator_of_mem h _
  have hn : ‖omegaVec p.2‖ = 1 := unitVec_norm hp.2.1 _
  have he : p.1 • omegaVec p.2 ∉ tsupport f ∪ tsupport D := by
    intro ha
    exact h ⟨abs_le.mp (by simpa [norm_smul,hn] using hR ha),hp.2⟩
  rw [mem_union,not_or] at he
  simp [indicator_of_notMem h,excess,evalDir,evalSphere,image_eq_zero_of_notMem_tsupport he.1,
    image_eq_zero_of_notMem_tsupport he.2]

lemma ray_compact (hc : HasCompactSupport f) {w : Space} (hw : ‖w‖ = 1) :
    HasCompactSupport (fun r : ℝ => f (r • w)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space)).mp hc.isCompact.isBounded
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) ?_
  intro r hr
  exact image_eq_zero_of_notMem_tsupport fun hm => hr (by simpa [norm_smul,hw] using hR hm)

theorem Wave.ray_deriv (h : Wave f D) {w : Space} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ => f (s • w)) r = D (r • w) w := by
  have hn : r • w ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [hw]; norm_num))
  have hd : HasDerivAt (fun t : ℝ => t • w) w r := by simpa using (hasDerivAt_id' r).smul_const w
  exact ((h.diff _ hn).comp_hasDerivAt r hd).deriv

theorem excess_nonneg {β : ℝ} (hβ : 0 < β) (h : Wave f D) (hm : MeanZero f)
    (hz : ∀ i r, 0 < r → moment i f r = 0) {r : ℝ} (hr : 0 < r) :
    0 ≤ ∫ z in angles, excess β f D (r,z) := by
  have hi := sq_int (dir_cont h.derivative r meridian_cont)
  have hj := sq_int (dir_cont h.derivative r lng_cont)
  have hk := sq_int (val_cont h.value r)
  have he := integral_sub ((hi.add hj).const_mul (r^2)) (hk.const_mul 6)
  simp only [Pi.add_apply] at he
  dsimp only [excess,latVec]
  rw [integral_const_mul,he,integral_const_mul,integral_const_mul,integral_add hi hj]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (wave_poincare h hm hr 6 (.inr ⟨rfl,fun i => hz i r hr⟩)))

theorem angular_lower_two {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₂ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 τ u)
    (h : Wave f D) (hm : MeanZero f) (hz : ∀ i r, 0 < r → moment i f r = 0) :
    τ * (∫ x, ‖f x‖^2) ≤ qBetaScreened Z β S f := by
  obtain ⟨hi,he⟩ := h.energy_integral Z β hS τ
  rw [← sub_nonneg,← he,(polar_data hi).2]
  have hs := excess_int β h
  have hl : 0 ≤ ∫ p, excess β f D p ∂((volume.restrict (Ioi 0)).prod (volume.restrict angles)) := by
    rw [integral_prod _ hs]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      excess_nonneg hβ h hm hz hr)
  refine hl.trans (sub_nonneg.mp ?_)
  rw [← integral_sub (polar_data hi).1 hs,integral_prod_symm _ ((polar_data hi).1.sub' hs)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem angle_compact.measurableSet] with z hz
  have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
  have H := h₂ (rayTest hβ _ (h.ray _ hw) (ray_compact h.compact hw))
  rw [radialForm_eq_rayEnergy hβ Z hS] at H
  refine H.trans_eq (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  change 0 < r at hr
  have hn : ‖r • omegaVec z‖ = r := by simp [norm_smul,hw,abs_of_pos hr]
  rw [polarPull,smul_eq_mul,energyDensity_eq,hn,frame_energy _ hz.1 z.2]
  simp only [rayEnergy,rayKinetic,h.ray_deriv hw hr,map_smul,real_inner_smul_right,
    excess,evalSphere,evalDir,Nat.cast_ofNat]
  dsimp only [latVec,lngVec,omegaVec,Function.uncurry]
  field_simp
  ring

def pPart (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
  pSpatial i (pProject i hf hc)

def highPart (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :=
  angPart f - pPart 0 hf hc - pPart 1 hf hc - pPart 2 hf hc

theorem sp_decomposition (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    f = radialPart f + ∑ i, pPart i hf hc + highPart hf hc := by
  simp only [highPart,show angPart f = f - radialPart f from rfl,
    Fin.sum_univ_three]
  abel

private lemma projected_moment (i j : Fin 3) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (r : ℝ) :
    moment i (pPart j hf hc) r = if i = j then moment i f r else 0 := by
  rw [pPart,pSpatial_moment,pProject_ray]
  split_ifs with e
  · subst j
    rw [pAvg,smul_smul,mul_inv_cancel₀ pWeight_pos.ne',one_smul]
  rw [zero_smul]

private lemma angular_moment (i : Fin 3) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    moment i (angPart f) r = moment i f r := by
  have hr : Continuous (radialPart f) := (sphereAvg_smooth hf).continuous.comp continuous_norm
  change moment i (f-radialPart f) r = _
  rw [moment_sub i hf.continuous hr]
  have h : moment i (radialPart f) r = 0 := by
    refine Eq.trans ?_ ((integral_smul_const (μ := volume.restrict angles)
      (coord i) (sphereAvg f |r|)).trans (by rw [coord_zero,zero_smul]))
    refine setIntegral_congr_fun angle_compact.measurableSet fun z hz => ?_
    have hw : ‖omegaVec z‖ = 1 := unitVec_norm hz.1 _
    simp only [radialPart,norm_smul,hw,mul_one,Real.norm_eq_abs]
  rw [h,sub_zero]

theorem highPart_data (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∃ D, Wave (highPart hf hc) D) ∧ MeanZero (highPart hf hc) ∧
      ∀ i r, moment i (highPart hf hc) r = 0 := by
  have a := wave_angular hf hc
  have hp (i) : Wave (pPart i hf hc) (pGrad i (pProject i hf hc)) := p_wave i _
  have ha : MeanZero (angPart f) := fun r hr => angular_zero hf.continuous hr
  have h (i) : MeanZero (pPart i hf hc) := pSpatial_mean i _
  have b := a.sub (hp 0)
  have c := b.sub (hp 1)
  have hb := ha.sub (h 0) a.value (hp 0).value
  have hc' := hb.sub (h 1) b.value (hp 1).value
  refine ⟨⟨_,c.sub (hp 2)⟩,hc'.sub (h 2) c.value (hp 2).value,fun i r => ?_⟩
  rw [highPart,moment_sub i c.value (hp 2).value,moment_sub i b.value (hp 1).value,
    moment_sub i a.value (hp 0).value,angular_moment i hf]
  fin_cases i <;> simp [projected_moment]

def shifted (Z β : ℝ) (S : ℝ → ℝ) (τ : ℝ) (f : Space → ℂ) :=
  qBetaScreened Z β S f - τ * (∫ x, ‖f x‖^2)

theorem sp_shifted (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S) (τ : ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    shifted Z β S τ f = shifted Z β S τ (radialPart f) +
      (∑ i, shifted Z β S τ (pPart i hf hc)) + shifted Z β S τ (highPart hf hc) := by
  have a := wave_angular hf hc
  have hp (i) : Wave (pPart i hf hc) (pGrad i (pProject i hf hc)) := p_wave i _
  have ha : MeanZero (angPart f) := fun _ hr => angular_zero hf.continuous hr
  have h (i) : MeanZero (pPart i hf hc) := pSpatial_mean i _
  have b := a.sub (hp 0)
  have c := b.sub (hp 1)
  have hb := ha.sub (h 0) a.value (hp 0).value
  have hc' := hb.sub (h 1) b.value (hp 1).value
  have h0 : ∀ r, 0 < r → moment 0 (angPart f - pPart 0 hf hc) r = 0 := by
    intro r _
    rw [moment_sub _ a.value (hp 0).value,angular_moment _ hf]
    simp [projected_moment]
  have h1 : ∀ r, 0 < r → moment 1 (angPart f - pPart 0 hf hc - pPart 1 hf hc) r = 0 := by
    intro r _
    rw [moment_sub _ b.value (hp 1).value,moment_sub _ a.value (hp 0).value,angular_moment _ hf]
    simp [projected_moment]
  have h2 : ∀ r, 0 < r → moment 2 (highPart hf hc) r = 0 :=
    fun r _ => (highPart_data hf hc).2.2 2 r
  have e0 := shifted_p_orthogonal Z β hS τ 0 (pProject 0 hf hc) a ha h0
  have e1 := shifted_p_orthogonal Z β hS τ 1 (pProject 1 hf hc) b hb h1
  have e2 := shifted_p_orthogonal Z β hS τ 2 (pProject 2 hf hc) c hc' h2
  simp only [Fin.sum_univ_three,shifted,highPart,pPart,
    qBetaScreened_orthogonal Z β hS hf hc,mass_orthogonal hf hc]
  unfold pPart at e1 e2
  linarith

theorem sp_q_orthogonal (Z β : ℝ) {S : ℝ → ℝ} (hS : Continuous S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    qBetaScreened Z β S f = qBetaScreened Z β S (radialPart f) +
      (∑ i, qBetaScreened Z β S (pPart i hf hc)) + qBetaScreened Z β S (highPart hf hc) := by
  simpa [shifted] using sp_shifted Z β hS 0 hf hc

theorem sp_mass_orthogonal (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) = (∫ x, ‖radialPart f x‖^2) +
      (∑ i, ∫ x, ‖pPart i hf hc x‖^2) + ∫ x, ‖highPart hf hc x‖^2 := by
  have h : Continuous (fun _ : ℝ => (0:ℝ)) := continuous_const
  have H := sp_shifted 0 1 h 1 hf hc
  simp only [shifted,one_mul,Finset.sum_sub_distrib,sp_q_orthogonal 0 1 h hf hc] at H
  linarith

theorem sp_lower {Z β : ℝ} (hβ : 0 < β) {S : ℝ → ℝ} (hS : Continuous S)
    {τ : ℝ} (h₂ : ∀ u : RadialTestComplex, 0 ≤ radialFormComplex Z β S 2 τ u)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    shifted Z β S τ (radialPart f) + (∑ i, shifted Z β S τ (pPart i hf hc)) ≤ shifted Z β S τ f := by
  obtain ⟨⟨_,h⟩,hm,hz⟩ := highPart_data hf hc
  rw [sp_shifted Z β hS τ hf hc]
  exact le_add_of_nonneg_right (sub_nonneg.mpr
    (angular_lower_two hβ hS h₂ h hm (fun i r _ => hz i r)))

end Angular

/-- Scalar negative index with the argument order used by ChannelBounds. -/
def screenedIndex (Z : ℝ) (S : ℝ → ℝ) (β : ℝ) (ell : ℕ) (τ : ℝ) : ℕ∞ :=
  negIndexComplex (radialFormComplex Z β S ell τ)

namespace MultiLevel
open SecondPeriod (ChannelBounds OccupationBounds occupationLower)

def deficit (θ : ℝ) (levels : List ℚ) := (levels.map (fun τ => (τ:ℝ)-θ)).sum

def offset (θ : ℝ) (levels : List ℚ) (i : ℕ) :=
  if h : i < levels.length then (levels[i]:ℝ)-θ else 0

variable {index : ℝ → ℕ → ℝ → ℕ∞} {β θ : ℚ} {ell : ℕ} {levels : List ℚ}

theorem offset_nonpos (hb : ChannelBounds index β θ ell levels) (i : ℕ) :
    offset θ levels i ≤ 0 := by
  unfold offset
  split
  · rename_i h
    exact sub_nonpos.mpr (Rat.cast_le.mpr (hb.2.2.2 _ (List.getElem_mem h)).le)
  exact le_rfl

theorem offset_sum (hb : ChannelBounds index β θ ell levels) (d : ℕ) :
    deficit θ levels ≤ ∑ i : Fin d, offset θ levels i := by
  have he : deficit θ levels = ∑ i ∈ Finset.range levels.length, offset θ levels i := by
    rw [← Fin.sum_univ_eq_sum_range]
    clear hb
    induction levels with
    | nil => simp [deficit]
    | cons a l ih =>
      rw [List.length_cons,Fin.sum_univ_succ]
      have hs (i : Fin l.length) : offset θ (a::l) i.succ.val = offset θ l i.val := by
        simp [offset,i.isLt]
      simp_rw [hs]
      rw [← ih]
      simp [deficit,offset]
  rw [he, Fin.sum_univ_eq_sum_range (offset θ levels)]
  rcases le_total d levels.length with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono h)
      (fun i _ _ => offset_nonpos hb i)
  refine le_of_eq (Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_)
  simp only [Finset.mem_range] at hi
  simp [offset,hi]

end MultiLevel
end
end AtomicIonization.Unconditional
