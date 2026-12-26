module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ChannelSquare

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

def reflectOrb (v g : Orb) : Orb := g - (2 * ⟪v,g⟫_ℂ) • v

theorem reflectOrb_fix {v : Orb} (hv : perpZ 2 v) : reflectOrb v (hyd1s 2) = hyd1s 2 := by
  unfold perpZ at hv
  rw [reflectOrb,← inner_conj_symm,hv,map_zero,mul_zero,zero_smul,sub_zero]

theorem reflectOrb_norm {v : Orb} (hv : ‖v‖^2 = 1) (g : Orb) : ‖reflectOrb v g‖^2 = ‖g‖^2 := by
  rw [reflectOrb,norm_sub_sq (𝕜 := ℂ),inner_re_symm,inner_smul_left,map_mul (starRingEnd ℂ),map_ofNat,
    mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,norm_smul,norm_mul,mul_pow,hv,Complex.norm_ofNat]
  rw [show ∀ a : ℝ, RCLike.re (2 * (a:ℂ)) = 2*a from fun a => by
    change (2*(a:ℂ)).re = _
    simp [two_mul]]
  ring

theorem reflectOrb_involutive {v : Orb} (hv : ‖v‖^2 = 1) : Function.Involutive (reflectOrb v) := by
  intro g
  rw [reflectOrb,reflectOrb,inner_sub_right,inner_smul_right,he_inner_one hv]
  module

theorem reflectOrb_unitary {v : Orb} (hv : ‖v‖^2 = 1) :
    ∃ J : Orb ≃ₗᵢ[ℂ] Orb, ∀ g, J g = reflectOrb v g := by
  let e : Orb ≃ₗ[ℂ] Orb :=
    { toFun := reflectOrb v
      invFun := reflectOrb v
      left_inv := reflectOrb_involutive hv
      right_inv := reflectOrb_involutive hv
      map_add' := by
        intro f g
        simp only [reflectOrb,inner_add_right]
        module
      map_smul' := by
        intro c g
        simp only [reflectOrb,inner_smul_right,RingHom.id_apply]
        module }
  refine ⟨{ toLinearEquiv := e, norm_map' := fun g => ?_ },fun _ => rfl⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (reflectOrb_norm hv g)

namespace HeReflection
open HeWeight HeChannel
open OAI.Coulomb (norm_toLp_sq_complex inner_toLp_complex tensorPair_memLp
  integrable_star_mul memLp_fiber_ae)

def H (x : Space) : ℝ := ‖x‖^2 - 3/4

theorem one_moment (n : ℕ) :
    (∫ x, ‖x‖^n * ‖hyd1s 2 x‖^2) =
      8 / Real.pi * (4 * Real.pi * (n+2).factorial / 4^(n+3)) := by
  rw [← space_moment n (by norm_num : (0:ℝ) < 4),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hyd1s_ae (by norm_num : (0:ℝ) < 2)] with x hx
  rw [hx,hydFn_sq (by norm_num)]
  norm_num
  ring

theorem one_second : rSq (hyd1s 2) = 3/4 := by
  rw [rSq,one_moment]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem one_fourth : (∫ x, ‖x‖^4 * ‖hyd1s 2 x‖^2) = 45/32 := by
  rw [one_moment]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem one_wt : wt (hyd1s 2) :=
  Parity.wt_of_int _ (Integrable.of_integral_ne_zero (one_second.trans_ne (by norm_num)))

theorem Q_wt {f : Orb} (hf : wt f) : wt (Q₀Z 2 f) := by
  rw [Q₀Z_apply]
  apply Parity.wt_sub hf
  have h := one_wt
  unfold wt at h
  let a := ⟪hyd1s 2,f⟫_ℂ
  refine (memLp_congr_ae ?_).mp (h.const_smul a)
  filter_upwards [Lp.coeFn_smul a (hyd1s 2)] with x hx
  rw [hx,Pi.smul_apply,Pi.smul_apply,smul_comm]

theorem H_moment :
    (∫ x, H x^2 * ‖hyd1s 2 x‖^2) = 27/32 := by
  have h4 := Integrable.of_integral_ne_zero (one_fourth.trans_ne (by norm_num))
  have h2 := Parity.moment one_wt
  have h0 := (Lp.memLp (hyd1s 2)).norm.integrable_sq
  have he (x : Space) : H x^2 * ‖hyd1s 2 x‖^2 =
      ‖x‖^4 * ‖hyd1s 2 x‖^2 - 3/2 * (‖x‖^2 * ‖hyd1s 2 x‖^2) + 9/16 * ‖hyd1s 2 x‖^2 := by
    unfold H; ring
  simp_rw [he]
  rw [integral_add (h4.sub' (h2.const_mul _)) (h0.const_mul _),
    integral_sub h4 (h2.const_mul _),integral_const_mul,integral_const_mul,one_fourth,
    ← rSq,one_second,← lp_norm_sq,hyd1s_norm_sq (by norm_num)]
  norm_num

theorem H_mem : MemLp (fun x => (H x : ℂ) * hyd1s 2 x) 2 := by
  have hc : Continuous H := by unfold H; fun_prop
  apply (memLp_two_iff_integrable_sq_norm ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
    (Lp.memLp (hyd1s 2)).aestronglyMeasurable)).mpr
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact Integrable.of_integral_ne_zero (H_moment.trans_ne (by norm_num))

def He : Orb := H_mem.toLp _

theorem He_sq : ‖He‖^2 = 27/32 := by
  rw [He,norm_toLp_sq_complex]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact H_moment

theorem He_orth : perpZ 2 He := by
  have he : (∫ x, H x * ‖hyd1s 2 x‖^2) = 0 := by
    simp only [H,sub_mul]
    rw [integral_sub (Parity.moment one_wt)
      ((Lp.memLp (hyd1s 2)).norm.integrable_sq.const_mul _), integral_const_mul,← rSq,
      one_second,← lp_norm_sq,hyd1s_norm_sq (by norm_num)]
    norm_num
  rw [perpZ,orb_inner]
  refine Eq.trans ?_ (congrArg Complex.ofReal he |>.trans Complex.ofReal_zero)
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [H_mem.coeFn_toLp] with x hx
  rw [He,hx,mul_left_comm,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

def variance (φ : Wave) := heOneElectronR4 φ - 3/2 * heOneElectronR2 φ + 9/16

theorem H_wave {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    MemLp (waveFn (weighted H φ)) 2 ∧ waveMass (weighted H φ) = variance φ := by
  have h0 := h.mem.norm.integrable_sq
  have h2 := h.radius_integrable
  have h4 := h.radius_fourth_integrable
  have he (p : P) : H p.1 ^ 2 * ‖waveFn φ p‖^2 =
      ‖p.1‖^4 * ‖φ p.1 p.2‖^2 - 3/2 * (‖p.1‖^2 * ‖φ p.1 p.2‖^2) + 9/16 * ‖φ p.1 p.2‖^2 := by
    unfold H waveFn; ring
  constructor
  · refine weight_mem h.mem (w := fun p : P => H p.1) (by unfold H; fun_prop) ?_
    change Integrable (fun p : P => H p.1 ^ 2 * ‖waveFn φ p‖^2)
    simp_rw [he]
    exact (h4.sub (h2.const_mul _)).add (h0.const_mul _)
  simp only [waveMass,weighted_sq,he]
  rw [integral_add (h4.sub' (h2.const_mul _)) (h0.const_mul _),
    integral_sub h4 (h2.const_mul _),integral_const_mul,integral_const_mul,h.mass,mul_one]
  rfl

abbrev Pair := Lp ℂ 2 (volume : Measure P)

def tensor (v g : Orb) : Pair :=
  (tensorPair_memLp (Lp.memLp v) (Lp.memLp g).star).toLp _

theorem tensor_sq (v g : Orb) : ‖tensor v g‖^2 = ‖v‖^2 * ‖g‖^2 := by
  rw [tensor,norm_toLp_sq_complex,lp_norm_sq,lp_norm_sq]
  simp only [Pi.star_apply,norm_mul,norm_star,mul_pow]
  rw [integral_prod_mul (fun x => ‖v x‖^2) (fun z => ‖g z‖^2)]

theorem tensor_orth {v : Orb} (hv : perpZ 2 v) (a b : Orb) :
    ⟪tensor (hyd1s 2) a,tensor v b⟫_ℂ = 0 := by
  rw [tensor,tensor,inner_toLp_complex]
  refine Eq.trans (b := ∫ p : P, (star (hyd1s 2 p.1) * v p.1) * (a p.2 * star (b p.2))) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with p
    simp only [Pi.star_apply,star_mul',star_star]
    ring
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x => star (hyd1s 2 x)*v x)
    (fun y => a y*star (b y)),← orb_inner,show ⟪hyd1s 2,v⟫_ℂ = 0 from hv,zero_mul]

theorem tensor_pair {φ : Wave} (hm : MemLp (waveFn φ) 2) (v g : Orb) :
    ⟪tensor v g,hm.toLp _⟫_ℂ = ⟪Rφ φ v,g⟫_ℂ := by
  rw [tensor,inner_toLp_complex,Rφ_pairing hm]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.star_apply,star_mul',star_star]
  ring

theorem reflection_bound {φ : Wave} (hm : MemLp (waveFn φ) 2 volume)
    (hw : MemLp (waveFn (weighted H φ)) 2 volume) {v : Orb} (hv : perpZ 2 v) (hn : ‖v‖^2 = 1) :
    let k := hm.toLp _
    let W := hw.toLp _
    let J := k - (2:ℂ) • tensor v (Rφ φ v)
    ‖J‖^2 = ‖k‖^2 ∧
    ‖⟪W,J⟫_ℂ‖ ≤ ‖Rφ φ He‖ * ‖Rφ φ (hyd1s 2)‖ +
      ‖W‖ * Real.sqrt (waveMass φ - ‖Rφ φ (hyd1s 2)‖^2) := by
  intro k W J
  let p := tensor (hyd1s 2) (Rφ φ (hyd1s 2))
  have hj : ‖J‖^2 = ‖k‖^2 := by
    unfold J k
    rw [norm_sub_sq (𝕜 := ℂ),inner_re_symm,inner_smul_left,map_ofNat,tensor_pair hm,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,norm_smul,
      mul_pow,Complex.norm_ofNat,tensor_sq,hn]
    rw [show ∀ a : ℝ, RCLike.re (2 * (a:ℂ)) = 2*a from fun a => by
      change (2*(a:ℂ)).re = _
      simp [two_mul]]
    ring
  refine ⟨hj,?_⟩
  have hq : ‖J-p‖^2 = waveMass φ - ‖Rφ φ (hyd1s 2)‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),hj,inner_re_symm]
    unfold J k p
    rw [inner_sub_right,inner_smul_right,tensor_orth hv,tensor_pair hm,mul_zero,sub_zero,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
      tensor_sq,hyd1s_norm_sq (by norm_num),norm_toLp_sq_complex]
    change waveMass φ - 2 * ‖Rφ φ (hyd1s 2)‖^2 + _ = _
    ring
  have hr : Rφ (weighted H φ) (hyd1s 2) = Rφ φ He := by
    apply Lp.ext
    filter_upwards [Rφ_ae hw (hyd1s 2),Rφ_ae hm He] with z hx hy
    rw [hx,hy,kernelFn,kernelFn]
    apply integral_congr_ae
    filter_upwards [H_mem.coeFn_toLp] with x ht
    simp only [He,ht,weighted,Complex.star_def,map_mul,Complex.conj_ofReal]
    ring
  have he : ‖⟪W,p⟫_ℂ‖ = ‖⟪Rφ φ He,Rφ φ (hyd1s 2)⟫_ℂ‖ := by
    rw [← inner_conj_symm W p,Complex.norm_conj]
    unfold W p
    rw [tensor_pair hw,hr]
  rw [← hq,Real.sqrt_sq (norm_nonneg _)]
  have hi : ⟪W,J⟫_ℂ = ⟪W,p⟫_ℂ + ⟪W,J-p⟫_ℂ := by
    rw [inner_sub_right _ J p]; ring
  rw [hi]
  exact (norm_add_le _ _).trans (add_le_add (he.trans_le (norm_inner_le_norm _ _))
    (norm_inner_le_norm _ _))

end HeReflection

namespace HeReflection
open HeWeight HeChannel OAI.Coulomb

theorem kernel_shift {φ : Wave} (hm : MemLp (waveFn φ) 2)
    (h4 : MemLp (waveFn (weighted radius2 φ)) 2) (hw : MemLp (waveFn (weighted H φ)) 2)
    (v : Orb) :
    Rφ (weighted H φ) v = Rφ (weighted radius2 φ) v - (3/4:ℂ) • Rφ φ v := by
  apply Lp.ext
  filter_upwards [Rφ_ae hw v,Rφ_ae hm v,Rφ_ae h4 v,
    Lp.coeFn_sub (Rφ (weighted radius2 φ) v) ((3/4:ℂ) • Rφ φ v),
    Lp.coeFn_smul (3/4:ℂ) (Rφ φ v),memLp_fiber_ae (flipWave_mem h4),
    memLp_fiber_ae (flipWave_mem hm)] with z hz h1 h2 hs ht h3 h5
  have hi : Integrable (fun x => star (weighted radius2 φ x z) * v x) :=
    integrable_star_mul h3 (Lp.memLp v)
  have hj : Integrable (fun x => star (φ x z) * v x) := integrable_star_mul h5 (Lp.memLp v)
  rw [hz,hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,h1,h2,kernelFn,kernelFn,kernelFn,
    ← integral_const_mul,← integral_sub hi (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weighted,H,radius2,Complex.star_def,map_mul,Complex.conj_ofReal]
  push_cast
  ring

theorem centered_pair {φ : Wave} (hm : MemLp (waveFn φ) 2) (hp : wtPair φ)
    (hw : MemLp (waveFn (weighted H φ)) 2) :
    ⟪hw.toLp _,hm.toLp _⟫_ℂ = ((heOneElectronR2 φ - 3/4*waveMass φ : ℝ) : ℂ) := by
  rw [inner_toLp_complex,heOneElectronR2,waveMass,← integral_const_mul,
    ← integral_sub hp (hm.norm.integrable_sq.const_mul _),← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  simp only [waveFn,weighted,H,Complex.star_def,map_mul,Complex.conj_ofReal,mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul]
  rw [sub_mul]

theorem single_bound {φ : Wave} (hm : MemLp (waveFn φ) 2) (hp : wtPair φ)
    (h4 : MemLp (waveFn (weighted radius2 φ)) 2)
    (hw : MemLp (waveFn (weighted H φ)) 2) {v : Orb} (hv : perpZ 2 v) (hn : ‖v‖^2 = 1) :
    heOneElectronR2 φ - 2 * (radialPair φ v).re + (10/9)^2 * ‖Rφ φ v‖^2 ≤
    3/4 * waveMass φ + ‖Rφ φ He‖ * ‖Rφ φ (hyd1s 2)‖ +
      Real.sqrt (waveMass (weighted H φ)) * Real.sqrt (waveMass φ - ‖Rφ φ (hyd1s 2)‖^2) := by
  have hb := (Complex.re_le_norm _).trans (reflection_bound hm hw hv hn).2
  have ha : ‖hw.toLp _‖ = Real.sqrt (waveMass (weighted H φ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_toLp_sq_complex]
    rfl
  have he : (⟪hw.toLp _,tensor v (Rφ φ v)⟫_ℂ).re =
      (radialPair φ v).re - 3/4 * ‖Rφ φ v‖^2 := by
    rw [show (⟪hw.toLp _,tensor v (Rφ φ v)⟫_ℂ).re = (⟪tensor v (Rφ φ v),hw.toLp _⟫_ℂ).re from
      inner_re_symm (𝕜 := ℂ) _ _,tensor_pair hw,kernel_shift hm h4 hw,inner_sub_left,inner_smul_left,
      inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
      Complex.sub_re,radialPair,show (3/4:ℂ) = ((3/4 : ℝ) : ℂ) by norm_num,
      Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [inner_sub_right,centered_pair hm hp hw,inner_smul_right,Complex.sub_re,Complex.ofReal_re,
    show ∀ z : ℂ, (2*z).re = 2*z.re from fun z => by simp [two_mul],he,ha] at hb
  linarith only [hb,sq_nonneg ‖Rφ φ v‖]

theorem projection_root {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    Real.sqrt (waveMass (weighted H (residualZ 2 φ))) ≤ Real.sqrt (variance φ) := by
  rw [← weighted_residual, ← (H_wave h).2,residual_pythagoras (H_wave h).1]
  exact Real.sqrt_le_sqrt (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _))

theorem residual_H_mem {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    MemLp (waveFn (weighted H (residualZ 2 φ))) 2 := by
  rw [← weighted_residual]
  exact residualZ_mem 2 (H_wave h).1

theorem scalar {t a b c d m n r s : ℝ} (ht : 0 ≤ t)
    (ha : a^2 ≤ 27/32 * t) (hb : b^2 ≤ 27/32 * t) (hc : c^2 + d^2/2 ≤ 1)
    (hm : m ≤ Real.sqrt t) (hn : n ≤ Real.sqrt t)
    (hr : 0 ≤ r) (hs : s ≤ r) (hn' : 0 ≤ n) :
    a*c + b*d/2 + r*m + s*n/2 ≤ Real.sqrt (3/2*t) *
      (Real.sqrt (27/32) + Real.sqrt (3/2) * r) := by
  have he : a*c+b*d/2 ≤ Real.sqrt (3/2*t)*Real.sqrt (27/32) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ a^2+b^2/2 by positivity)
    nlinarith only [h,ha,hb,sq_nonneg (a*d-b*c)]
  have hx : Real.sqrt (3/2*t) * Real.sqrt (3/2) = 3/2*Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num),mul_right_comm,← sq,Real.sq_sqrt (by norm_num)]
  rw [mul_add,← mul_assoc,hx]
  linarith only [he,mul_le_mul_of_nonneg_left hm hr,
    mul_le_mul_of_nonneg_left hn hr,mul_le_mul_of_nonneg_right hs hn']

end HeReflection

open HeReflection HeWeight HeChannel in
theorem center_reflection (φ : Wave) (h : Good φ) (v : Orb) (hv : perpZ 2 v)
    (_hw : wt v) (hn : ‖v‖^2 = 1) :
    centerTerm 2 φ v ≤ 3/4*Tφ 2 φ + Real.sqrt (3/2*heProjectedOccupancy φ) *
      (Real.sqrt (27/32) + Real.sqrt (3/2*(heOneElectronR4 φ - 3/2*heOneElectronR2 φ + 9/16))) := by
  obtain ⟨u,hu⟩ := h.1.coreBound
  have hm : MemLp (waveFn φ) 2 := h.1.mem
  have hr := residualZ_mem 2 hm
  have hi := single_bound hm h.1.radius_integrable (fourth h.1) (H_wave h.1).1 hv hn
  have hj := single_bound hr (residual_wt h.1) (fourth_residual h.1) (residual_H_mem h.1) hv hn
  have ht : 0 ≤ heProjectedOccupancy φ := integral_nonneg fun _ => sq_nonneg _
  have ha := (he_kernel_on_complement hu He He_orth).1
  have hb := Rφ_sq hr He
  rw [He_sq,mul_comm] at ha
  rw [He_sq,he_residual_mass hu,mul_comm] at hb
  have he := residualZ_mass (by norm_num : (0:ℝ) < 2) hm hu.symm_ae
  rw [hu.mass,he_residual_mass hu] at he
  have hd := Rφ_sq hr (hyd1s 2)
  rw [hyd1s_norm_sq (by norm_num),he_residual_mass hu,mul_one] at hd
  have hc : ‖Rφ φ (hyd1s 2)‖^2 + ‖Rφ (residualZ 2 φ) (hyd1s 2)‖^2/2 ≤ 1 := by
    linarith only [he,hd,ht]
  have hm' : Real.sqrt (waveMass φ - ‖Rφ φ (hyd1s 2)‖^2) ≤ Real.sqrt (heProjectedOccupancy φ) :=
    by rw [hu.mass,← he]
  have hn' : Real.sqrt (waveMass (residualZ 2 φ) - ‖Rφ (residualZ 2 φ) (hyd1s 2)‖^2) ≤
      Real.sqrt (heProjectedOccupancy φ) := by
    rw [he_residual_mass hu]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
  have hs := scalar ht ha hb hc hm' hn' (Real.sqrt_nonneg _) (projection_root h.1) (Real.sqrt_nonneg _)
  rw [(H_wave h.1).2] at hi
  rw [center_eq h.1,Mθ,Tφ,Cnorm,Nat.cast_ofNat,← residualZ_kernel (by norm_num) hm,
    ← residual_radius h.1,← show variance φ = heOneElectronR4 φ - 3/2*heOneElectronR2 φ + 9/16 from rfl,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2) (variance φ)]
  rw [hu.mass] at hi hs
  linarith only [hi,hj,hs]

end
end AtomicIonization.Unconditional
