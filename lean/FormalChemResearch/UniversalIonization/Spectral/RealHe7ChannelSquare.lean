module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Parity
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Rotation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

namespace HeChannel
open HeWeight

def radius2 (x : Space) : ℝ := ‖x‖^2
def radialPair (φ : Wave) (v : Orb) := ⟪Rφ (weighted radius2 φ) v,Rφ φ v⟫_ℂ

theorem fourth {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    MemLp (waveFn (weighted radius2 φ)) 2 := by
  refine weight_mem h.mem (w := fun p : P => ‖p.1‖^2) (by fun_prop) ?_
  simpa only [← pow_mul] using h.radius_fourth_integrable

theorem fourth_residual {φ : Wave} (h : IsHeGroundSpatialSinglet φ) :
    MemLp (waveFn (weighted radius2 (residualZ 2 φ))) 2 := by
  rw [← weighted_residual]
  exact residualZ_mem 2 (fourth h)
end HeChannel

namespace HeChannel
open HeWeight
open OAI.Coulomb (integrable_star_mul fiberContract_memLp fiberContract tensorPair_memLp)

theorem kernel_cross {φ ψ : Wave} (hm : MemLp (waveFn φ) 2) (hn : MemLp (waveFn ψ) 2)
    (f g : Orb) : ⟪Lχ φ f,swapTri (Lχ ψ g)⟫_ℂ = ⟪Rφ ψ f,Rφ φ g⟫_ℂ := by
  let F (p : P × Space) := (ψ p.1.1 p.2 * star (f p.1.1)) * (star (φ p.1.2 p.2) * g p.1.2)
  have he : (fun p => star (Lχ φ f (xyz p)) * swapTri (Lχ ψ g) (xyz p)) =ᵐ[volume] F := by
    filter_upwards [xyz_mp.quasiMeasurePreserving.ae (Lχ_ae hm f),
      xyz_mp.quasiMeasurePreserving.ae (swap_Lχ_ae hn g)] with p hp hq
    have h0 : xyz p 0 = p.1.1 := triJoin_zero p.1.1 (pairJoin (p.1.2,p.2))
    have h1 : xyz p 1 = p.1.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 0
    have h2 : xyz p 2 = p.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 1
    unfold F
    rw [hp,hq,h0,h1,h2,star_mul']
    ring
  have hi := (xyz_mp.integrable_comp_of_integrable
    (integrable_star_mul (Lp.memLp (Lχ φ f)) (Lp.memLp (swapTri (Lχ ψ g))))).congr he
  rw [L2.inner_def,← xyz_mp.integral_comp',orb_inner]
  simp only [RCLike.inner_apply,← Complex.star_def,mul_comm (swapTri _ _)]
  rw [integral_congr_ae he,Measure.volume_eq_prod,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [Rφ_ae hn f,Rφ_ae hm g] with z hf hg
  rw [hf,hg,Measure.volume_eq_prod,integral_prod_mul
    (fun x => ψ x z * star (f x)) (fun y => star (φ y z) * g y)]
  simp only [kernelFn,Complex.star_def,← integral_conj,map_mul,starRingEnd_self_apply]

theorem adjoint_eval {φ : Wave} (hm : MemLp (waveFn φ) 2) (g : Orb) :
    ∀ᵐ x, (Rφ φ).adjoint g x = ∫ z, φ x z * g z := by
  have ha := fiberContract_memLp (Lp.memLp g).star hm
  have he : (Rφ φ).adjoint g = ha.toLp _ := by
    apply ext_inner_left ℂ
    intro f
    have hi : Integrable (fun p : P => waveFn φ p * (star (f p.1) * g p.2)) :=
      hm.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp g))
    rw [ContinuousLinearMap.adjoint_inner_right,Rφ_pairing hm,orb_inner,Measure.volume_eq_prod,
      integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx,fiberContract,← integral_const_mul]
    simp only [Pi.star_apply,star_star,waveFn,mul_comm,mul_assoc]
  rw [he]
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]
  simp only [fiberContract,Pi.star_apply,star_star,waveFn,mul_comm]

theorem kernel_weight {φ : Wave} (hm : MemLp (waveFn φ) 2) {w : Space → ℝ}
    (hw : MemLp (waveFn (weighted w φ)) 2) (f g : Orb) :
    Integrable (fun x => (w x : ℂ) * star (f x) * (Rφ φ).adjoint g x) ∧
    (∫ x, (w x : ℂ) * star (f x) * (Rφ φ).adjoint g x) = ⟪Rφ (weighted w φ) f,g⟫_ℂ := by
  have hi : Integrable (fun p : P => waveFn (weighted w φ) p * (star (f p.1) * g p.2)) :=
    hw.integrable_mul (tensorPair_memLp (Lp.memLp f).star (Lp.memLp g))
  have he : (fun x => (w x : ℂ) * star (f x) * (Rφ φ).adjoint g x) =ᵐ[volume]
      fun x => ∫ z, waveFn (weighted w φ) (x,z) * (star (f x) * g z) := by
    filter_upwards [adjoint_eval hm g] with x hx
    rw [hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [waveFn,weighted]
    ring
  rw [Rφ_pairing hw,Measure.volume_eq_prod,integral_prod _ hi]
  exact ⟨hi.integral_prod_left.congr he.symm,integral_congr_ae he⟩

theorem gamma_split {φ : Wave} (hm : MemLp (waveFn φ) 2) (v : Orb) :
    Cγ 2 φ v = γ φ v + (2⁻¹:ℂ) • γ (residualZ 2 φ) v := by
  apply ext_inner_left ℂ
  intro f
  rw [← Cpair_eq 2 (by decide),inner_add_right,inner_smul_right,γ_inner,γ_inner,Cpair,
    residualZ_kernel (by norm_num) hm,residualZ_kernel (by norm_num) hm,Nat.cast_ofNat]
  ring

private theorem sum_ae (f g : Orb) :
    ∀ᵐ x, (f + (2⁻¹:ℂ) • g : Orb) x = f x + (2⁻¹:ℂ) * g x := by
  filter_upwards [Lp.coeFn_add f ((2⁻¹:ℂ) • g),Lp.coeFn_smul (2⁻¹:ℂ) g] with x hx hy
  rw [hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul]

theorem center_eq {φ : Wave} (h : IsHeGroundSpatialSinglet φ) (v : Orb) :
    centerTerm 2 φ v = Mθ φ - 2 * ((radialPair φ v).re +
      (radialPair (residualZ 2 φ) v).re / 2) + (10/9)^2 * Cnorm 2 φ v := by
  have ha := kernel_weight (φ := φ) h.mem (fourth h) v (Rφ φ v)
  have hb := kernel_weight (residualZ_mem 2 h.mem) (fourth_residual h) v (Rφ (residualZ 2 φ) v)
  have he : (∫ x, ((‖x‖^2 : ℝ) : ℂ) * star (v x) * Cγ 2 φ v x) =
      radialPair φ v + radialPair (residualZ 2 φ) v / 2 := by
    rw [radialPair,radialPair,← ha.2,← hb.2,← integral_div,← integral_add ha.1 (hb.1.div_const _),
      gamma_split h.mem]
    apply integral_congr_ae
    filter_upwards [sum_ae (γ φ v) (γ (residualZ 2 φ) v)] with x hx
    rw [hx]
    change ((‖x‖^2 : ℝ) : ℂ) * star (v x) * (γ φ v x + (2⁻¹:ℂ) * γ (residualZ 2 φ) v x) =
      ((‖x‖^2 : ℝ) : ℂ) * star (v x) * γ φ v x +
      ((‖x‖^2 : ℝ) : ℂ) * star (v x) * γ (residualZ 2 φ) v x / 2
    ring
  rw [centerTerm,he,Complex.add_re,Complex.div_ofNat_re]

def axis (i : Fin 3) (x : Space) := x i
def xwave (i : Fin 3) := weighted (axis i)

theorem xmem {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ) (i : Fin 3) :
    MemLp (waveFn (xwave i φ)) 2 := by
  refine weight_mem hm (w := fun p : P => p.1 i) (by fun_prop) ?_
  refine hw.mono_nonneg (((show Continuous (fun p : P => p.1 i ^ 2) by fun_prop).aestronglyMeasurable).mul
    hm.norm.integrable_sq.aestronglyMeasurable) (ae_of_all _ fun _ => by positivity) ?_
  filter_upwards with p
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [Real.norm_eq_abs,sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le p.1 i) 2

theorem xkernel {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    {v : Orb} (hv : wt v) (i : Fin 3) :
    Rφ (xwave i φ) v = Rφ φ (coordMul i v) := by
  apply Lp.ext
  filter_upwards [Rφ_ae (xmem hm hw i) v,Rφ_ae hm (coordMul i v)] with z hz hz'
  rw [hz,hz',kernelFn,kernelFn]
  apply integral_congr_ae
  filter_upwards [coordMul_ae hv i] with x hx
  simp only [xwave,weighted,axis,hx,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  ring

theorem sum_kernel {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    (h4 : MemLp (waveFn (weighted radius2 φ)) 2) {v : Orb} (hv : wt v) (g : Orb) :
    (∑ i, ⟪Rφ (xwave i φ) (coordMul i v),g⟫_ℂ) = ⟪Rφ (weighted radius2 φ) v,g⟫_ℂ := by
  have hi (i) : Integrable (fun p : P => waveFn (xwave i φ) p *
      (star (coordMul i v p.1) * g p.2)) :=
    (xmem hm hw i).integrable_mul (tensorPair_memLp (Lp.memLp _).star (Lp.memLp g))
  simp_rw [fun i => Rφ_pairing (xmem hm hw i) (coordMul i v) g]
  rw [← integral_finsetSum _ (fun i _ => hi i),Rφ_pairing h4]
  have ha : ∀ᵐ p : P, ∀ i, coordMul i v p.1 = p.1 i • v p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr (coordMul_ae hv))
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  simp only [waveFn,xwave,weighted,axis,hp,Complex.real_smul,Complex.star_def,map_mul,
    Complex.conj_ofReal,radius2,EuclideanSpace.real_norm_sq_eq,Complex.ofReal_sum,
    Complex.ofReal_pow,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coord_sum {v : Orb} (hv : wt v) : ∑ i, ‖coordMul i v‖^2 = rSq v := by
  simp only [lp_norm_sq]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (coordMul i v)).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (coordMul_ae hv)] with x hx
  simp only [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]

theorem xmass {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ) :
    ∑ i, waveMass (xwave i φ) = heOneElectronR2 φ := by
  unfold waveMass
  rw [← integral_finsetSum _ (fun i _ => (xmem hm hw i).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [xwave,weighted_sq,axis,waveFn,EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]

end HeChannel

namespace HeChannel
open HeWeight

theorem orthogonal {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    (hr : RotationInvariant φ) (i : Fin 3) (v w : Orb) :
    ⟪Lχ φ v,Lχ (xwave i φ) w⟫_ℂ = 0 := by
  let F (p : P) := star (waveFn φ p) * waveFn (xwave i φ) p
  have hz : (∫ p, F p) = 0 := by
    have he : (∫ p, F p) = -(∫ p, F p) := by
      let O : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
      have mp : MeasurePreserving (O.toHomeomorph.toMeasurableEquiv.prodCongr
          O.toHomeomorph.toMeasurableEquiv) := O.measurePreserving.prod O.measurePreserving
      conv_lhs => rw [← mp.integral_comp']
      rw [← integral_neg]
      apply integral_congr_ae
      have hn : ∀ᵐ p : P, φ (-p.1) (-p.2) = φ p.1 p.2 := hr (LinearIsometryEquiv.neg ℝ)
      filter_upwards [hn] with p hp
      change F (-p.1,-p.2) = -F p
      simp [F,waveFn,xwave,weighted,axis,hp]
    linear_combination he / 2
  let e := ((MeasurableEquiv.refl Space).prodCongr pairJoin.toHomeomorph.toMeasurableEquiv).trans
    triJoin.toHomeomorph.toMeasurableEquiv
  have mp : MeasurePreserving e := triJoin_mp.comp ((MeasurePreserving.id _).prod pairJoin_mp)
  rw [L2.inner_def,← mp.integral_comp']
  refine Eq.trans (b := ∫ p : Space × P, (star (v p.1) * w p.1) * F p.2) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [mp.quasiMeasurePreserving.ae (Lχ_ae hm v),
      mp.quasiMeasurePreserving.ae (Lχ_ae (xmem hm hw i) w)] with p hp hq
    rw [hp,hq,RCLike.inner_apply]
    change w p.1 * waveFn (xwave i φ) p.2 * conj (v p.1 * waveFn φ p.2) = _
    simp only [F,Complex.star_def,map_mul]
    ring
  rw [Measure.volume_eq_prod,integral_prod_mul (fun x => star (v x)*w x) F,hz,mul_zero]

def diff (φ : Wave) (v : Orb) (i : Fin 3) : TriL :=
  Lχ φ (coordMul i v) - Lχ (xwave i φ) v

def symm (a : TriL) : TriL := HeSpatial.c • (a + swapTri a)

theorem diff_ae {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    {v : Orb} (hv : wt v) (i : Fin 3) :
    ∀ᵐ x, diff φ v i x = ((x 0 i - x 1 i : ℝ) : ℂ) * Lχ φ v x := by
  have ha : ∀ᵐ x : Configuration 3, coordMul i v (x 0) = x 0 i • v (x 0) := by
    have ht : ∀ᵐ p : Space × X, coordMul i v p.1 = p.1 i • v p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (coordMul_ae hv i)
    exact triSplit_mp.quasiMeasurePreserving.ae ht
  filter_upwards [ha,Lχ_ae hm (coordMul i v),Lχ_ae (xmem hm hw i) v,Lχ_ae hm v,
    Lp.coeFn_sub (Lχ φ (coordMul i v)) (Lχ (xwave i φ) v)] with x hx hp hq hr hs
  rw [diff,hs,Pi.sub_apply,hp,hq,hr,hx]
  simp only [Complex.real_smul,xwave,weighted,axis,Complex.ofReal_sub]
  ring

theorem symm_ae {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    {v : Orb} (hv : wt v) (i : Fin 3) :
    ∀ᵐ x, symm (diff φ v i) x = ((x 0 i - x 1 i : ℝ) : ℂ) * Jχ φ v x := by
  let a := diff φ v i
  have hd := diff_ae hm hw hv i
  filter_upwards [hd,swapTri_ae a,swapTri_ae (Lχ φ v),
    (permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1)).quasiMeasurePreserving.ae hd,
    Lp.coeFn_add a (swapTri a),Lp.coeFn_smul HeSpatial.c (a+swapTri a),
    Lp.coeFn_sub (Lχ φ v) (swapTri (Lχ φ v)),
    Lp.coeFn_smul HeSpatial.c (Lχ φ v - swapTri (Lχ φ v))] with x hx hs ht hu ha hb hc hd'
  change a x = _ at hx
  rw [permuteConfiguration_apply] at hu
  change HeChannel.symm a x = _
  rw [symm,hb,Pi.smul_apply,ha,Pi.add_apply,hx,hs,show a (x ∘ Equiv.swap 0 1) = _ from hu,
    Jχ_apply,hd',Pi.smul_apply,hc,Pi.sub_apply,ht]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    smul_eq_mul,Complex.ofReal_sub]
  ring

theorem separate {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    {v : Orb} (hv : wt v) :
    channelMom 2 φ v = ∑ i, (‖diff φ v i‖^2 + ‖symm (diff φ v i)‖^2) := by
  have hi (i) := (Lp.memLp (diff φ v i)).norm.integrable_sq
  have hj (i) := (Lp.memLp (symm (diff φ v i))).norm.integrable_sq
  have hh (i) : Integrable (fun x => ‖diff φ v i x‖^2 + ‖symm (diff φ v i) x‖^2) :=
    (hi i).add (hj i)
  simp only [lp_norm_sq,← integral_add (hi _) (hj _)]
  rw [← integral_finsetSum _ (fun i _ => hh i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (diff_ae hm hw hv),ae_all_iff.mpr (symm_ae hm hw hv)]
    with x hx hy
  simp only [hx,hy,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    dxy,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,Finset.sum_mul,mul_add,Finset.sum_add_distrib]

theorem symm_sq (a : TriL) :
    ‖symm a‖^2 = ‖a‖^2 + (⟪a,swapTri a⟫_ℂ).re := by
  have hc : ‖HeSpatial.c‖^2 = 1/2 := by
    rw [HeSpatial.c,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  rw [symm,norm_smul,mul_pow,hc,norm_add_sq (𝕜 := ℂ),swapTri.norm_map]
  change 1/2 * (‖a‖^2 + 2 * (⟪a,swapTri a⟫_ℂ).re + ‖a‖^2) = _
  ring

theorem one_axis {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    (hr : RotationInvariant φ) {v : Orb} (hv : wt v) (hn : ‖v‖^2 = 1) (i : Fin 3) :
    ‖diff φ v i‖^2 + ‖symm (diff φ v i)‖^2 =
      2 * (‖coordMul i v‖^2 * waveMass φ + waveMass (xwave i φ)) +
      2 * ‖Rφ φ (coordMul i v)‖^2 -
      2 * (⟪Rφ (xwave i φ) (coordMul i v),Rφ φ v⟫_ℂ).re := by
  have hi := xmem hm hw i
  have hs (a b : TriL) : (⟪b,swapTri a⟫_ℂ).re = (⟪a,swapTri b⟫_ℂ).re := by
    rw [← inner_conj_symm b (swapTri a),Complex.conj_re,
      ← swapTri.inner_map_map (swapTri a) b,swapTri_sq]
  rw [symm_sq,diff,norm_sub_sq (𝕜 := ℂ),orthogonal hm hw hr,Lχ_norm hm,Lχ_norm hi,hn,
    map_sub,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,hs (Lχ φ (coordMul i v)) (Lχ (xwave i φ) v),Lχ_cross hm,Lχ_cross hi,kernel_cross hm hi,
    xkernel hm hw hv]
  simp only [map_zero,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem expansion {φ : Wave} (hm : MemLp (waveFn φ) 2) (hw : wtPair φ)
    (h4 : MemLp (waveFn (weighted radius2 φ)) 2) (hr : RotationInvariant φ)
    {v : Orb} (hv : wt v) (hn : ‖v‖^2 = 1) :
    channelMom 2 φ v = 2 * (rSq v * waveMass φ + heOneElectronR2 φ) +
      2 * (∑ i, ‖Rφ φ (coordMul i v)‖^2) - 2 * (radialPair φ v).re := by
  rw [separate hm hw hv]
  simp only [one_axis hm hw hr hv hn,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,coord_sum hv,xmass hm hw,← Complex.re_sum,
    sum_kernel hm hw h4 hv,radialPair]

end HeChannel

open HeChannel HeWeight in
theorem distance_expansion (φ : Wave) (h : Good φ) (v : Orb) (hv : wt v) (hn : ‖v‖^2 = 1) :
    Ucost 2 2 φ v = 2*Tφ 2 φ*rSq v + Mθ φ + centerTerm 2 φ v + 2*dipC 2 φ v := by
  have hr := ground_rotation φ h.1
  have hm : MemLp (waveFn φ) 2 := h.1.mem
  have h1 : waveMass φ = 1 := h.1.mass
  rw [Ucost,center_eq h.1,Tφ,Nat.cast_ofNat,expansion hm h.1.radius_integrable (fourth h.1) hr hv hn,
    expansion (residualZ_mem 2 hm) (residual_wt h.1) (fourth_residual h.1) hr.residual hv hn,
    h1,residual_radius h.1,Mθ,dipC]
  simp only [Cnorm,Nat.cast_ofNat,residualZ_kernel (by norm_num : (0:ℝ) < 2) hm,
    Finset.sum_add_distrib,← Finset.sum_div]
  ring

end
end AtomicIonization.Unconditional
