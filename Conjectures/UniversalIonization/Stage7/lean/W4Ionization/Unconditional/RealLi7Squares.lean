import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Eta
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7ExchangeForm
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Cross
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7KernelBound
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7RemoveCross
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Weights

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial LiScreen
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 250000

/-- Mixed form for the two screened interactions. The exchange term uses the
true core density matrix, before the orbital approximation and its error bound. -/
def dual (φ : Wave) (f : OrbH) (a b : Orb) : ℝ :=
  h1Z 3 f + (21557/100000 - 2/5) * ‖v1 f‖^2 + 2 * (⟪v1 f,a+b⟫_ℂ).re -
    (∫ x, liA φ x * ‖a x‖^2) - (∫ x, liA φ x * ‖b x‖^2) -
    LiSTO.form (LiSTO.exchangeKernel φ) b - 2 * ‖⟪hyd1s 3,a+b⟫_ℂ‖^2

namespace LiSquares

private def cost (g : TriL) := ∫ x, db (dxy x) * ‖g x‖^2

private theorem db_continuous : Continuous (fun x => db (dxy x)) :=
  db_cont (by unfold dxy; fun_prop) (fun _ => norm_nonneg _)

private theorem cost_int (g : TriL) : Integrable (fun x => db (dxy x) * ‖g x‖^2) := by
  have hi := (Lp.memLp g).norm.integrable_sq
  exact (hi.const_mul 5).mono_nonneg
    (db_continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (db_nonneg (norm_nonneg _)) (sq_nonneg _))
    (ae_of_all _ fun _ => mul_le_mul_of_nonneg_right (db_le (norm_nonneg _)) (sq_nonneg _))

private theorem scalar_square (v g : ℂ) {d : ℝ} (hd : 0 < d) :
    2 * (⟪v,g⟫_ℂ).re ≤ ‖v‖^2/d + ‖v‖^2/5 + db d * ‖g‖^2 := by
  have he : 0 < db d := by unfold db; positivity
  have hw : ‖v‖^2/d + ‖v‖^2/5 = ‖v‖^2/db d := by unfold db; field_simp
  rw [hw]
  have hx := (Complex.re_le_norm ⟪v,g⟫_ℂ).trans (norm_inner_le_norm v g)
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_add, mul_div_cancel₀ _ he.ne']
  linarith only [sq_nonneg (‖v‖ - db d * ‖g‖),mul_le_mul_of_nonneg_left hx he.le]

/-- The reciprocal of the shifted pair potential is bounded, so a dual
orbital needs only square integrability. -/
private theorem pair_square (v : TriH) (g : TriL) :
    2 * (⟪v3 v,g⟫_ℂ).re ≤ ‖triPair 0 1 v‖^2 + ‖v3 v‖^2/5 + cost g := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (v3 v) g
  have hj := tri_distance_int v
  have hk := (Lp.memLp (v3 v)).norm.integrable_sq.div_const 5
  have hs := integral_mono_ae (hi.re.const_mul 2) ((hj.add hk).add (cost_int g)) (by
    filter_upwards [configuration_pair_ne (N := 3) 0 1 (by decide)] with x hx
    exact scalar_square _ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))
  rw [integral_const_mul,integral_re hi,integral_add' (hj.add hk) (cost_int g),
    integral_add' hj hk,integral_div,← lp_norm_sq] at hs
  rw [L2.inner_def,triPair_sq]
  exact hs

private theorem cost_swap (g : TriL) : cost (swapTri g) = cost g := by
  let π := Equiv.swap (0:Fin 3) 1
  rw [cost,cost,← (permuteConfiguration_preserving π).integral_comp
    (permuteConfiguration π).toHomeomorph.measurableEmbedding
      (fun x => db (dxy x) * ‖g x‖^2)]
  apply integral_congr_ae
  filter_upwards [swapTri_ae g] with x hx
  simp only [π,permuteConfiguration_apply,dxy_swap,hx]

private theorem cost_direct {φ : Wave} (hm : MemLp (waveFn φ) 2) (a : Orb) :
    cost (Lχ φ a) = ∫ x, liA φ x * ‖a x‖^2 := by
  have hi := triJoin_mp.integrable_comp_of_integrable (cost_int (Lχ φ a))
  simp only [Function.comp_def] at hi
  rw [cost,← triJoin_mp.integral_comp triJoin.toHomeomorph.measurableEmbedding,
    Measure.volume_eq_prod,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (triJoin_mp.quasiMeasurePreserving.ae
    (Lχ_ae hm a))] with x hx
  rw [← pairJoin_mp.integral_comp pairJoin.toHomeomorph.measurableEmbedding,liA,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [pairJoin_mp.quasiMeasurePreserving.ae hx] with q hq
  simp only [hq,dxy,triJoin_zero,
    show triJoin (x,pairJoin q) 1 = q.1 from triJoin_succ x (pairJoin q) 0,
    show triJoin (x,pairJoin q) 2 = q.2 from triJoin_succ x (pairJoin q) 1,
    norm_mul,mul_pow,waveFn]
  ring

private def mixed (g : TriL) (x : Configuration 3) : ℂ :=
  LiSTO.factor (x 0) (x 1) * (star (g x) * swapTri g x)

private theorem mixed_int (g : TriL) : Integrable (mixed g) := by
  have hi := OAI.Coulomb.integrable_star_mul (Lp.memLp g) (Lp.memLp (swapTri g))
  have hc : Continuous (fun x : Configuration 3 => LiSTO.factor (x 0) (x 1)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub db_continuous)
  exact hi.bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun x => LiSTO.factor_bound (x 0) (x 1))

private theorem mixed_form {φ : Wave} (hm : MemLp (waveFn φ) 2) (b : Orb) :
    (∫ x, mixed (Lχ φ b) x).re = LiSTO.form (LiSTO.exchangeKernel φ) b := by
  let F (p : P × Space) := star (b p.1.1) *
    (LiSTO.factor p.1.1 p.1.2 * (φ p.1.1 p.2 * star (φ p.1.2 p.2))) * b p.1.2
  have he : (fun p => mixed (Lχ φ b) (xyz p)) =ᵐ[volume] F := by
    filter_upwards [xyz_mp.quasiMeasurePreserving.ae (Lχ_ae hm b),
      xyz_mp.quasiMeasurePreserving.ae (swap_Lχ_ae hm b)] with p hp hq
    have h0 : xyz p 0 = p.1.1 := triJoin_zero p.1.1 (pairJoin (p.1.2,p.2))
    have h1 : xyz p 1 = p.1.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 0
    have h2 : xyz p 2 = p.2 := triJoin_succ p.1.1 (pairJoin (p.1.2,p.2)) 1
    simp only [mixed,F,hp,hq,h0,h1,h2,star_mul']
    ring
  have hi : Integrable F (volume.prod volume) :=
    (xyz_mp.integrable_comp_of_integrable (mixed_int (Lχ φ b))).congr he
  rw [← xyz_mp.integral_comp',integral_congr_ae he,Measure.volume_eq_prod,integral_prod _ hi,
    LiSTO.form]
  simp only [F,integral_mul_const,integral_const_mul,LiSTO.exchangeKernel,LiSTO.covariance,
    LiSTO.factor]

private theorem mixed_identity (a b : ℂ) (d : ℝ) :
    d * ‖(a-b)/(Real.sqrt 2 : ℂ)‖^2 + 4/11 * (star a * b).re =
      (d * ‖a‖^2 + d * ‖b‖^2)/2 + (((4/11-d:ℝ):ℂ) * (star a * b)).re := by
  have he : RCLike.re ⟪a,b⟫_ℂ = (star a * b).re := by
    rw [RCLike.inner_apply,mul_comm]
    rfl
  rw [norm_div,div_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num),norm_sub_sq (𝕜 := ℂ),he,Complex.re_ofReal_mul]
  ring

/-- The exchange part of the antisymmetrized cost combines with the
contraction penalty to give the kernel (4/11 - db) times the covariance. -/
private theorem cost_exchange {φ : Wave} (hm : MemLp (waveFn φ) 2) (b : Orb) :
    cost (Jχ φ b) + 4/11 * ‖Rφ φ b‖^2 =
      cost (Lχ φ b) + LiSTO.form (LiSTO.exchangeKernel φ) b := by
  let g := Lχ φ b
  have hi := OAI.Coulomb.integrable_star_mul (Lp.memLp g) (Lp.memLp (swapTri g))
  have hc : (∫ x, star (g x) * swapTri g x).re = ‖Rφ φ b‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),← Lχ_cross hm,L2.inner_def]
    simp only [RCLike.inner_apply,RCLike.re_to_complex,← Complex.star_def,mul_comm (swapTri _ _)]
    rfl
  have hh : (∫ x, db (dxy x) * ‖Jχ φ b x‖^2 + 4/11 * RCLike.re (star (g x) * swapTri g x)) =
      ∫ x, (db (dxy x) * ‖g x‖^2 + db (dxy x) * ‖swapTri g x‖^2)/2 + RCLike.re (mixed g x) := by
    apply integral_congr_ae
    filter_upwards [Jχ_ae hm b,Lχ_ae hm b,swap_Lχ_ae hm b] with x hx hy hz
    rw [hx,← hy,← hz]
    exact mixed_identity _ _ _
  have havg : Integrable (fun x => (db (dxy x) * ‖g x‖^2 + db (dxy x) * ‖swapTri g x‖^2)/2) :=
    ((cost_int g).add (cost_int (swapTri g))).div_const 2
  rw [integral_add (cost_int _) (hi.re.const_mul _),integral_const_mul,integral_re hi,
    RCLike.re_to_complex,hc,integral_add havg (mixed_int g).re,
    integral_div,integral_add (cost_int g) (cost_int (swapTri g)),integral_re (mixed_int g)] at hh
  change cost (Jχ φ b) + 4/11 * ‖Rφ φ b‖^2 =
    (cost g + cost (swapTri g))/2 + (∫ x, mixed (Lχ φ b) x).re at hh
  rw [cost_swap,add_self_div_two,mixed_form hm] at hh
  exact hh

variable {u : H1} {φ : Wave} {η : TriH} {f : OrbH}

private theorem ground_mass (h : CoreBound 3 u φ) :
    ‖Jχ φ (hyd1s 3)‖^2 ≤ 2 * (19/500) := by
  have hm := rep_mem h.2.2.2
  have hp := (li_core_moments u φ h).1
  rw [pairMass_inner 3 (by decide) hm,Nat.cast_ofNat] at hp
  have hn : ‖hyd1s 3‖^2 = 1 := hyd1s_norm_sq (by norm_num)
  have hi := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (Rφ φ (hyd1s 3)) (hyd1s 3)) 2
  rw [mul_pow,hn] at hi
  rw [Jχ_norm hm,hn,h.mass]
  linarith only [hi,hp]

/-- Only the projection onto the hydrogenic ground state couples to the remainder. -/
private theorem remainder (h : CoreBound 3 u φ) (hr : remOrth 3 u η) (g : Orb) :
    -2 * ‖⟪hyd1s 3,g⟫_ℂ‖^2 ≤
      19/500 * ‖v3 η‖^2 + 2 * (⟪v3 η,Jχ φ g⟫_ℂ).re := by
  have hz := hr.inner (Q₀Z_perp (by norm_num : 0 < ((3:ℕ):ℝ)) g)
  rw [createL_rep h.2.2.2,Nat.cast_ofNat,Q₀Z_apply,map_sub,map_smul,
    inner_sub_left,sub_eq_zero] at hz
  have hi : -(⟪v3 η,Jχ φ g⟫_ℂ).re ≤
      ‖⟪hyd1s 3,g⟫_ℂ‖ * ‖Jχ φ (hyd1s 3)‖ * ‖v3 η‖ := by
    rw [← inner_conj_symm,Complex.conj_re,hz,← norm_smul]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  linarith only [hi,sq_nonneg (2 * ‖⟪hyd1s 3,g⟫_ℂ‖ - ‖Jχ φ (hyd1s 3)‖ * ‖v3 η‖),
    mul_le_mul_of_nonneg_right (ground_mass h) (sq_nonneg ‖v3 η‖)]

private theorem contraction (r : OrbH) (w : Orb) :
    -(4/11) * ‖w‖^2 ≤ h1Z 3 r + (1/5 - E 3 2 - (E 3 2 + 14991/2000)) * ‖v1 r‖^2 -
      2 * (⟪v1 r,w⟫_ℂ).re := by
  have hh := OrbGround.nonneg (by norm_num : (0:ℝ) < 3) r
  rw [OrbGround.diag,Complex.ofReal_re] at hh
  have hs := sq_nonneg ‖(11:ℂ) • v1 r - (4:ℂ) • w‖
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,norm_smul,inner_smul_left,inner_smul_right,
    RCLike.re_to_complex] at hs
  norm_num [mul_pow] at hs
  linarith only [hh,hs,sq_nonneg ‖v1 r‖,
    mul_le_mul_of_nonneg_right li_core_temple.2.1 (sq_nonneg ‖v1 r‖)]

private def directState (u : H1) (f : OrbH) (η : TriH) : TriH :=
  (Real.sqrt 2 : ℂ) • triPerm flipYZ η + directH u f

private theorem pair_sum (ha : alt η) :
    (∑ i, pairW i η) = 2 * ‖triPair 0 2 η‖^2 + ‖triPair 0 1 η‖^2 := by
  have h0 : pairW 0 η = pairW 1 η := by
    rw [pairW_swap,tri_alt_eq ha,pairW_one,pairW_one,map_neg,norm_neg]
  have h1 := pairW_one η
  have h01 := congrArg₂ (· + ·) (h0.trans h1) h1
  exact (Fin.sum_univ_three (fun i => pairW i η)).trans
    (congrArg₂ (· + ·) (h01.trans (two_mul _).symm) (pairW_two η))

private theorem direct_pair (u : H1) (f : OrbH) (η : TriH) :
    triPair 0 1 (directState u f η) = directRemoved η + triPair 0 1 (directH u f) := by
  simp only [directState,map_add,map_smul,← swapYZ_pair,directRemoved]

private theorem direct_removed_norm (η : TriH) :
    ‖directRemoved η‖^2 = 2 * ‖triPair 0 2 η‖^2 := by
  rw [directRemoved,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),LinearIsometry.norm_map]

private theorem pair_energy (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (hf : perpZ 3 (v1 f)) :
    ‖triPair 0 1 (directState u f η)‖^2 + ‖triPair 0 1 (addUp u f + η)‖^2 =
      (∑ i, pairW i η) + Vcost φ (v1 f) + 2 * (q3Z 3 η (addUp u f)).re := by
  have hd : Dcost φ (v1 f) = ‖triPair 0 1 (directH u f)‖^2 := by
    rw [triPair_sq,directH_val,Dcost,Lχ,waveL_rep h.2.2.2]
    rfl
  have hx := cross_split 3 (by decide) h hr (f := f) (by simpa only [Nat.cast_ofNat] using hf)
  have hj : triPair 0 1 (addUp u f + η) =
      triPair 0 1 η + triPair 0 1 (addUp u f) :=
    (map_add (triPair 0 1) (addUp u f) η).trans (add_comm _ _)
  simp only [pair_sum hr.1,Vcost_eq h.2.2.2,hd,hx,direct_pair,hj,
    norm_add_sq (𝕜 := ℂ),direct_removed_norm,Complex.add_re,RCLike.re_to_complex]
  ring

private theorem direct_norm (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (hf : perpZ 3 (v1 f)) :
    ‖v3 (directState u f η)‖^2 = 2 * ‖v3 η‖^2 + ‖v1 f‖^2 := by
  have hs : ⟪v3 (directH u f),v3 (triPerm flipYZ η)⟫_ℂ = 0 := by
    rw [directH_val]
    change ⟪directL (HeSpatial.val u) (v1 f),swapYZ (v3 η)⟫_ℂ = 0
    rw [← swapYZ_direct u h.2.1 (v1 f),swapYZ.inner_map_map]
    exact hr.direct (by simpa only [Nat.cast_ofNat] using hf)
  have hd : ‖v3 (directH u f)‖^2 = ‖v1 f‖^2 := by
    rw [directH_val,← waveL_rep h.2.2.2]
    change ‖Lχ φ (v1 f)‖^2 = _
    rw [Lχ_norm (rep_mem h.2.2.2),h.mass,mul_one]
  rw [directState,v3_add,v3_smul,norm_add_sq (𝕜 := ℂ),inner_re_symm,inner_smul_right,hs,
    mul_zero,map_zero,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num),triPerm_norm,hd]
  ring

private theorem created_norm (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (hf : perpZ 3 (v1 f)) :
    ‖v3 (addUp u f + η)‖^2 = ‖v1 f‖^2 - ‖Rφ φ (v1 f)‖^2 + ‖v3 η‖^2 := by
  have hz := hr.inner (g := v1 f) (by simpa only [Nat.cast_ofNat] using hf)
  rw [v3_add,addUp_val,norm_add_sq (𝕜 := ℂ),hz,map_zero,createL_rep h.2.2.2,
    Jχ_norm (rep_mem h.2.2.2),h.mass]
  ring

private theorem direct_pairing (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (f : OrbH) (a : Orb) :
    ⟪v3 (directState u f η),Lχ φ a⟫_ℂ =
      ⟪v3 η,Jχ φ a⟫_ℂ + ⟪v1 f,a⟫_ℂ := by
  have hs : ⟪v3 (triPerm flipYZ η),Lχ φ a⟫_ℂ =
      ⟪v3 η,directL (HeSpatial.val u) a⟫_ℂ := by
    change ⟪swapYZ (v3 η),Lχ φ a⟫_ℂ = _
    rw [Lχ,waveL_rep h.2.2.2,← swapYZ_direct u h.2.1 a,swapYZ.inner_map_map,
      swapYZ_direct u h.2.1 a]
  have he : ⟪v3 η,Jχ φ a⟫_ℂ =
      (Real.sqrt 2:ℂ) * ⟪v3 η,directL (HeSpatial.val u) a⟫_ℂ := by
    rw [← createL_rep h.2.2.2,← ContinuousLinearMap.adjoint_inner_left]
    change ⟪takeCore u (v3 η),a⟫_ℂ = _
    rw [takeCore_alt u hr.1,inner_smul_left,Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_inner_left]
  rw [directState,v3_add,inner_add_left,v3_smul,inner_smul_left,Complex.conj_ofReal,hs,he,
    directH_val,Lχ,waveL_rep h.2.2.2,directL_inner,he_inner_one h.1,mul_one]

private theorem pairings (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (f : OrbH) (a b : Orb) :
    (⟪v3 (directState u f η),Lχ φ a⟫_ℂ).re + (⟪v3 (addUp u f + η),Jχ φ b⟫_ℂ).re =
      (⟪v1 f,a+b⟫_ℂ).re - (⟪Rφ φ (v1 f),Rφ φ b⟫_ℂ).re + (⟪v3 η,Jχ φ (a+b)⟫_ℂ).re := by
  rw [direct_pairing h hr,v3_add,inner_add_left,addUp_val,createL_rep h.2.2.2,
    Jχ_inner (rep_mem h.2.2.2),waveL_rep h.2.2.2,he_inner_one h.1,mul_one,
    map_add,inner_add_right,inner_add_right]
  simp only [Complex.add_re,Complex.sub_re]
  ring

attribute [local irreducible] cost directState Lχ Jχ triPair pairW addUp
  Rφ h1Z Vcost qZ q3Z E LiSTO.form liA

/-- Use the direct and antisymmetrized channels with independent dual fields. -/
private theorem two_squares (h : CoreBound 3 u φ) (hr : remOrth 3 u η)
    (hf : perpZ 3 (v1 f)) (a b : Orb) :
    dual φ f a b ≤ h1Z 3 f + 21557/100000 * ‖v1 f‖^2 +
      Vcost φ (v1 f) + 2 * (q3Z 3 η (addUp u f)).re +
      (∑ i, pairW i η) + (3/5 + 19/500) * ‖v3 η‖^2 -
      1/5 * ‖Rφ φ (v1 f)‖^2 - 4/11 * ‖Rφ φ b‖^2 +
      2 * (⟪Rφ φ (v1 f),Rφ φ b⟫_ℂ).re := by
  have hm := rep_mem h.2.2.2
  have hs := add_le_add (pair_square (directState u f η) (Lχ φ a))
    (pair_square (addUp u f + η) (Jχ φ b))
  rw [← mul_add,pairings h hr,direct_norm h hr hf,created_norm h hr hf] at hs
  rw [dual,← cost_direct hm a,← cost_direct hm b]
  linear_combination hs + cost_exchange hm b + pair_energy h hr hf + remainder h hr (a+b)

end LiSquares

open LiSquares in
theorem li_dual_reduction (u : H1) (φ : Wave) (h : CoreBound 3 u φ)
    (η : TriH) (f : OrbH) (hr : remOrth 3 u η) (hf : perpZ 3 (v1 f)) (a b : Orb) :
    dual φ f a b ≤ qZ 3 (addUp u f + η) +
      (E 3 2 + 14991/2000) * ‖v3 (addUp u f + η)‖^2 := by
  obtain ⟨r,he⟩ := kernel_regular h.2.2.2 (v1 f)
  have hc := contraction r (Rφ φ b)
  rw [he] at hc
  have hδ : 21557/100000 ≤ E 3 2 + 14991/2000 := by linarith only [li_core_temple.1]
  rw [qZ_add,exchange_form 3 (by decide) h f r he,he,created_norm h hr hf]
  linarith only [two_squares h hr hf a b,li_eta u φ h η hr,hc,
    mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖v1 f‖)]

end
end W4Ionization.Unconditional
