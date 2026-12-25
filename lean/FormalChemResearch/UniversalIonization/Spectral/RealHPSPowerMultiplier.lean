module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff

noncomputable section
variable {N : ℕ}

set_option maxHeartbeats 1000000
attribute [-simp] graphComponent_apply
attribute [local irreducible] graphComponent graphFormVector FermionMultiplier.apply
  coulombFormOperator fermionGraph weakGraph fermionGraphValue energy formEnergy

/-- A real power of the regularized radius. -/
def hpsReg (p ε : ℝ) (y : Space) := (ε ^ 2 + ‖y‖ ^ 2) ^ (p / 2)

theorem hpsReg_zero (p : ℝ) (y : Space) : hpsReg p 0 y = ‖y‖ ^ p := by
  rw [hpsReg, zero_pow (by decide : 2 ≠ 0), zero_add, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  ring_nf

theorem hpsReg_continuous {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : ℝ × Space => hpsReg p z.1 z.2) :=
  ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).rpow_const
    (fun _ => Or.inr (by positivity))

theorem hpsReg_smooth (p : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (hpsReg p ε) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ => by positivity

theorem hpsReg_derivative (p : ℝ) {ε : ℝ} (hε : 0 < ε) (y : Space) (a : Fin 3) :
    fderiv ℝ (hpsReg p ε) y (spaceDirections a) = p * hpsReg (p - 2) ε y * y a := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (ε ^ 2)).rpow_const
    (p := p / 2) (Or.inl (by positivity))
  change HasFDerivAt (hpsReg p ε) _ y at h
  rw [h.fderiv]
  simp [spaceDirections, EuclideanSpace.inner_single_right, smul_eq_mul, hpsReg,
    show p / 2 - 1 = (p - 2) / 2 by ring]
  ring

def powerBump (k : ℕ) : ContDiffBump (0 : Space) where
  rIn := 2 * truncationRadius k + 1
  rOut := 2 * truncationRadius k + 2
  rIn_pos := by have := truncationRadius_pos k; positivity
  rIn_lt_rOut := by linarith

def hpsRoot (k : ℕ) (ε : ℝ) (y : Space) := powerBump k y * hpsReg (89/40) ε y

def hpsWeight (k : ℕ) (ε : ℝ) (y : Space) := hpsRoot k ε y ^ 2

theorem hpsRoot_eq (k : ℕ) (ε : ℝ) {y : Space} (hy : ‖y‖ ≤ 2 * truncationRadius k) :
    hpsRoot k ε =ᶠ[𝓝 y] hpsReg (89/40) ε := by
  have hm : y ∈ Metric.ball (0 : Space) (powerBump k).rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hy.trans_lt (lt_add_one _)
  filter_upwards [(powerBump k).eventuallyEq_one_of_mem_ball hm] with z hz
  rw [hpsRoot, hz, Pi.one_apply, one_mul]

theorem hpsWeight_eq (k : ℕ) (ε : ℝ) {y : Space} (hy : ‖y‖ ≤ 2 * truncationRadius k) :
    hpsWeight k ε y = hpsReg (89/20) ε y := by
  rw [hpsWeight, (hpsRoot_eq k ε hy).self_of_nhds, hpsReg, ← Real.rpow_mul_natCast (by positivity), hpsReg]
  norm_num

theorem hpsRoot_smooth (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (hpsRoot k ε) :=
  (powerBump k).contDiff.mul (hpsReg_smooth _ hε)

theorem hpsWeight_bounded (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ y, ‖hpsWeight k ε y‖ ≤ C := by
  have hc : HasCompactSupport (hpsRoot k ε) := (powerBump k).hasCompactSupport.mul_right
  have hw : HasCompactSupport (hpsWeight k ε) :=
    hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact hw.exists_bound_of_continuous ((hpsRoot_smooth k hε).continuous.pow 2)

theorem root_line (k : ℕ) {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (a : Fin 3)
    (x : Configuration N) :
    lineDeriv ℝ (fun z : Configuration N => hpsRoot k ε (z i)) x (direction j a) =
      if j = i then fderiv ℝ (hpsRoot k ε) (x i) (spaceDirections a) else 0 := by
  have h := ((hpsRoot_smooth k hε).differentiable (by simp) (x i)).hasFDerivAt.comp
    x (electronProjection i).hasFDerivAt
  change HasFDerivAt (fun z : Configuration N => hpsRoot k ε (z i)) _ x at h
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  change fderiv ℝ (hpsRoot k ε) (x i) (direction j a i) = _
  by_cases hij : j = i
  · subst j; simp [direction, spaceDirections]
  · simp [direction, hij, Ne.symm hij]

def hpsMultiplier (k : ℕ) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    SmoothMultiplier (sectorDirections N) where
  value x := hpsRoot k ε (x i)
  regular := (hpsRoot_smooth k hε).comp (electronProjection i).contDiff
  bound := by
    have hc : HasCompactSupport (hpsRoot k ε) := (powerBump k).hasCompactSupport.mul_right
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (hpsRoot_smooth k hε).continuous
    exact ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC (x i)⟩
  gradient_bound := by
    rintro ⟨j,a⟩
    have hc : HasCompactSupport (hpsRoot k ε) := (powerBump k).hasCompactSupport.mul_right
    have hd : HasCompactSupport (fun y => fderiv ℝ (hpsRoot k ε) y (spaceDirections a)) :=
      (hc.fderiv ℝ).comp_left (g := fun A : Space →L[ℝ] ℝ => A (spaceDirections a)) (by simp)
    obtain ⟨C,hC⟩ := hd.exists_bound_of_continuous
      (((hpsRoot_smooth k hε).continuous_fderiv (by simp)).clm_apply continuous_const)
    refine ⟨C, fun x => ?_⟩
    rw [sectorDirections, root_line k hε]
    split
    · simpa only [Real.norm_eq_abs] using hC (x i)
    · rw [abs_zero]; exact (norm_nonneg _).trans (hC (x i))

def hpsTotalMultiplier (N k : ℕ) {ε : ℝ} (hε : 0 < ε) : FermionMultiplier N where
  toSmoothMultiplier := SmoothMultiplier.sumSquares (hpsMultiplier k hε)
  symmetric π x := Equiv.sum_comp π (fun i => hpsWeight k ε (x i))

theorem hpsTotal_value (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Configuration N) :
    (hpsTotalMultiplier N k hε).value x = ∑ i, hpsWeight k ε (x i) := rfl

theorem hpsTotal_component (k : ℕ) {ε : ℝ} (hε : 0 < ε) (F : fermionGraph N)
    (σ : Spins N) (j : Option (Fin N × Fin 3)) :
    graphComponent σ j ((hpsTotalMultiplier N k hε).apply F) =
      ∑ i, ((hpsMultiplier k hε i).apply ((hpsMultiplier k hε i).apply (F.val σ))).val j := by
  rw [graphComponent_apply, FermionMultiplier.apply]
  change ((SmoothMultiplier.sumSquares (hpsMultiplier k hε)).apply (F.val σ)).val j = _
  rw [SmoothMultiplier.sumSquares_apply, weakGraph_sum_component]

theorem hpsTotal_derivative (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Configuration N)
    (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ (hpsTotalMultiplier N k hε).value x (direction i a) =
      2 * (hpsMultiplier k hε i).value x *
        lineDeriv ℝ (hpsMultiplier k hε i).value x (direction i a) := by
  rw [show (hpsTotalMultiplier N k hε).value =
    (fun z => ∑ j : Fin N, (hpsMultiplier k hε j).value z ^ 2) from rfl,
    lineDeriv_sumSquares, Finset.sum_eq_single i]
  · intro j _ hj
    simp only [hpsMultiplier, root_line k hε, ite_eq_right (Ne.symm hj), mul_zero]
  · simp

theorem hpsTotal_derivative_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Configuration N)
    (i : Fin N) (a : Fin 3) (hx : ‖x i‖ ≤ 2 * truncationRadius k) :
    lineDeriv ℝ (hpsTotalMultiplier N k hε).value x (direction i a) =
      89/20 * hpsReg (49/20) ε (x i) * x i a := by
  rw [hpsTotal_derivative]
  simp only [hpsMultiplier, root_line k hε, ite_true, (hpsRoot_eq k ε hx).self_of_nhds,
    (hpsRoot_eq k ε hx).fderiv_eq (𝕜 := ℝ), hpsReg_derivative _ hε]
  have hm : hpsReg (89/40) ε (x i) * hpsReg (89/40 - 2) ε (x i) =
      hpsReg (49/20) ε (x i) := by
    unfold hpsReg
    rw [← Real.rpow_add (by positivity)]
    norm_num
  rw [← hm]
  ring

theorem hpsRoot_gradient_sq (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Configuration N)
    (i : Fin N) (hx : ‖x i‖ ≤ 2 * truncationRadius k) :
    (∑ a, lineDeriv ℝ (hpsMultiplier k hε i).value x (direction i a) ^ 2) =
      (89/40 : ℝ) ^ 2 * hpsReg (9/20) ε (x i) * ‖x i‖ ^ 2 := by
  simp only [hpsMultiplier, root_line k hε, ite_true, (hpsRoot_eq k ε hx).fderiv_eq (𝕜 := ℝ),
    hpsReg_derivative _ hε, mul_pow, ← Finset.mul_sum, sum_coordinate_sq]
  have he : hpsReg (89/40 - 2) ε (x i) ^ 2 = hpsReg (9/20) ε (x i) := by
    unfold hpsReg
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [he]

theorem hps_hardy_constant :
    (((89/20 : ℝ) ^ 2 - 1) / 8) = 7521/3200 := by norm_num

private theorem hps_hardy_point (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Configuration N)
    (i : Fin N) (hx : ‖x i‖ ≤ 2 * truncationRadius k) (hi : x i ≠ 0) :
    (∑ a, lineDeriv ℝ (hpsMultiplier k hε i).value x (direction i a) ^ 2) ≤
      (hpsMultiplier k hε i).value x ^ 2 / (4 * ‖x i‖ ^ 2) +
        2 * (7521/3200) * hpsReg (49/20) ε (x i) := by
  rw [hpsRoot_gradient_sq k hε x i hx]
  change _ ≤ hpsWeight k ε (x i) / _ + _
  rw [hpsWeight_eq k ε hx]
  have he (p : ℝ) : hpsReg (p + 2) ε (x i) =
      hpsReg p ε (x i) * (ε ^ 2 + ‖x i‖ ^ 2) := by
    unfold hpsReg
    rw [show (p+2) / 2 = p / 2 + 1 by ring, Real.rpow_add_one (by positivity)]
  have hl (p : ℝ) : hpsReg p ε (x i) * ‖x i‖ ^ 2 ≤ hpsReg (p + 2) ε (x i) := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
      (Real.rpow_nonneg (by positivity) _)
  have h₁ := hl (9/20)
  have h₂ := hl (49/20)
  norm_num at h₁ h₂
  have hn := norm_pos_iff.mpr hi
  have h₃ : hpsReg (49/20) ε (x i) / 4 ≤ hpsReg (89/20) ε (x i) / (4 * ‖x i‖ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h₂])
  linarith only [h₁,h₃]

/-- Diagonal kinetic pairing with the square of a one-electron multiplier. -/
def hpsKinetic (p : SmoothMultiplier (sectorDirections N)) (i : Fin N)
    (G : weakGraph (sectorDirections N)) : ℝ :=
  1/2 * ∑ a, (⟪(p.apply (p.apply G)).val (some (i,a)), G.val (some (i,a))⟫_ℂ).re

theorem hpsKinetic_identity (p : SmoothMultiplier (sectorDirections N)) (i : Fin N)
    (G : weakGraph (sectorDirections N)) :
    hpsKinetic p i G = 1/2 * ((∑ a, ‖(p.apply G).val (some (i,a))‖ ^ 2) -
      ∫ x, (∑ a, lineDeriv ℝ p.value x (direction i a) ^ 2) * ‖G.val none x‖ ^ 2) := by
  have hi (a : Fin 3) : Integrable (fun x =>
      (lineDeriv ℝ p.value x (direction i a)) ^ 2 * ‖G.val none x‖ ^ 2) := by
    obtain ⟨C,hC⟩ := p.gradient_bound (i,a)
    apply (Lp.memLp (G.val none)).norm.integrable_sq.bdd_mul (c := C ^ 2)
      ((p.derivative_continuous (i,a)).pow 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Pi.pow_apply, norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  simp only [hpsKinetic, Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ => hi a), ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hims := l2_ims_identity p.value (fun x => lineDeriv ℝ p.value x (direction i a))
    (G.val (some (i,a))) (G.val none) ((p.apply G).val (some (i,a)))
    ((p.apply (p.apply G)).val (some (i,a))) (p.apply_gradient G (i,a)) (by
      filter_upwards [p.apply_gradient (p.apply G) (i,a), p.apply_value G] with x hx hy
      rw [hx,hy])
  rw [← hims, sub_sub_cancel]

theorem hpsReg_integrable {p : ℝ} (hp : 0 ≤ p) (ε : ℝ) (F : fermionGraph N)
    (k : ℕ) (σ : Spins N) (i : Fin N) :
    Integrable (fun x => hpsReg p ε (x i) * ‖graphComponent σ none (cutState F k) x‖ ^ 2) :=
  hps_cut_integrable (k := k) (w := fun x => hpsReg p ε (x i)) (graph_sq_integrable (cutState F k) σ)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])
    ((hpsReg_continuous hp).comp (f := fun x : Configuration N => (ε, x i)) (by fun_prop))

/-- Hardy in the selected three directions, with kinetic normalization 1/2. -/
theorem hpsKinetic_hardy (F : fermionGraph N) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (σ : Spins N) (i : Fin N) :
    -(7521/3200 : ℝ) * (∫ x, hpsReg (49/20) ε (x i) *
      ‖graphComponent σ none (cutState F k) x‖ ^ 2) ≤
        hpsKinetic (hpsMultiplier k hε i) i ((cutState F k).val σ) := by
  let G := (cutState F k).val σ
  let p := hpsMultiplier k hε i
  have hPv (a : Fin 3) : electronProjection i (direction i a) = EuclideanSpace.single a 1 := by
    simp [direction, electronProjection]
  have hh := linear_hardy_bound (electronProjection i) (direction i) hPv
    (Lp.memLp ((p.apply G).val none)) (fun a => Lp.memLp ((p.apply G).val (some (i,a))))
    (fun a => (mem_weakGraph _ _).mp (p.apply G).property (i,a))
  have hzero : ∀ᵐ x, x ∉ hpsBox N k → G.val none x = 0 := by
    simpa only [graphComponent_apply] using hps_cut_zero F k σ
  have hreg : Integrable (fun x => hpsReg (49/20) ε (x i) * ‖G.val none x‖ ^ 2) := by
    simpa only [graphComponent_apply] using hpsReg_integrable (p := 49/20) (by norm_num) ε F k σ i
  have hd : Integrable (fun x => (∑ a, lineDeriv ℝ p.value x (direction i a) ^ 2) *
      ‖G.val none x‖ ^ 2) :=
    hps_cut_integrable (k := k) (Lp.memLp _).norm.integrable_sq
      (hzero.mono fun x hx h => by simp [hx h])
      (continuous_finsetSum _ fun a _ => (p.derivative_continuous (i,a)).pow 2)
  have hb := integral_mono_ae hd (hh.1.add (hreg.const_mul (2 * (7521/3200 : ℝ)))) (by
    filter_upwards [p.apply_value G, hzero, configuration_ae_nonsingular N] with x hv hz hns
    simp only [Pi.add_apply, hv, scaled_norm_sq]
    by_cases h : x ∈ hpsBox N k
    · have hp := mul_le_mul_of_nonneg_right
        (hps_hardy_point k hε x i ((mem_hpsBox k x).mp h i) (hns.1 i)) (sq_nonneg ‖G.val none x‖)
      refine hp.trans_eq ?_
      change (_ / (4 * ‖x i‖ ^ 2) + _) * _ =
        p.value x ^ 2 * _ / (4 * ‖x i‖ ^ 2) + _
      dsimp only [p]
      ring
    · simp [hz h])
  simp only [Pi.add_apply] at hb
  rw [integral_add hh.1 (hreg.const_mul _), integral_const_mul] at hb
  have hs := hh.2
  simp_rw [← l2_norm_sq] at hs
  simp only [hpsKinetic_identity, graphComponent_apply]
  change -(7521/3200 : ℝ) * (∫ x, hpsReg (49/20) ε (x i) * ‖G.val none x‖ ^ 2) ≤
    1/2 * ((∑ a, ‖(p.apply G).val (some (i,a))‖ ^ 2) - _)
  linarith only [hb,hs]

/-- Joint continuity on a fixed box gives a single dominating function for all small ε. -/
theorem hps_dominated {k : ℕ} {f : Configuration N → ℝ}
    (hf : Integrable f) (w : ℝ → Configuration N → ℝ)
    (hw : Continuous (fun z : ℝ × Configuration N => w z.1 z.2))
    (hs : ∀ᵐ x, x ∉ hpsBox N k → ∀ ε, w ε x * f x = 0) :
    Tendsto (fun ε => ∫ x, w ε x * f x) (𝓝[>] 0) (𝓝 (∫ x, w 0 x * f x)) := by
  obtain ⟨C,hC⟩ := ((show IsCompact (Set.Icc (-1 : ℝ) 1) from isCompact_Icc).prod
    (hpsBox_compact N k)).exists_bound_of_continuousOn hw.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x => |C| * ‖f x‖)
  · exact Eventually.of_forall fun ε =>
      (hw.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
  · filter_upwards [show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Icc (-1 : ℝ) 1 from
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))] with ε hε
    filter_upwards [hs] with x hx
    by_cases h : x ∈ hpsBox N k
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (ε,x) ⟨hε,h⟩).trans (le_abs_self _)) (norm_nonneg _)
    · rw [hx h, norm_zero]; positivity
  · exact hf.norm.const_mul _
  · refine Eventually.of_forall fun x => ?_
    have h : Continuous (fun ε => w ε x * f x) :=
      (hw.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem hpsReg_tendsto {k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (i : Fin N) {f : Configuration N → ℝ} (hf : Integrable f)
    (hs : ∀ᵐ x, x ∉ hpsBox N k → f x = 0) :
    Tendsto (fun ε => ∫ x, hpsReg p ε (x i) * f x) (𝓝[>] 0) (𝓝 (∫ x, ‖x i‖ ^ p * f x)) := by
  simpa only [hpsReg_zero] using hps_dominated (k := k) hf (fun ε x => hpsReg p ε (x i))
    ((hpsReg_continuous hp).comp (f := fun z : ℝ × Configuration N => (z.1,z.2 i)) (by fun_prop))
    (hs.mono fun x hx h _ => by simp [hx h])

/-- Product rule expression for the weak kinetic pairing in the ith coordinate. -/
def hpsPowerKinetic (ε : ℝ) (u : fermionGraph N) (σ : Spins N) (i : Fin N) : ℝ :=
  1/2 * ∑ a,
    ((∫ x, hpsReg (89/20) ε (x i) * ‖graphComponent σ (some (i,a)) u x‖ ^ 2) +
      ∫ x, (89/20 * hpsReg (49/20) ε (x i) * x i a) *
        (⟪graphComponent σ none u x, graphComponent σ (some (i,a)) u x⟫_ℂ).re)

private theorem inner_product_rule (p d : ℝ) (u v : ℂ) :
    (⟪(p:ℂ) * ((p:ℂ)*v + (d:ℂ)*u) + (d:ℂ) * ((p:ℂ)*u), v⟫_ℂ).re =
      p^2 * ‖v‖^2 + 2*p*d*(⟪u,v⟫_ℂ).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.inner_apply, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem cross_continuous (i : Fin N) (a : Fin 3) :
    Continuous (fun z : ℝ × Configuration N =>
      89/20 * hpsReg (49/20) z.1 (z.2 i) * z.2 i a) := by
  have hw : Continuous (fun z : ℝ × Configuration N => hpsReg (49/20) z.1 (z.2 i)) :=
    (hpsReg_continuous (by norm_num : (0:ℝ) ≤ 49/20)).comp
    (f := fun z : ℝ × Configuration N => (z.1,z.2 i)) (by fun_prop)
  exact (continuous_const.mul hw).mul (by fun_prop)

theorem hpsPowerKinetic_eq (F : fermionGraph N) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (σ : Spins N) (i : Fin N) :
    hpsPowerKinetic ε (cutState F k) σ i =
      hpsKinetic (hpsMultiplier k hε i) i ((cutState F k).val σ) := by
  let G := (cutState F k).val σ
  let p := hpsMultiplier k hε i
  unfold hpsPowerKinetic hpsKinetic
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let f := graphComponent σ none (cutState F k)
  let g := graphComponent σ (some (i,a)) (cutState F k)
  have hs : ∀ᵐ x, x ∉ hpsBox N k → g x = 0 :=
    (cut_support F k σ).mono fun x hx h => (hx (mt (mem_hpsBox k x).mpr h)).2 i a
  have hi : Integrable (fun x => (⟪f x,g x⟫_ℂ).re) := (L2.integrable_inner (𝕜 := ℂ) f g).re
  have h₁ := hps_cut_integrable (k := k) (Lp.memLp g).norm.integrable_sq
    (hs.mono fun x hx h => by simp [hx h])
    ((hpsReg_continuous (by norm_num : (0:ℝ) ≤ 89/20)).comp
      ((continuous_const (y := ε)).prodMk (continuous_apply i)))
  have h₂ := hps_cut_integrable (k := k) hi (hs.mono fun x hx h => by simp [hx h])
    ((cross_continuous i a).comp ((continuous_const (y := ε)).prodMk continuous_id))
  rw [l2_inner_re]
  refine (integral_add h₁ h₂).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [p.apply_gradient (p.apply G) (i,a), p.apply_gradient G (i,a),
    p.apply_value G, hs] with x h₁' h₂' hv hz
  by_cases h : x ∈ hpsBox N k
  · have hx := (mem_hpsBox k x).mp h i
    have hd := (hpsTotal_derivative k hε x i a).symm.trans (hpsTotal_derivative_eq k hε x i a hx)
    simp only [Function.comp_apply, id_eq, graphComponent_apply, f, g, G, p, sectorDirections] at h₁' h₂' hv ⊢
    rw [h₁',h₂',hv,inner_product_rule,hd]
    rw [show (hpsMultiplier k hε i).value x ^ 2 = hpsReg (89/20) ε (x i) from hpsWeight_eq k ε hx]
  · have hg : G.val (some (i,a)) x = 0 := by
      simpa only [g, G, graphComponent_apply] using hz h
    simp only [f,g,graphComponent_apply, ← show G = (cutState F k).val σ from rfl,
      hg, inner_zero_right, norm_zero, Complex.zero_re, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]

theorem hpsPowerKinetic_tendsto (F : fermionGraph N) (k : ℕ) (σ : Spins N) (i : Fin N) :
    Tendsto (fun ε => hpsPowerKinetic ε (cutState F k) σ i)
      (𝓝[>] 0) (𝓝 (hpsPowerKinetic 0 (cutState F k) σ i)) := by
  unfold hpsPowerKinetic
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => ?_)
  let f := graphComponent σ none (cutState F k)
  let g := graphComponent σ (some (i,a)) (cutState F k)
  have hs : ∀ᵐ x, x ∉ hpsBox N k → g x = 0 :=
    (cut_support F k σ).mono fun x hx h => (hx (mt (mem_hpsBox k x).mpr h)).2 i a
  have hi : Integrable (fun x => (⟪f x,g x⟫_ℂ).re) := (L2.integrable_inner (𝕜 := ℂ) f g).re
  exact (hps_dominated (k := k) (Lp.memLp g).norm.integrable_sq
    (fun ε x => hpsReg (89/20) ε (x i))
    ((hpsReg_continuous (by norm_num : (0:ℝ) ≤ 89/20)).comp
      (f := fun z : ℝ × Configuration N => (z.1,z.2 i)) (by fun_prop))
    (hs.mono fun x hx h _ => by simp [hx h])).add
    (hps_dominated (k := k) hi (fun ε x => 89/20 * hpsReg (49/20) ε (x i) * x i a)
      (cross_continuous i a) (hs.mono fun x hx h _ => by simp [hx h]))

theorem hpsPowerKinetic_hardy (F : fermionGraph N) (k : ℕ) (σ : Spins N) (i : Fin N) :
    -(7521/3200 : ℝ) * (∫ x, ‖x i‖ ^ (49/20 : ℝ) *
      ‖graphComponent σ none (cutState F k) x‖ ^ 2) ≤
        hpsPowerKinetic 0 (cutState F k) σ i := by
  have ht := hpsReg_tendsto (k := k) (p := 49/20) (by norm_num) i
    (graph_sq_integrable (cutState F k) σ)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])
  refine le_of_tendsto_of_tendsto (ht.const_mul (-(7521/3200)))
    (hpsPowerKinetic_tendsto F k σ i) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hpsPowerKinetic_eq F k (show 0 < ε from hε)]
  exact hpsKinetic_hardy F k hε σ i

end
end AtomicIonization.Unconditional
