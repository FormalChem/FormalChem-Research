module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeGroundSymmetry
public import FormalChemResearch.UniversalIonization.Spectral.RealWeightedRemoval

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian MeasureTheory Filter HeSpatial
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 430000

-- 单粒子 1s 投影 P₁ 与正交投影 Q₁ = I - P₁
def heProj1s (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ)
    (x y : OAI.CoulombAtom.Space) : ℂ :=
  (∫ x' : OAI.CoulombAtom.Space, star (he1sOrbital x') * φ x' y) * he1sOrbital x

def heQ1s (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ)
    (x y : OAI.CoulombAtom.Space) : ℂ :=
  φ x y - heProj1s φ x y

def heProjectedOccupancy (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
  ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖heQ1s φ p.1 p.2‖ ^ 2

-- 异坐标压缩矩 m_+ = ‖r_x Q_{1,y} φ‖²（避开同坐标 > 0.095 陷阱）
def heCrossProjectedR2 (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
  ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖p.1‖ ^ 2 * ‖heQ1s φ p.2 p.1‖ ^ 2

def heOneElectronR2 (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
  ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖p.1‖ ^ 2 * ‖φ p.1 p.2‖ ^ 2

-- 总偶极 z 分量 D(x, y) = x_2 + y_2
def heDipoleSq (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
  ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space,
    ((p.1 ⟨2, by decide⟩ + p.2 ⟨2, by decide⟩) ^ 2) * ‖φ p.1 p.2‖ ^ 2

def heOneElectronR4 (φ : Wave) : ℝ := ∫ p : P, ‖p.1‖ ^ 4 * ‖φ p.1 p.2‖ ^ 2
def heDipoleFourth (φ : Wave) : ℝ := ∫ p : P, (p.1 2 + p.2 2) ^ 4 * ‖φ p.1 p.2‖ ^ 2
def heR2Variance (φ : Wave) : ℝ := heOneElectronR4 φ - (heOneElectronR2 φ) ^ 2

namespace HeSpatial
variable {φ : Wave} {u : H1} {Δ : ℝ}

def ρ (u : H1) (x : X) : ℝ := ‖val u x‖ ^ 2
def mean (u : H1) (f : X → ℝ) := ∫ x, f x * ρ u x
abbrev M := SmoothMultiplier (sectorDirections 2)
def dx (f : X → ℝ) (i : Fin 2) (a : Fin 3) (x : X) :=
  lineDeriv ℝ f x (direction i a)
def dirichlet (u : H1) (f : X → ℝ) :=
  ∑ i, ∑ a, mean u (fun x => dx f i a x ^ 2)

theorem int_ρ (u : H1) : Integrable (ρ u) := (Lp.memLp (val u)).norm.integrable_sq
theorem Ground.mass (h : Ground u) : (∫ x, ρ u x) = 1 := (l2_norm_sq (val u)).symm.trans h.1

theorem rep_mean (hr : Represents u φ) (f : P → ℝ) :
    mean u (fun x => f (x 0,x 1)) = ∫ p : P, f p * ‖φ p.1 p.2‖ ^ 2 := by
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => f p * ‖φ p.1 p.2‖ ^ 2))
  apply integral_congr_ae
  filter_upwards [hr] with x hx
  rw [ρ, hx]
  rfl

theorem rep_integrable (hr : Represents u φ) (f : P → ℝ)
    (hi : Integrable (fun x : X => f (x 0,x 1) * ρ u x)) :
    Integrable (fun p : P => f p * ‖φ p.1 p.2‖ ^ 2) := by
  apply ((volume_preserving_finTwoArrow Space).integrable_comp_emb
    (MeasurableEquiv.finTwoArrow.measurableEmbedding)).mp
  apply hi.congr
  filter_upwards [hr] with x hx
  rw [ρ,hx]
  rfl

section
attribute [local irreducible] E lift fermionGraph fermionGraphValue graphFormVector
  coulombFormOperator formEnergy
set_option maxHeartbeats 1000000 in
theorem Ground.projected (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ) (v : H1) :
    Δ * (‖val v‖ ^ 2 - ‖⟪val u, val v⟫_ℂ‖ ^ 2) ≤ energyOf v - E 2 2 * ‖val v‖ ^ 2 := by
  let z := ⟪val u, val v⟫_ℂ
  let r := v - z • u
  have e : z • u + r = v := by unfold r; abel
  have ho : ⟪val u, val r⟫_ℂ = 0 := by
    change ⟪val u, val v - z • val u⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, he_inner_one h.1, mul_one]
    exact sub_self _
  have hf := gap r ((rep_inner hr r).symm.trans ho)
  obtain ⟨hm,hq⟩ := he_weak_split ((lift_mass _).trans h.1) h.2
    ((lift_inner u r).trans ho) z
  have hl : z • lift u + lift r = lift v := by
    simpa only [map_add, map_smul] using congrArg lift e
  rw [hl,lift_mass,lift_mass] at hm
  rw [hl,lift_energy,lift_energy] at hq
  change Δ * (‖val v‖ ^ 2 - ‖z‖ ^ 2) ≤ _
  rw [hm,hq]
  linarith only [hf]

end

theorem multiplier_inner (p : M) (u : H1) :
    ⟪val u, val (p.apply u)⟫_ℂ = (mean u p.value : ℂ) := by
  rw [L2.inner_def, mean, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [p.apply_value u] with x hx
  change ⟪val u x, val (p.apply u) x⟫_ℂ = _
  rw [hx]
  simp only [ρ, RCLike.inner_apply, mul_assoc, Complex.mul_conj', Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem multiplier_sq (p : M) (u : H1) :
    ‖val (p.apply u)‖ ^ 2 = mean u (fun x => p.value x ^ 2) := by
  rw [l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [p.apply_value u] with x hx
  rw [hx,scaled_norm_sq]
  rfl

private theorem pot_cancel (p : M) (u : H1) (w : X → ℝ) :
    pot w (p.apply u) (p.apply u) = pot w (p.apply (p.apply u)) u := by
  apply integral_congr_ae
  filter_upwards [p.apply_value (p.apply u),p.apply_value u] with x hx hy
  simp only [val, hx,hy, RCLike.inner_apply, div_eq_mul_inv, map_mul,Complex.conj_ofReal]
  ring

theorem Ground.ims (h : Ground u) (p : M) :
    energyOf (p.apply u) - E 2 2 * ‖val (p.apply u)‖ ^ 2 = 1/2 * dirichlet u p.value := by
  have hw := congrArg Complex.re (h.weak_right (p.apply (p.apply u)))
  rw [Complex.re_ofReal_mul, l2_multiplier_pairing p.value (val u) (val (p.apply u))
    (val (p.apply (p.apply u))) (p.apply_value u) (p.apply_value _)] at hw
  have hd (i a) : ‖grad (p.apply u) i a‖ ^ 2 -
      (⟪grad (p.apply (p.apply u)) i a,grad u i a⟫_ℂ).re =
      mean u (fun x => dx p.value i a x ^ 2) := by
    apply l2_ims_identity p.value (dx p.value i a) (grad u i a) (val u)
    · exact p.apply_gradient u (i,a)
    filter_upwards [p.apply_gradient (p.apply u) (i,a), p.apply_value u] with x hx hy
    rw [hx,hy]
    rfl
  have hc : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  have ht : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hj (v : L) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [← hw]
  simp only [energyOf,form, pot_cancel,Complex.add_re,Complex.sub_re,
    show ∀ z : ℂ, (1/2 * z).re = 1/2 * z.re from fun z => by rw [hc,Complex.re_ofReal_mul],
    show ∀ z : ℂ, (2 * z).re = 2 * z.re from fun z => by rw [ht,Complex.re_ofReal_mul],
    Complex.re_sum,hj,dirichlet,← hd,Finset.sum_sub_distrib]
  ring

theorem Ground.poincare (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ) (p : M) :
    Δ * (mean u (fun x => p.value x ^ 2) - mean u p.value ^ 2) ≤
      1/2 * dirichlet u p.value := by
  have e := h.projected hr gap (p.apply u)
  rw [h.ims, multiplier_sq, multiplier_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs] at e
  exact e


abbrev χ (k : ℕ) := (truncationMultiplier 2 k).value

theorem compact_χ (k : ℕ) : HasCompactSupport (χ k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : X) (2 * truncationRadius k))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    (mul_nonneg (by norm_num) (truncationRadius_pos k).le)]
  exact fun i => le_of_not_gt fun h => hx (truncation_value_zero k x i h.le)

theorem even_χ (k : ℕ) (x : X) : χ k (-x) = χ k x := by
  change (∏ i, Real.cos (radialPhase 0 (truncationRadius k) (truncationRadius k) ((-x) i))) =
     ∏ i, Real.cos (radialPhase 0 (truncationRadius k) (truncationRadius k) (x i))
  simp [radialPhase,radialParameter]

def trunc {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : M :=
  let g := fun x => χ k x * f x
  have hg : ContDiff ℝ ∞ g := (truncationMultiplier 2 k).regular.mul hf
  have hc : HasCompactSupport g := (compact_χ k).mul_right
  { value := g
    regular := hg
    bound := by simpa only [Real.norm_eq_abs] using hc.exists_bound_of_continuous hg.continuous
    gradient_bound := by
      intro i
      simp_rw [show ∀ x, lineDeriv ℝ g x (sectorDirections 2 i) = fderiv ℝ g x (sectorDirections 2 i)
        from fun x => (hg.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hk : HasCompactSupport (fun x => fderiv ℝ g x (sectorDirections 2 i)) :=
        (hc.fderiv ℝ).comp_left (g := fun A : X →L[ℝ] ℝ => A (sectorDirections 2 i)) (by simp)
      simpa only [Real.norm_eq_abs] using hk.exists_bound_of_continuous
        ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) }

variable {f g : X → ℝ}

private theorem trunc_dx (hf : ContDiff ℝ ∞ f) (k : ℕ) (i a) (x : X) :
    dx (trunc hf k).value i a x = dx (χ k) i a x * f x + χ k x * dx f i a x :=
  smooth_lineDeriv_mul (truncationMultiplier 2 k).regular hf x _

private theorem trunc_bound (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x) (k : ℕ) (i a) (x : X) :
    |dx (trunc hf k).value i a x| ≤ (4 * (Real.pi * smoothTransitionBound) + 2) * g x := by
  have hr := truncationRadius_pos k
  have hb := mul_pos Real.pi_pos smoothTransitionBound_pos
  rw [trunc_dx,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul]
    by_cases h : ∀ j, ‖x j‖ ≤ 2 * truncationRadius k
    · have hx := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * truncationRadius k)).mpr h
      apply (mul_le_mul (truncation_derivative_scaled k x i a)
        ((h0 x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
          (by norm_num : (0:ℝ) ≤ 2)) (hg x))) (abs_nonneg _) (by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    push Not at h
    obtain ⟨j,hj⟩ := h
    rw [dx,truncation_gradient_zero k x j i a hj, abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (hg x)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (truncation_value_le_one k x)).trans (h1 i a x)

private theorem dirichlet_limit (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x)
    (hi : Integrable (fun x => g x ^ 2 * ρ u x)) :
    Tendsto (fun k => dirichlet u (trunc hf k).value) atTop (𝓝 (dirichlet u f)) := by
  unfold dirichlet mean
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => ?_
  let C := 4 * (Real.pi * smoothTransitionBound) + 2
  apply tendsto_integral_of_dominated_convergence (fun x => C ^ 2 * (g x ^ 2 * ρ u x))
  · intro k
    exact (((trunc hf k).derivative_continuous (i,a)).pow 2).aestronglyMeasurable.mul
      (int_ρ u).aestronglyMeasurable
  · exact hi.const_mul _
  · intro k
    refine Eventually.of_forall fun x => ?_
    have ht := pow_le_pow_left₀ (abs_nonneg _) (trunc_bound hf hg h0 h1 k i a x) 2
    rw [sq_abs, mul_pow] at ht
    have hρ : 0 ≤ ρ u x := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg (dx (trunc hf k).value i a x)) hρ),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [truncation_eventually_identity x] with k hk
  have e : dx (χ k) i a x = 0 := hk.2 i a
  rw [trunc_dx,e,show χ k x = 1 from hk.1,zero_mul,zero_add,one_mul]

theorem trunc_mean_limit (hf : ContDiff ℝ ∞ f) (hi : Integrable (fun x => f x * ρ u x)) :
    Tendsto (fun k => mean u (trunc hf k).value) atTop (𝓝 (mean u f)) := by
  unfold mean
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x * ρ u x‖)
  · intro k
    exact (trunc hf k).regular.continuous.aestronglyMeasurable.mul (int_ρ u).aestronglyMeasurable
  · exact hi.norm
  · intro k
    refine Eventually.of_forall fun x => ?_
    change ‖χ k x * f x * ρ u x‖ ≤ _
    rw [mul_assoc,norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (truncation_value_le_one k x)
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [truncation_eventually_identity x] with k hk
  change _ = χ k x * f x * ρ u x
  rw [show χ k x = 1 from hk.1,one_mul]

theorem Ground.trunc_mean_odd (h : Ground u) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ x, f (-x) = -f x) :
    Tendsto (fun k => mean u (trunc hf k).value) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  symm
  apply neg_eq_self.mp
  unfold mean
  rw [← integral_neg]
  refine Eq.trans ?_ (neg_integral _)
  apply integral_congr_ae
  filter_upwards [h.even] with x hx
  change -(χ k x * f x * ρ u x) = χ k (-x) * f (-x) * ρ u (-x)
  rw [even_χ, ho, ρ, ρ, hx,mul_neg,neg_mul]

/-- Exhaustion by the regions on which the smooth multiplier agrees with the polynomial. -/
theorem Ground.moment (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ)
    (hΔ : 0 < Δ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, 0 ≤ g x) (h0 : ∀ x, |f x| ≤ 2 * ‖x‖ * g x)
    (h1 : ∀ i a x, |dx f i a x| ≤ 2 * g x)
    (hi : Integrable (fun x => g x ^ 2 * ρ u x))
    {m : ℝ} (hm : Tendsto (fun k => mean u (trunc hf k).value) atTop (𝓝 m)) :
    Integrable (fun x => f x ^ 2 * ρ u x) ∧
    mean u (fun x => f x ^ 2) ≤ 1/2 * dirichlet u f / Δ + m ^ 2 := by
  let A (k : ℕ) := {x : X | χ k x = 1}
  have ha : AECover volume atTop A :=
    ⟨Eventually.of_forall fun x => (truncation_eventually_identity x).mono fun _ hk => hk.1,
     fun k => measurableSet_eq_fun (truncationMultiplier 2 k).regular.continuous.measurable
       measurable_const⟩
  let w := fun x => f x ^ 2 * ρ u x
  let B (k : ℕ) := 1/2 * dirichlet u (trunc hf k).value / Δ + mean u (trunc hf k).value ^ 2
  have ht : Tendsto B atTop (𝓝 (1/2 * dirichlet u f / Δ + m ^ 2)) :=
    (((dirichlet_limit hf hg h0 h1 hi).const_mul _).div_const _).add (hm.pow 2)
  have localBound (k) : IntegrableOn w (A k) ∧ (∫ x in A k, w x) ≤ B k := by
    let p := trunc hf k
    let b := fun x => p.value x ^ 2 * ρ u x
    have hb : Integrable b := by
      apply (int_ρ (p.apply u)).congr
      filter_upwards [p.apply_value u] with x hx
      simp only [ρ,val,hx,scaled_norm_sq,b]
    have e : Set.EqOn w b (A k) := by
      intro x hx
      change _ = (χ k x * f x) ^ 2 * ρ u x
      rw [show χ k x = 1 from hx,one_mul]
    rw [integrableOn_congr_fun e (ha.measurableSet k),setIntegral_congr_fun (ha.measurableSet k) e]
    refine ⟨hb.integrableOn, (setIntegral_le_integral hb
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_⟩
    unfold B
    apply (sub_le_iff_le_add).mp
    rw [le_div_iff₀ hΔ,mul_comm]
    exact h.poincare hr gap p
  obtain ⟨C,hC⟩ := ht.isBoundedUnder_le
  have hC' : ∀ᶠ k in atTop, B k ≤ C := hC
  have hw := ha.integrable_of_integral_bounded_of_nonneg_ae (f := w) C
    (fun k => (localBound k).1) (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hC'.mono fun k hk => (localBound k).2.trans hk)
  exact ⟨hw,le_of_tendsto_of_tendsto (ha.integral_tendsto_of_countably_generated hw) ht
    (Eventually.of_forall fun k => (localBound k).2)⟩


def coord (a : Fin 3) : X →L[ℝ] ℝ := (EuclideanSpace.proj a).comp (electronProjection 0)
def dip : X →L[ℝ] ℝ := coord 2 + (EuclideanSpace.proj 2).comp (electronProjection 1)
def rad (x : X) := ‖x 0‖ ^ 2

theorem dx_linear (l : X →L[ℝ] ℝ) (i a x) : dx l i a x = l (direction i a) := by
  rw [dx,(l.differentiableAt).lineDeriv_eq_fderiv,l.fderiv]

theorem dx_coord (j i a x) :
    dx (coord j) i a x = if i = 0 then (if a = j then 1 else 0) else 0 := by
  rw [dx_linear]
  change direction (N := 2) i a (0 : Fin 2) j = _
  fin_cases i <;> simp [direction,eq_comm]

theorem dx_dip (i a x) : dx dip i a x = if a = 2 then 1 else 0 := by
  rw [dx_linear]
  change direction (N := 2) i a (0 : Fin 2) 2 + direction (N := 2) i a (1 : Fin 2) 2 = _
  fin_cases i <;> simp [direction,eq_comm]

theorem dx_rad (i a x) : dx rad i a x = if i = 0 then 2 * x 0 a else 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).norm_sq
  change HasFDerivAt rad _ x at h
  rw [dx,h.differentiableAt.lineDeriv_eq_fderiv,h.fderiv]
  fin_cases i <;> simp [direction,EuclideanSpace.inner_single_right]

theorem coord_bound (j x) : |coord j x| ≤ ‖x‖ :=
  (show |x 0 j| ≤ ‖x 0‖ from PiLp.norm_apply_le (x 0) j).trans (norm_le_pi_norm x 0)

theorem dip_bound (x) : |dip x| ≤ 2 * ‖x‖ := by
  change |x 0 2 + x 1 2| ≤ _
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add (coord_bound 2 x)
    ((show |x 1 2| ≤ ‖x 1‖ from PiLp.norm_apply_le (x 1) 2).trans (norm_le_pi_norm x 1)))

theorem Ground.linear_bound (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ)
    (hΔ : 0 < Δ) (l : X →L[ℝ] ℝ) (hl : ∀ x, |l x| ≤ 2 * ‖x‖)
    (hd : ∀ i a, |l (direction i a)| ≤ 1) :
    Integrable (fun x => (l x)^2 * ρ u x) ∧
    mean u (fun x => (l x)^2) ≤ 1/2 * (∑ i, ∑ a, l (direction i a) ^ 2) / Δ := by
  have hi : Integrable (fun x => (1:ℝ)^2 * ρ u x) := by simpa using int_ρ u
  have hm := h.moment hr gap hΔ l.contDiff (g := fun _ => 1) (fun _ => zero_le_one)
    (fun x => by rw [mul_one]; exact hl x)
    (fun i a x => by rw [dx_linear]; linarith [hd i a]) hi
    (h.trunc_mean_odd l.contDiff (fun x => map_neg l x))
  simpa only [dirichlet,mean,dx_linear, integral_const_mul,h.mass,mul_one,
    zero_pow (by decide : 2 ≠ 0),add_zero] using hm

theorem Ground.coordinate (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ)
    (hΔ : 0 < Δ) (j : Fin 3) :
    Integrable (fun x : X => x 0 j ^ 2 * ρ u x) ∧
    mean u (fun x => x 0 j ^ 2) ≤ 1/2 / Δ := by
  have e (i a) : coord j (direction i a) =
      if i = 0 then (if a = j then 1 else 0) else 0 :=
    (dx_linear (coord j) i a 0).symm.trans (dx_coord j i a 0)
  have ht := h.linear_bound hr gap hΔ (coord j)
    (fun x => (coord_bound j x).trans (by linarith [norm_nonneg x]))
    (fun i a => by rw [e]; split_ifs <;> norm_num)
  have hs : (∑ i, ∑ a, coord j (direction i a) ^ 2) = 1 := by
    simp [e,ite_pow]
  rw [hs,mul_one] at ht
  exact ht

theorem Ground.dipole (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => dip x ^ 2 * ρ u x) ∧ mean u (fun x => dip x ^ 2) ≤ 1 / Δ := by
  have e (i a) : dip (direction i a) = if a = 2 then 1 else 0 :=
    (dx_linear dip i a 0).symm.trans (dx_dip i a 0)
  have ht := h.linear_bound hr gap hΔ dip dip_bound
    (fun i a => by rw [e]; split_ifs <;> norm_num)
  have hs : (∑ i, ∑ a, dip (direction i a) ^ 2) = 2 := by
    norm_num [e,Fin.sum_univ_two,ite_pow]
  rw [hs,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact ht

theorem rad_sum (x : X) : rad x = ∑ j, x 0 j ^ 2 := by
  simp [rad,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

theorem Ground.radius (h : Ground u) (hr : Represents u φ) (gap : Gap φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => rad x * ρ u x) ∧ mean u rad ≤ 3/2 / Δ := by
  have hi (j) := (h.coordinate hr gap hΔ j).1
  unfold mean
  simp only [rad_sum, Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun j _ => (h.coordinate hr gap hΔ j).2).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

private theorem mean_scale (u : H1) (f : X → ℝ) (b : ℝ) :
    mean u (fun x => b * f x) = b * mean u f := by
  simp only [mean,mul_assoc,integral_const_mul]

theorem Ground.radius_fourth (h : Ground u) (hr : Represents u φ)
    (gap : Gap φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => rad x ^ 2 * ρ u x) ∧
    mean u (fun x => rad x ^ 2) ≤ 2 * mean u rad / Δ + mean u rad ^ 2 := by
  have hf : ContDiff ℝ ∞ rad := (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin 2 => Space) 0)
  have hi := (h.radius hr gap hΔ).1
  have hd : dirichlet u rad = 4 * mean u rad := by
    have he (a : Fin 3) : mean u (fun x => dx rad 0 a x ^ 2) =
        4 * mean u (fun x => x 0 a ^ 2) := by
      rw [← mean_scale]
      congr 1
      funext x
      rw [dx_rad, ite_eq_left rfl]
      ring
    have hz (a : Fin 3) : mean u (fun x => dx rad 1 a x ^ 2) = 0 := by
      simp [mean, dx_rad]
    rw [dirichlet,Fin.sum_univ_two]
    simp only [he,hz,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
    congr 1
    unfold mean
    simp only [rad_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun j _ => (h.coordinate hr gap hΔ j).1)]
  have hb := h.moment hr gap hΔ hf (g := fun x => ‖x 0‖) (fun _ => norm_nonneg _)
    (fun x => by
      rw [rad,abs_of_nonneg (sq_nonneg _),sq]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_le_pi_norm x 0,norm_nonneg x])
        (norm_nonneg _))
    (fun i a x => by
      rw [dx_rad]
      split
      · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x 0) a) (by norm_num)
      · rw [abs_zero]; positivity)
    hi (trunc_mean_limit hf hi)
  rwa [hd,← mul_assoc,show (1/2 : ℝ) * 4 = 2 by norm_num] at hb

theorem Ground.dipole_fourth (h : Ground u) (hr : Represents u φ)
    (gap : Gap φ Δ) (hΔ : 0 < Δ) :
    Integrable (fun x => dip x ^ 4 * ρ u x) ∧ mean u (fun x => dip x ^ 4) ≤ 5 / Δ ^ 2 := by
  let f := fun x => dip x ^ 2
  have hf : ContDiff ℝ ∞ f := dip.contDiff.pow 2
  have he (i a x) : dx f i a x = if a = 2 then 2 * dip x else 0 := by
    change dx (fun x => dip x ^ 2) _ _ _ = _
    simp only [dx,sq,smooth_lineDeriv_mul dip.contDiff dip.contDiff,
      show lineDeriv ℝ dip x (direction i a) = _ from dx_dip i a x]
    split <;> ring
  have hd : dirichlet u f = 8 * mean u f := by
    have e (i a) : mean u (fun x => dx f i a x ^ 2) =
        if a = 2 then 4 * mean u f else 0 := by
      split_ifs with ha
      · rw [← mean_scale]
        congr 1
        funext x
        rw [he,ite_eq_left ha]
        unfold f
        ring
      simp [mean,he,ha]
    simp [dirichlet,e]
    ring
  obtain ⟨hi,hm⟩ := h.dipole hr gap hΔ
  have hi' : Integrable (fun x => |dip x| ^ 2 * ρ u x) := by simpa only [sq_abs] using hi
  have hb := h.moment hr gap hΔ hf (g := fun x => |dip x|) (fun _ => abs_nonneg _)
    (fun x => by
      change |dip x ^ 2| ≤ _
      rw [abs_pow,sq]
      exact mul_le_mul_of_nonneg_right (dip_bound x) (abs_nonneg _))
    (fun i a x => by
      rw [he]
      split
      · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      · rw [abs_zero]; positivity)
    hi' (trunc_mean_limit hf hi)
  have e4 (x) : f x ^ 2 = dip x ^ 4 := by unfold f; ring
  simp only [hd,e4] at hb
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hm0 : 0 ≤ mean u f := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 8))
      (by norm_num : (0:ℝ) ≤ 1/2)) hΔ.le) (pow_le_pow_left₀ hm0 hm 2)).trans ?_
  exact le_of_eq (by field_simp; ring)


theorem rep_mem (hr : Represents u φ) : MemLp (fun p : P => φ p.1 p.2) 2 := by
  have h : MemLp (amp φ) 2 := (memLp_congr_ae hr).mp (Lp.memLp (val u))
  exact h.comp_measurePreserving (volume_preserving_finTwoArrow Space).symm

theorem rep_r2 (hr : Represents u φ) : mean u rad = heOneElectronR2 φ :=
  rep_mean hr (fun p => ‖p.1‖ ^ 2)

theorem rep_dipole (hr : Represents u φ) : mean u (fun x => dip x ^ 2) = heDipoleSq φ :=
  rep_mean hr (fun p => (p.1 2 + p.2 2) ^ 2)

end HeSpatial

variable {φ : Wave} {Δ : ℝ}

namespace IsHeGroundSpatialSinglet

theorem mem (h : IsHeGroundSpatialSinglet φ) : MemLp (fun p : P => φ p.1 p.2) 2 := by
  obtain ⟨_,hr,_⟩ := h.spatial
  exact rep_mem hr

theorem mass (h : IsHeGroundSpatialSinglet φ) : (∫ p : P, ‖φ p.1 p.2‖ ^ 2) = 1 := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  simpa only [mean,one_mul,hg.mass] using (rep_mean hr (fun _ => 1)).symm

theorem radius_integrable (h : IsHeGroundSpatialSinglet φ) :
    Integrable (fun p : P => ‖p.1‖ ^ 2 * ‖φ p.1 p.2‖ ^ 2) := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  exact rep_integrable hr (fun p => ‖p.1‖ ^ 2) (hg.radius hr h.bare_gap heBareGap_pos).1

theorem dipole_integrable (h : IsHeGroundSpatialSinglet φ) :
    Integrable (fun p : P => (p.1 2 + p.2 2) ^ 2 * ‖φ p.1 p.2‖ ^ 2) := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  exact rep_integrable hr (fun p => (p.1 2 + p.2 2) ^ 2) (hg.dipole hr h.bare_gap heBareGap_pos).1

theorem radius_fourth_integrable (h : IsHeGroundSpatialSinglet φ) :
    Integrable (fun p : P => ‖p.1‖ ^ 4 * ‖φ p.1 p.2‖ ^ 2) := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  refine rep_integrable hr (fun p => ‖p.1‖ ^ 4) ?_
  simpa only [rad,← pow_mul] using (hg.radius_fourth hr h.bare_gap heBareGap_pos).1

theorem dipole_fourth_integrable (h : IsHeGroundSpatialSinglet φ) :
    Integrable (fun p : P => (p.1 2 + p.2 2) ^ 4 * ‖φ p.1 p.2‖ ^ 2) := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  exact rep_integrable hr (fun p => (p.1 2 + p.2 2) ^ 4)
    (hg.dipole_fourth hr h.bare_gap heBareGap_pos).1

theorem radius_bound (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ) (gap : Gap φ Δ) :
    heOneElectronR2 φ ≤ (3/2) / Δ := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  rw [← rep_r2 hr]
  exact (hg.radius hr gap hΔ).2

theorem radius_fourth_bound (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ) (gap : Gap φ Δ) :
    heOneElectronR4 φ ≤ heOneElectronR2 φ ^ 2 + 2 * heOneElectronR2 φ / Δ := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  have he : mean u (fun x => rad x ^ 2) = heOneElectronR4 φ := by
    simp only [rad, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl, heOneElectronR4]
    exact rep_mean hr (fun p => ‖p.1‖ ^ 4)
  rw [← he, ← rep_r2 hr,add_comm]
  exact (hg.radius_fourth hr gap hΔ).2

theorem variance_bound (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ) (gap : Gap φ Δ) :
    heR2Variance φ ≤ 2 * heOneElectronR2 φ / Δ := by
  unfold heR2Variance
  linarith only [h.radius_fourth_bound hΔ gap]

theorem dipole_bound (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ) (gap : Gap φ Δ) :
    heDipoleSq φ ≤ 1 / Δ := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  rw [← rep_dipole hr]
  exact (hg.dipole hr gap hΔ).2

theorem dipole_fourth_bound (h : IsHeGroundSpatialSinglet φ) (hΔ : 0 < Δ) (gap : Gap φ Δ) :
    heDipoleFourth φ ≤ 5 / Δ ^ 2 := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  have he : mean u (fun x => dip x ^ 4) = heDipoleFourth φ :=
    rep_mean hr (fun p => (p.1 2 + p.2 2) ^ 4)
  rw [← he]
  exact (hg.dipole_fourth hr gap hΔ).2

theorem bare_moments (h : IsHeGroundSpatialSinglet φ) :
    heOneElectronR2 φ ≤ (3/2) / heBareGap ∧
    heR2Variance φ ≤ 2 * heOneElectronR2 φ / heBareGap ∧
    heDipoleSq φ ≤ 1 / heBareGap ∧ heDipoleFourth φ ≤ 5 / heBareGap ^ 2 :=
  ⟨h.radius_bound heBareGap_pos h.bare_gap, h.variance_bound heBareGap_pos h.bare_gap,
    h.dipole_bound heBareGap_pos h.bare_gap, h.dipole_fourth_bound heBareGap_pos h.bare_gap⟩

end IsHeGroundSpatialSinglet


namespace HeSpatial

def l2Distance (φ τ : Wave) := Real.sqrt (∫ p : P, ‖φ p.1 p.2 - τ p.1 p.2‖ ^ 2)

def SpinValue (F : fermionSpace 2) (φ : Wave) : Prop :=
  ∀ s, ∀ᵐ x : X, F.val s x = heSingletSpin s * amp φ x

theorem Matches.spinValue {F : fermionGraph 2} (h : Matches F φ) :
    SpinValue (fermionGraphValue 2 F) φ := by
  intro s
  filter_upwards [h.2 s] with x hx
  change graphComponent s none F x = _
  rw [hx,heSingletSpin]
  split_ifs <;> simp only [c,zero_mul]

theorem spin_distance {F G : fermionSpace 2} {τ : Wave} (hf : SpinValue F φ)
    (hg : SpinValue G τ) : l2Distance φ τ = ‖F - G‖ := by
  let I := ∫ p : P, ‖φ p.1 p.2 - τ p.1 p.2‖ ^ 2
  have he (s) : ‖F.val s - G.val s‖ ^ 2 = ‖heSingletSpin s‖ ^ 2 * I := by
    have hI : (∫ x : X, ‖amp φ x - amp τ x‖ ^ 2) = I :=
      (volume_preserving_finTwoArrow Space).integral_comp'
        (fun p => ‖φ p.1 p.2 - τ p.1 p.2‖ ^ 2)
    rw [l2_norm_sq, ← hI, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F.val s) (G.val s),hf s,hg s] with x hx hy hz
    rw [hx, Pi.sub_apply, hy, hz, ← mul_sub, norm_mul, mul_pow]
  have hs : ‖F - G‖ ^ 2 = I := by
    change ‖F.val - G.val‖ ^ 2 = I
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ s, ‖F.val s - G.val s‖ ^ 2 = I
    simp only [he,← Finset.sum_mul,heSingletSpin_mass,one_mul]
  change Real.sqrt I = _
  rw [← hs,Real.sqrt_sq (norm_nonneg _)]

theorem weight_mem {f : P → ℂ} (hf : MemLp f 2) {w : P → ℝ} (hw : Continuous w)
    (hi : Integrable (fun p => w p ^ 2 * ‖f p‖ ^ 2)) :
    MemLp (fun p => (w p : ℂ) * f p) 2 := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.comp hw).aestronglyMeasurable.mul hf.aestronglyMeasurable)).mpr
  simpa only [Pi.mul_apply,Function.comp_apply,scaled_norm_sq] using hi

private theorem compare_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y a b : V) (he : ⟪a,y⟫_ℂ = ⟪x,b⟫_ℂ) :
    (⟪a,x⟫_ℂ).re ≤ (⟪b,y⟫_ℂ).re + ‖x-y‖ * (‖a‖ + ‖b‖) := by
  have h₁ := (Complex.re_le_norm ⟪a,x-y⟫_ℂ).trans (norm_inner_le_norm _ _)
  have h₂ := (Complex.re_le_norm ⟪x-y,b⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right,he,Complex.sub_re] at h₁
  have hb : (⟪y,b⟫_ℂ).re = (⟪b,y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y b
  rw [inner_sub_left,Complex.sub_re,hb] at h₂
  change _ - (⟪b,y⟫_ℂ).re ≤ _ at h₂
  linarith only [h₁,h₂]

open OAI.Coulomb in
theorem moment_comparison {f g : P → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    {w : P → ℝ} (hw : Continuous w)
    (hi : Integrable (fun p => w p ^ 2 * ‖f p‖ ^ 2))
    (hj : Integrable (fun p => w p ^ 2 * ‖g p‖ ^ 2)) :
    (∫ p, w p * ‖f p‖ ^ 2) ≤ (∫ p, w p * ‖g p‖ ^ 2) +
      Real.sqrt (∫ p, ‖f p - g p‖ ^ 2) *
        (Real.sqrt (∫ p, w p ^ 2 * ‖f p‖ ^ 2) + Real.sqrt (∫ p, w p ^ 2 * ‖g p‖ ^ 2)) := by
  have ha := weight_mem hf hw hi
  have hb := weight_mem hg hw hj
  have he : ⟪ha.toLp _,hg.toLp g⟫_ℂ = ⟪hf.toLp f,hb.toLp _⟫_ℂ := by
    rw [inner_toLp_complex, inner_toLp_complex]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [Complex.star_def,map_mul,Complex.conj_ofReal]
      ring
  have hs (k : P → ℂ) (hk : MemLp k 2)
      (hl : MemLp (fun p => (w p : ℂ) * k p) 2) :
      (⟪hl.toLp _,hk.toLp _⟫_ℂ).re = ∫ p, w p * ‖k p‖ ^ 2 := by
    rw [l2_inner_re]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp,hl.coeFn_toLp] with x hx hy
    rw [hx,hy,complex_real_weight_pairing]
  have hh := compare_inner _ _ _ _ he
  rw [hs f hf ha, hs g hg hb,← MemLp.toLp_sub hf hg] at hh
  have norm_id (k : P → ℂ) (hk : MemLp k 2) :
      ‖hk.toLp _‖ = Real.sqrt (∫ p, ‖k p‖ ^ 2) := by
    rw [← norm_toLp_sq_complex hk,Real.sqrt_sq (norm_nonneg _)]
  simpa only [norm_id _ (hf.sub hg),norm_id _ ha,norm_id _ hb,Pi.sub_apply,scaled_norm_sq] using hh

end HeSpatial

variable {τ : Wave} {d : ℝ}

theorem IsHeGroundSpatialSinglet.compare_radius (h : IsHeGroundSpatialSinglet φ)
    (ht : MemLp (fun p : P => τ p.1 p.2) 2)
    (ht4 : Integrable (fun p : P => ‖p.1‖ ^ 4 * ‖τ p.1 p.2‖ ^ 2))
    (hd : l2Distance φ τ ≤ d) :
    heOneElectronR2 φ ≤ heOneElectronR2 τ +
      d * (Real.sqrt (heOneElectronR4 φ) + Real.sqrt (heOneElectronR4 τ)) := by
  have e (x : Space) : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := by ring
  have h₁ := moment_comparison h.mem ht (w := fun p => ‖p.1‖ ^ 2) (by fun_prop)
    (by simpa only [e] using h.radius_fourth_integrable) (by simpa only [e] using ht4)
  simp only [e] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by positivity)))

theorem IsHeGroundSpatialSinglet.compare_dipole (h : IsHeGroundSpatialSinglet φ)
    (ht : MemLp (fun p : P => τ p.1 p.2) 2)
    (ht4 : Integrable (fun p : P => (p.1 2 + p.2 2) ^ 4 * ‖τ p.1 p.2‖ ^ 2))
    (hd : l2Distance φ τ ≤ d) :
    heDipoleSq φ ≤ heDipoleSq τ +
      d * (Real.sqrt (heDipoleFourth φ) + Real.sqrt (heDipoleFourth τ)) := by
  have e (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have h₁ := moment_comparison h.mem ht (w := fun p => (p.1 2 + p.2 2) ^ 2) (by fun_prop)
    (by simpa only [e] using h.dipole_fourth_integrable) (by simpa only [e] using ht4)
  simp only [e] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by positivity)))

end
end AtomicIonization.Unconditional
