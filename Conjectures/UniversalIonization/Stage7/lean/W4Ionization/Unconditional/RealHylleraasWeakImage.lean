import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeTempleForm
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHylleraasCertificate

namespace W4Ionization.Unconditional.Hylleraas
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000

abbrev X := Configuration 2
abbrev K := Fin 2 × Fin 3
abbrev L := Lp ℂ 2 (volume : Measure X)
abbrev U := weakGraph (sectorDirections 2)
def pt (x : X) : Space × Space := (x 0, x 1)
theorem pt_mp : MeasurePreserving pt := volume_preserving_finTwoArrow Space

def Regular (x : X) := x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 0 - x 1 ≠ 0

theorem regular_ae : ∀ᵐ x : X, Regular x := by
  filter_upwards [pt_mp.quasiMeasurePreserving.ae weight_pos_ae] with x h
  simp only [pt, weight, stu] at h
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · simp [h0] at h
  · simp [h1] at h
  · simp [h2] at h

abbrev dir (k : K) : X := direction k.1 k.2
def D (k : K) (f : X → ℝ) (x : X) := lineDeriv ℝ f x (dir k)

private def eps (n : ℕ) := 1 / ((n:ℝ)+1)
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

private def tube (P : X →L[ℝ] Space) (n : ℕ) (x : X) :=
  Real.sin (radialPhase 0 (eps n) (eps n) (P x))

private theorem tube_smooth (P : X →L[ℝ] Space) (n : ℕ) : ContDiff ℝ ∞ (tube P n) :=
  (radialPhase_regular _ _ _).sin.comp P.contDiff

private theorem tube_outer (P : X →L[ℝ] Space) (n : ℕ) {x : X}
    (h : 2 * eps n < ‖P x‖) : tube P n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [P.continuous.norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (radialCut_outer (y := 0) (x := P y) (eps_pos n).le (eps_pos n)
    (by rw [sub_zero, ← two_mul]; exact le_of_lt hy)).2

private theorem tube_inner (P : X →L[ℝ] Space) (n : ℕ) {x : X}
    (h : P x = 0) : tube P n =ᶠ[𝓝 x] fun _ => 0 := by
  have he : ‖P x‖ < eps n := by rw [h, norm_zero]; exact eps_pos n
  filter_upwards [P.continuous.norm.continuousAt.eventually (gt_mem_nhds he)] with y hy
  exact (radialCut_inner (y := 0) (x := P y) (eps_pos n).le (eps_pos n)
    (by rw [sub_zero]; exact le_of_lt hy)).2

private def C := Real.pi * smoothTransitionBound
private theorem Cpos : 0 < C := mul_pos Real.pi_pos smoothTransitionBound_pos

private theorem D_const (k : K) {x : X} {f : X → ℝ} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) : D k f x = 0 := by
  rw [D, h.lineDeriv_eq]
  exact deriv_const _ _

private theorem tube_bound (P : X →L[ℝ] Space) (k : K)
    (hp : P (dir k) = spaceDirections k.2 ∨ P (dir k) = 0 ∨
      P (dir k) = -spaceDirections k.2) (n : ℕ) (x : X) (hx : P x ≠ 0) :
    |D k (tube P n) x| ≤ 2*C / ‖P x‖ := by
  have hh := norm_pos_iff.mpr hx
  have hc := Cpos
  by_cases h : 2 * eps n < ‖P x‖
  · rw [D_const k (tube_outer P n h), abs_zero]
    positivity
  let f := fun z => Real.sin (radialPhase 0 (eps n) (eps n) z)
  have hd := (radialPhase_regular 0 (eps n) (eps n)).sin.differentiable (by simp) (P x)
  have hd' : DifferentiableAt ℝ f (P x) := hd
  have hb : |lineDeriv ℝ f (P x) (spaceDirections k.2)| ≤ C / eps n := by
    unfold f
    rw [radial_sin_derivative, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact radialPhase_derivative_le 0 (eps_pos n).le (eps_pos n) _ _)
  have hle : C / eps n ≤ 2*C / ‖P x‖ := by
    rw [div_le_div_iff₀ (eps_pos n) hh]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hc.le]
  change |lineDeriv ℝ (f ∘ P) x (dir k)| ≤ _
  rw [((hd'.hasFDerivAt.comp x P.hasFDerivAt).hasLineDerivAt _).lineDeriv,
    ContinuousLinearMap.comp_apply, ← hd'.lineDeriv_eq_fderiv]
  rcases hp with e|e|e
  · rw [e]; exact hb.trans hle
  · rw [e, lineDeriv_zero, abs_zero]; positivity
  · rw [e, lineDeriv_neg, abs_neg]; exact hb.trans hle


private abbrev A : X →L[ℝ] Space := electronProjection 0
private abbrev B : X →L[ℝ] Space := electronProjection 1
private abbrev R : X →L[ℝ] Space := A - B
private def χ (n : ℕ) (x : X) : ℝ :=
  (truncationMultiplier 2 n).value x * tube A n x * tube B n x * tube R n x

private theorem χ_smooth (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
  ((((truncationMultiplier 2 n).regular.mul (tube_smooth A n)).mul
    (tube_smooth B n)).mul (tube_smooth R n))

private theorem χ_compact (n : ℕ) : HasCompactSupport (χ n) := by
  apply HasCompactSupport.intro (K := Metric.closedBall 0 (2 * truncationRadius n))
    (isCompact_closedBall _ _)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  obtain ⟨i,hi⟩ : ∃ i, 2 * truncationRadius n < ‖x i‖ := by
    by_contra! hn
    exact hx.not_ge ((pi_norm_le_iff_of_nonneg (by have := truncationRadius_pos n; positivity)).mpr hn)
  simp only [χ, truncation_value_zero n x i hi.le, zero_mul]

private theorem χ_zero (n : ℕ) {x : X} (hx : ¬Regular x) :
    χ n =ᶠ[𝓝 x] fun _ => 0 := by
  unfold Regular at hx
  push Not at hx
  by_cases h : x 0 = 0
  · filter_upwards [tube_inner A n (x := x) h] with y hy
    simp [χ, hy]
  by_cases h' : x 1 = 0
  · filter_upwards [tube_inner B n (x := x) h'] with y hy
    simp [χ, hy]
  filter_upwards [tube_inner R n (x := x) (hx h h')] with y hy
  simp [χ, hy]

private theorem tube_event (P : X →L[ℝ] Space) {x : X} (h : P x ≠ 0) :
    ∀ᶠ n in atTop, tube P n x = 1 ∧ ∀ k, D k (tube P n) x = 0 := by
  have he : Tendsto (fun n => 2 * eps n) atTop (𝓝 0) := by
    simpa only [eps,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  filter_upwards [he.eventually (gt_mem_nhds (norm_pos_iff.mpr h))] with n hn
  exact ⟨(tube_outer P n hn).eq_of_nhds, fun k => D_const k (tube_outer P n hn)⟩

private theorem χ_event {x : X} (hx : Regular x) :
    ∀ᶠ n in atTop, χ n x = 1 ∧ ∀ k, D k (χ n) x = 0 := by
  filter_upwards [truncation_eventually_identity x, tube_event A (x := x) hx.1,
    tube_event B (x := x) hx.2.1, tube_event R (x := x) hx.2.2] with n ho ha hb hr
  refine ⟨by simp only [χ, ho.1, ha.1, hb.1, hr.1, one_mul], fun k => ?_⟩
  have h := (truncationMultiplier 2 n).regular
  unfold D χ
  rw [smooth_lineDeriv_mul ((h.mul (tube_smooth A n)).mul (tube_smooth B n)) (tube_smooth R n),
    smooth_lineDeriv_mul (h.mul (tube_smooth A n)) (tube_smooth B n),
    smooth_lineDeriv_mul h (tube_smooth A n)]
  simp only [show lineDeriv ℝ (tube A n) x (dir k) = 0 from ha.2 k,
    show lineDeriv ℝ (tube B n) x (dir k) = 0 from hb.2 k,
    show lineDeriv ℝ (tube R n) x (dir k) = 0 from hr.2 k,
    show lineDeriv ℝ (truncationMultiplier 2 n).value x (dir k) = 0 from ho.2 k.1 k.2, zero_mul, mul_zero, add_zero]

private def W (x : X) := C + 2*C / ‖A x‖ + 2*C / ‖B x‖ + 2*C / ‖R x‖

private theorem mul_bound {f g : X → ℝ} {a b : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : K) (x : X)
    (h : |f x| ≤ 1 ∧ |D k f x| ≤ a) (j : |g x| ≤ 1 ∧ |D k g x| ≤ b) :
    |f x * g x| ≤ 1 ∧ |D k (fun y => f y*g y) x| ≤ a+b := by
  rw [abs_mul, D, smooth_lineDeriv_mul hf hg]
  refine ⟨(mul_le_of_le_one_left (abs_nonneg _) h.1).trans j.1, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) j.1).trans h.2)
    ((mul_le_of_le_one_left (abs_nonneg _) h.1).trans j.2)

private theorem χ_bound (n : ℕ) (k : K) {x : X} (hx : Regular x) :
    |χ n x| ≤ 1 ∧ |D k (χ n) x| ≤ W x := by
  have ho := (truncationMultiplier 2 n).regular
  refine mul_bound ((ho.mul (tube_smooth A n)).mul (tube_smooth B n)) (tube_smooth R n) k x
    (mul_bound (ho.mul (tube_smooth A n)) (tube_smooth B n) k x
      (mul_bound ho (tube_smooth A n) k x
        ⟨truncation_value_le_one n x, truncation_derivative_bound n x k.1 k.2⟩
        ⟨Real.abs_sin_le_one _,tube_bound A k ?_ n x hx.1⟩)
      ⟨Real.abs_sin_le_one _,tube_bound B k ?_ n x hx.2.1⟩)
    ⟨Real.abs_sin_le_one _,tube_bound R k ?_ n x hx.2.2⟩
  all_goals
    rcases k with ⟨i,a⟩
    fin_cases i <;> simp [A,B,R,dir,direction,electronProjection,spaceDirections]


structure Test (g : X → ℂ) (dg : K → X → ℂ) : Prop where
  mem : MemLp g 2
  grad : ∀ k, MemLp (dg k) 2
  weak : ∀ k, IsWeakDerivative (dir k) g (dg k)

variable {g : X → ℂ} {dg : K → X → ℂ}

theorem Test.hardy (h : Test g dg) (P : X →L[ℝ] Space)
    (i : Fin 2) (hi : ∀ a, P (direction i a) = EuclideanSpace.single a 1) :
    MemLp (fun x => ‖g x‖ / ‖P x‖) 2 := by
  apply (memLp_two_iff_integrable_sq (h.mem.norm.aestronglyMeasurable.div₀
    P.continuous.norm.aestronglyMeasurable)).mpr
  simp only [Pi.div_apply,div_pow]
  exact (linear_hardy_integrable_bound P (direction i) hi h.mem
    (fun a => h.grad (i,a)) (fun a => h.weak (i,a))).1

private theorem Test.weighted (h : Test g dg) :
    MemLp (fun x => ‖g x‖ * W x) 2 := by
  have h1 := h.hardy A 0 (by intro a; simp [A,electronProjection,direction])
  have h2 := h.hardy B 1 (by intro a; simp [B,electronProjection,direction])
  have h3 := h.hardy R 0 (by intro a; simp [A,B,R,electronProjection,direction])
  convert (((h.mem.norm.const_mul C).add (h1.const_mul (2*C))).add
    (h2.const_mul (2*C))).add (h3.const_mul (2*C)) using 1
  ext x
  simp only [W, Pi.add_apply]
  ring

private theorem D_mul (k : K) {f p : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hp : DifferentiableAt ℝ p x) :
    D k (fun y => f y * p y) x = D k f x * p x + f x * D k p x := by
  change lineDeriv ℝ (f * p) x (dir k) = _
  rw [(hf.mul hp).lineDeriv_eq_fderiv,D,D,hf.lineDeriv_eq_fderiv,hp.lineDeriv_eq_fderiv]
  rw [fderiv_mul hf hp]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

def Smooth (f : X → ℝ) := ∀ x, Regular x → ContDiffAt ℝ ∞ f x

private theorem cut_smooth {f : X → ℝ} (hf : Smooth f) (n : ℕ) :
    ContDiff ℝ ∞ (fun x => χ n x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Regular x
  · exact (χ_smooth n).contDiffAt.mul (hf x hx)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [χ_zero n hx] with y hy
    simp [hy]

private theorem cut_limit {f : X → ℝ} (h : MemLp g 2) (hf : MemLp f 2) :
    Tendsto (fun n => ∫ x, g x * (↑(χ n x * f x) : ℂ)) atTop
      (𝓝 (∫ x, g x * (f x : ℂ))) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖f x‖)
    (fun n => h.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((χ_smooth n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)))
    (h.norm.integrable_mul hf.norm)
  · intro n
    filter_upwards [regular_ae] with x hx
    simp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs (χ _ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (χ_bound n (0,0) hx).1) (norm_nonneg _)
  filter_upwards [regular_ae] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [χ_event hx] with n hn
  simp only [Pi.mul_apply,hn.1,one_mul]

/-- The three radial cutoffs remove the nuclear and pair collision sets.
The derivative of each cutoff is controlled by the corresponding Hardy weight. -/
theorem Test.ibp {ι : Type} [Fintype ι] (h : Test g dg)
    (k : ι → K) (f : ι → X → ℝ) (hf : ∀ j, MemLp (f j) 2) (hs : ∀ j, Smooth (f j))
    (l : X → ℝ) (hl : MemLp l 2)
    (hd : ∀ᵐ x, ∑ j, D (k j) (f j) x = l x) :
    (∫ x, g x * (l x : ℂ)) = -∑ j, ∫ x, dg (k j) x * (f j x : ℂ) := by
  let p := fun n j x => χ n x * f j x
  let F := fun n j x => g x * (D (k j) (p n j) x : ℂ)
  have hp (n j) : ContDiff ℝ ∞ (p n j) := cut_smooth (hs j) n
  have hc (n j) : HasCompactSupport (p n j) := (χ_compact n).mul_right
  have hi (n j) : Integrable (F n j) :=
    h.mem.integrable_mul (test_deriv_memLp (hp n j) (hc n j) _)
  have prod (n j x) (hr : Regular x) :
      D (k j) (p n j) x = D (k j) (χ n) x * f j x + χ n x * D (k j) (f j) x :=
    D_mul _ ((χ_smooth n).differentiable (by simp) x)
      ((hs j x hr).differentiableAt (by simp))
  have H : Tendsto (fun n => ∫ x, ∑ j, F n j x) atTop (𝓝 (∫ x, g x * (l x : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖g x‖ * ‖l x‖ + ∑ j, (‖g x‖ * W x) * ‖f j x‖)
      (fun n => (integrable_finsetSum _ (fun j _ => hi n j)).aestronglyMeasurable)
      ((h.mem.norm.integrable_mul hl.norm).add (integrable_finsetSum _
        (fun j _ => h.weighted.integrable_mul (hf j).norm))) ?_ ?_
    · intro n
      filter_upwards [hd,regular_ae] with x hx hr
      have he : ∑ j, F n j x = g x * (↑(χ n x * l x) : ℂ) +
          ∑ j, g x * (↑(D (k j) (χ n) x * f j x) : ℂ) := by
        rw [← hx]
        simp only [F,prod n _ x hr, Complex.ofReal_add, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, Complex.ofReal_sum, add_comm]
      rw [he]
      apply (norm_add_le _ _).trans
      refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      · rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs (χ _ _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) (χ_bound n (0,0) hr).1) (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs (D _ _ _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (χ_bound n _ hr).2 (norm_nonneg _)) (norm_nonneg _)
    filter_upwards [hd,regular_ae] with x hx hr
    apply tendsto_const_nhds.congr'
    filter_upwards [χ_event hr] with n hn
    rw [← hx,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F,prod n _ x hr, hn.1, hn.2, zero_mul, zero_add, one_mul]
  apply tendsto_nhds_unique H
  refine (tendsto_finsetSum Finset.univ (fun j _ =>
    cut_limit (h.grad (k j)) (hf j))).neg.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [integral_finsetSum _ (fun j _ => hi n j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (h.weak (k j) _ (hp n j) (hc n j)).symm


def potential (x : X) : ℝ := -2 / ‖x 0‖ - 2 / ‖x 1‖ + 1 / ‖x 0 - x 1‖

def lap (d : K → X → ℝ) (x : X) := ∑ k, D k (d k) x

structure Solution (f y : X → ℝ) (d : K → X → ℝ) : Prop where
  mem : MemLp f 2
  grad : ∀ k, MemLp (d k) 2
  out : MemLp y 2
  smooth : Smooth f
  smoothGrad : ∀ k, Smooth (d k)
  deriv : ∀ k x, Regular x → D k f x = d k x
  eq : ∀ᵐ x, -(lap d x)/2 + potential x * f x = y x

variable {f y : X → ℝ} {d : K → X → ℝ}

theorem Solution.test (h : Solution f y d) :
    Test (fun x => ↑(f x)) (fun k x => ↑(d k x)) := by
  refine ⟨h.mem.ofReal,fun k => (h.grad k).ofReal,?_⟩
  intro k φ hφ hc
  have ht : Test (fun x => ↑(φ x)) (fun j x => ↑(D j φ x)) := by
    refine ⟨test_memLp hφ hc, fun j => test_deriv_memLp hφ hc _, ?_⟩
    intro j p hp hpc
    have q := smooth_weak_gradient (Complex.ofRealCLM.contDiff.comp hφ)
      (hc.comp_left (g := Complex.ofReal) rfl) hp hpc (dir j)
    simp only [Function.comp_def,Complex.ofRealCLM_apply,smooth_complex_ofReal_derivative hφ] at q
    exact q
  have hi := ht.ibp (fun _ : Unit => k) (fun _ => f) (fun _ => h.mem)
    (fun _ => h.smooth) (d k) (h.grad k)
    (regular_ae.mono fun x hx => by simp [h.deriv k x hx])
  simp only [Fintype.sum_unique] at hi
  rw [← neg_eq_iff_eq_neg]
  simpa only [D,mul_comm] using hi.symm

theorem Solution.divMem (h : Solution f y d) (P : X →L[ℝ] Space)
    (i : Fin 2) (hi : ∀ a, P (direction i a) = EuclideanSpace.single a 1) :
    MemLp (fun x => f x / ‖P x‖) 2 := by
  refine (h.test.hardy P i hi).mono
    (h.mem.aestronglyMeasurable.div₀ P.continuous.norm.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_div, Complex.norm_real, norm_norm, le_refl]

private theorem Solution.lapMem (h : Solution f y d) : MemLp (lap d) 2 := by
  have h1 := h.divMem A 0 (by intro a; simp [A,electronProjection,direction])
  have h2 := h.divMem B 1 (by intro a; simp [B,electronProjection,direction])
  have h3 := h.divMem R 0 (by intro a; simp [A,B,R,electronProjection,direction])
  refine (((((h1.add h2).const_mul (-2:ℝ)).add h3).sub h.out).const_mul (2:ℝ)).ae_eq ?_
  filter_upwards [h.eq] with x hx
  change 2 * (-2 * (f x / ‖x 0‖ + f x / ‖x 1‖) + f x / ‖x 0 - x 1‖ - y x) = _
  rw [← hx,potential]
  ring

private theorem D_add (k : K) {p q : X → ℝ} {x : X} (hp : ContDiffAt ℝ ∞ p x)
    (hq : ContDiffAt ℝ ∞ q x) : D k (fun z => p z + q z) x = D k p x + D k q x := by
  have h := (hp.differentiableAt (by simp)).hasFDerivAt
  have j := (hq.differentiableAt (by simp)).hasFDerivAt
  exact ((h.add j).hasLineDerivAt _).lineDeriv.trans
    (congrArg₂ (· + ·) (h.hasLineDerivAt _).lineDeriv.symm (j.hasLineDerivAt _).lineDeriv.symm)

theorem Solution.add {f' y' : X → ℝ} {d' : K → X → ℝ}
    (h : Solution f y d) (j : Solution f' y' d') :
    Solution (fun x => f x + f' x) (fun x => y x + y' x) (fun k x => d k x + d' k x) := by
  refine ⟨h.mem.add j.mem, fun k => (h.grad k).add (j.grad k), h.out.add j.out,
    fun x hx => (h.smooth x hx).add (j.smooth x hx),
    fun k x hx => (h.smoothGrad k x hx).add (j.smoothGrad k x hx),?_,?_⟩
  · intro k x hx
    rw [D_add _ (h.smooth x hx) (j.smooth x hx), h.deriv k x hx, j.deriv k x hx]
  filter_upwards [regular_ae,h.eq,j.eq] with x hx he hj
  have hd (k) := D_add k (h.smoothGrad k x hx) (j.smoothGrad k x hx)
  rw [← he,← hj]
  simp only [lap,hd,Finset.sum_add_distrib]
  ring


/- The three distance functions and their directional derivatives. -/
def r (x : X) := ‖x 0‖
def q (x : X) := ‖x 1‖
def u (x : X) := ‖x 0 - x 1‖
def s (x : X) := r x + q x
def t (x : X) := r x - q x

def unit (v : Space) (a : Fin 3) := v a / ‖v‖
def ds (k : K) (x : X) := unit (x k.1) k.2
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def dt (k : K) (x : X) := sign k.1 * ds k x
def du (k : K) (x : X) := sign k.1 * unit (x 0 - x 1) k.2

theorem Regular.ne {x : X} (hx : Regular x) (i : Fin 2) : x i ≠ 0 := by
  fin_cases i
  · exact hx.1
  · exact hx.2.1

private theorem unit_le (v : Space) (a : Fin 3) : |unit v a| ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,unit]
  rw [unit,abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hv)]
  exact PiLp.norm_apply_le v a

private theorem unit_smooth (P : X →L[ℝ] Space) (a : Fin 3) {x : X} (h : P x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => unit (P y) a) x := by
  have hc : ContDiff ℝ ∞ (fun y => P y a) := by fun_prop
  exact hc.contDiffAt.div (P.contDiff.contDiffAt.norm ℝ h) (norm_ne_zero_iff.mpr h)

private theorem radial_D (P : X →L[ℝ] Space) (k : K) (b : ℝ)
    (hb : P (dir k) = b • EuclideanSpace.single k.2 1) {x : X} (hx : P x ≠ 0) :
    HasLineDerivAt ℝ (fun y => ‖P y‖) (b * unit (P x) k.2) x (dir k) ∧
    D k (fun y => unit (P y) k.2) x = b * (1 - unit (P x) k.2 ^ 2) / ‖P x‖ := by
  have hv : HasDerivAt (fun z : ℝ => P (x + z • dir k)) (P (dir k)) 0 := by
    simp only [map_add,map_smul]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (P (dir k))).const_add (P x)
  have hn : HasDerivAt (fun z : ℝ => ‖P (x + z • dir k)‖) (b * unit (P x) k.2) 0 := by
    have H := hv.norm_sq.sqrt (by simp [hx])
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _), hb,
      real_inner_smul_right, EuclideanSpace.inner_single_right,one_mul,conj_trivial] at H
    convert H using 1
    unfold unit
    ring
  refine ⟨hn, ?_⟩
  have hc : HasDerivAt (fun z : ℝ => P (x + z • dir k) k.2) b 0 := by
    simp [hb]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add (P x k.2)
  have he := hc.div hn (by simp [hx])
  unfold D lineDeriv unit
  refine he.deriv.trans ?_
  simp only [zero_smul,add_zero,unit]
  have hh := norm_ne_zero_iff.mpr hx
  field_simp


theorem s_smooth : Smooth s := fun _ h =>
  (A.contDiff.contDiffAt.norm ℝ h.1).add (B.contDiff.contDiffAt.norm ℝ h.2.1)
theorem t_smooth : Smooth t := fun _ h =>
  (A.contDiff.contDiffAt.norm ℝ h.1).sub (B.contDiff.contDiffAt.norm ℝ h.2.1)
theorem u_smooth : Smooth u := fun _ h => R.contDiff.contDiffAt.norm ℝ h.2.2

theorem ds_smooth (k : K) : Smooth (ds k) := fun x h =>
  unit_smooth (electronProjection k.1) k.2 (x := x) (h.ne _)
theorem dt_smooth (k : K) : Smooth (dt k) :=
  fun x h => contDiffAt_const.mul (ds_smooth k x h)
theorem du_smooth (k : K) : Smooth (du k) :=
  fun x h => contDiffAt_const.mul (unit_smooth R k.2 (x := x) h.2.2)

private theorem drq (k : K) {x : X} (hx : Regular x) :
    D k s x = ds k x ∧ D k t x = dt k x ∧ D k u x = du k x := by
  have ha := (radial_D A k (if k.1 = 0 then 1 else 0)
    (by rcases k with ⟨i,a⟩; fin_cases i <;> simp [A,dir,electronProjection,direction])
    (x := x) hx.1).1
  have hb := (radial_D B k (if k.1 = 0 then 0 else 1)
    (by rcases k with ⟨i,a⟩; fin_cases i <;> simp [B,dir,electronProjection,direction])
    (x := x) hx.2.1).1
  refine ⟨?_,?_,(radial_D R k (sign k.1) ?_ (x := x) hx.2.2).1.lineDeriv⟩
  · have he := HasLineDerivAt.lineDeriv (f := s) (x := x) (v := dir k) (𝕜 := ℝ)
      (HasDerivAt.add ha hb)
    rw [D,he]
    rcases k with ⟨i,a⟩
    fin_cases i <;> simp [ds,A,B,electronProjection]
  · have he := HasLineDerivAt.lineDeriv (f := t) (x := x) (v := dir k) (𝕜 := ℝ)
      (HasDerivAt.sub ha hb)
    rw [D,he]
    rcases k with ⟨i,a⟩
    fin_cases i <;> simp [dt,ds,sign,A,B,electronProjection]
  · rcases k with ⟨i,a⟩
    fin_cases i <;> simp [sign,R,A,B,dir,electronProjection,direction]

private theorem sum_unit {v : Space} (h : v ≠ 0) : ∑ a, unit v a ^ 2 = 1 := by
  simp only [unit,div_pow,← Finset.sum_div,← EuclideanSpace.real_norm_sq_eq]
  exact div_self (by positivity)

private theorem radial_trace {v : Space} (h : v ≠ 0) :
    ∑ a, (1 - unit v a ^ 2) / ‖v‖ = 2 / ‖v‖ := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib,sum_unit h]
  norm_num

private theorem D_scale (k : K) (c : ℝ) {p : X → ℝ} {x : X}
    (hp : ContDiffAt ℝ ∞ p x) : D k (fun y => c*p y) x = c*D k p x := by
  rw [D_mul k (differentiableAt_const _) (hp.differentiableAt (by simp)),
    D_const k (EventuallyEq.refl _ _), zero_mul, zero_add]

private theorem traces {x : X} (hx : Regular x) :
    lap ds x = 2 / r x + 2 / q x ∧ lap dt x = 2 / r x - 2 / q x ∧
    lap du x = 4 / u x := by
  have h (k : K) : D k (ds k) x = (1-unit (x k.1) k.2 ^ 2) / ‖x k.1‖ := by
    have he := (radial_D (electronProjection k.1) k 1
      (by simp [dir,direction,electronProjection]) (x := x) (hx.ne _)).2
    rw [one_mul] at he
    exact he
  have ht (k : K) : D k (dt k) x = sign k.1 * ((1-unit (x k.1) k.2 ^ 2) / ‖x k.1‖) := by
    unfold dt
    rw [D_scale k _ (ds_smooth k x hx),h]
  have hu (k : K) : D k (du k) x = (1-unit (x 0 - x 1) k.2 ^ 2) / ‖x 0 - x 1‖ := by
    change D k (fun y => sign k.1 * unit (R y) k.2) x = (1-unit (R x) k.2 ^ 2) / ‖R x‖
    rw [D_scale k _ (unit_smooth R _ hx.2.2),
      (radial_D R k (sign k.1) (by rcases k with ⟨i,a⟩; fin_cases i <;>
        simp [sign,R,A,B,dir,electronProjection,direction]) (x := x) hx.2.2).2]
    unfold sign
    split <;> ring
  simp only [lap,h,ht,hu,Fintype.sum_prod_type,Fin.sum_univ_two]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  rw [radial_trace hx.1,radial_trace hx.2.1,radial_trace hx.2.2]
  norm_num [sign,r,q,u]
  constructor <;> ring


def dot (a b : K → X → ℝ) (x : X) := ∑ k, a k x * b k x

private theorem cosine (v w : Space) :
    ∑ a, unit v a * unit w a =
      (‖v‖^2 + ‖w‖^2 - ‖v-w‖^2) / (2*‖v‖*‖w‖) := by
  simp only [unit,div_mul_div_comm,← Finset.sum_div]
  have he : ‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v-w‖ ^ 2 = 2 * ∑ a, v a * w a := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he, mul_assoc 2 ‖v‖,mul_div_mul_left _ _ (by norm_num)]

theorem Regular.pos {x : X} (hx : Regular x) : 0 < r x ∧ 0 < q x ∧ 0 < u x :=
  ⟨norm_pos_iff.mpr hx.1,norm_pos_iff.mpr hx.2.1,norm_pos_iff.mpr hx.2.2⟩

theorem weight_eq (x : X) : weight (s x) (t x) (u x) = 4 * r x * q x * u x := by
  unfold weight s t
  ring

private theorem metric {x : X} (hx : Regular x) :
    dot ds ds x = 2 ∧ dot dt dt x = 2 ∧ dot du du x = 2 ∧ dot ds dt x = 0 ∧
    dot ds du x = 2 * s x * (u x ^ 2 - t x ^ 2) / weight (s x) (t x) (u x) ∧
    dot dt du x = 2 * t x * (s x ^ 2 - u x ^ 2) / weight (s x) (t x) (u x) := by
  have h1 := cosine (x 0) (x 0 - x 1)
  rw [sub_sub_cancel] at h1
  have h2' : ∑ a, unit (x 1) a * unit (x 0 - x 1) a =
      -(‖x 1‖^2 + ‖x 0 - x 1‖^2 - ‖x 0‖^2) / (2*‖x 1‖*‖x 0 - x 1‖) := by
    have hh := cosine (x 1) (x 1 - x 0)
    rw [sub_sub_cancel,norm_sub_rev (x 1)] at hh
    have he (a) : unit (x 1 - x 0) a = -unit (x 0 - x 1) a := by
      simp only [unit, norm_sub_rev (x 1), PiLp.sub_apply]
      ring
    simp only [he,mul_neg,Finset.sum_neg_distrib] at hh
    exact (neg_eq_iff_eq_neg.mp hh).trans (neg_div _ _).symm
  simp only [dot,ds,dt,du,Fintype.sum_prod_type,Fin.sum_univ_two,
    sign, ↓reduceIte, show (1:Fin 2) ≠ 0 by decide,one_mul,neg_mul, mul_neg, neg_neg,
    ← sq,neg_sq,Finset.sum_neg_distrib,sum_unit hx.1,sum_unit hx.2.1,sum_unit hx.2.2,h1,h2',weight_eq]
  obtain ⟨hr,hq,hu⟩ := hx.pos
  unfold s t
  unfold r at hr ⊢
  unfold q at hq ⊢
  unfold u at hu ⊢
  norm_num
  constructor <;> field_simp <;> ring


/-- Scalar fields with the classical gradient specified off the three collisions. -/
structure Field where
  val : X → ℝ
  grad : K → X → ℝ
  sm : Smooth val
  sg : ∀ k, Smooth (grad k)
  diff : ∀ k x, Regular x → D k val x = grad k x

def S : Field := ⟨s,ds,s_smooth,ds_smooth,fun k _ h => (drq k h).1⟩
def T : Field := ⟨t,dt,t_smooth,dt_smooth,fun k _ h => (drq k h).2.1⟩
def U12 : Field := ⟨u,du,u_smooth,du_smooth,fun k _ h => (drq k h).2.2⟩

def Field.mul (a b : Field) : Field where
  val x := a.val x * b.val x
  grad k x := a.grad k x * b.val x + a.val x * b.grad k x
  sm x hx := (a.sm x hx).mul (b.sm x hx)
  sg k x hx := ((a.sg k x hx).mul (b.sm x hx)).add ((a.sm x hx).mul (b.sg k x hx))
  diff k x hx := by
    rw [D_mul k ((a.sm x hx).differentiableAt (by simp))
      ((b.sm x hx).differentiableAt (by simp)),a.diff k x hx,b.diff k x hx]

theorem lap_mul (a b : Field) {x : X} (hx : Regular x) :
    lap (a.mul b).grad x = lap a.grad x * b.val x + a.val x * lap b.grad x +
      2 * dot a.grad b.grad x := by
  simp only [lap,dot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change D k (fun y => a.grad k y * b.val y + a.val y * b.grad k y) x = _
  rw [D_add k ((a.sg k x hx).mul (b.sm x hx)) ((a.sm x hx).mul (b.sg k x hx)),
    D_mul k ((a.sg k x hx).differentiableAt (by simp)) ((b.sm x hx).differentiableAt (by simp)),
    D_mul k ((a.sm x hx).differentiableAt (by simp)) ((b.sg k x hx).differentiableAt (by simp)),
    a.diff k x hx,b.diff k x hx]
  ring

theorem dot_mul (a b c : Field) (x : X) :
    dot (a.mul b).grad c.grad x = dot a.grad c.grad x * b.val x +
      a.val x * dot b.grad c.grad x := by
  simp only [dot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Field.mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

structure Profile where
  n : ℕ
  e : ℝ
  c : ℝ

def Profile.v (a : Profile) (z : ℝ) := a.c * radialPrimitive a.n a.e z
def Profile.w (a : Profile) (z : ℝ) := a.c * radialSlope a.n a.e z
def Profile.dd (a : Profile) (z : ℝ) :=
  a.c * (a.n * radialSlope (a.n-1) a.e z - a.e * radialSlope a.n a.e z)

private theorem chain (k : K) {a : X → ℝ} {x : X} {p : ℝ → ℝ} {p' : ℝ}
    (ha : ContDiffAt ℝ ∞ a x) (hp : HasDerivAt p p' (a x)) :
    D k (fun y => p (a y)) x = p' * D k a x := by
  have h := (ha.differentiableAt (by simp)).hasFDerivAt
  have j := hp.comp_hasFDerivAt x h
  change lineDeriv ℝ (p ∘ a) x (dir k) = _
  rw [(j.hasLineDerivAt _).lineDeriv,D,(h.hasLineDerivAt _).lineDeriv]
  simp [smul_eq_mul]

theorem Profile.smooth_v (a : Profile) : ContDiff ℝ ∞ a.v := by
  unfold Profile.v radialPrimitive
  fun_prop

theorem Profile.smooth_w (a : Profile) : ContDiff ℝ ∞ a.w := by
  unfold Profile.w radialSlope radialPrimitive
  fun_prop

def Field.eval (a : Field) (p : Profile) : Field where
  val x := p.v (a.val x)
  grad k x := p.w (a.val x) * a.grad k x
  sm x hx := p.smooth_v.contDiffAt.comp x (a.sm x hx)
  sg k x hx := (p.smooth_w.contDiffAt.comp x (a.sm x hx)).mul (a.sg k x hx)
  diff k x hx := by
    have hv : HasDerivAt p.v (p.w (a.val x)) (a.val x) :=
      (radialPrimitive_deriv p.n p.e _).const_mul p.c
    rw [chain k (a.sm x hx) hv,a.diff k x hx]

theorem lap_eval (a : Field) (p : Profile) {x : X} (hx : Regular x) :
    lap (a.eval p).grad x = p.dd (a.val x) * dot a.grad a.grad x +
      p.w (a.val x) * lap a.grad x := by
  have hw : HasDerivAt p.w (p.dd (a.val x)) (a.val x) :=
    (((radialPrimitive_deriv (p.n-1) p.e _).const_mul (p.n:ℝ)).sub
      ((radialPrimitive_deriv p.n p.e _).const_mul p.e)).const_mul p.c
  simp only [lap,dot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change D k (fun y => p.w (a.val y) * a.grad k y) x = _
  have h : DifferentiableAt ℝ (fun y => p.w (a.val y)) x :=
    (p.smooth_w.contDiffAt.comp x (a.sm x hx)).differentiableAt (by simp)
  rw [D_mul k h ((a.sg k x hx).differentiableAt (by simp)),chain k (a.sm x hx) hw,
    a.diff k x hx]
  ring

theorem dot_eval (a b : Field) (p z : Profile) (x : X) :
    dot (a.eval p).grad (b.eval z).grad x =
      p.w (a.val x) * z.w (b.val x) * dot a.grad b.grad x := by
  simp only [dot,Finset.mul_sum,Field.eval]
  exact Finset.sum_congr rfl fun _ _ => by ring

def Term.sp (w : Term) : Profile := ⟨w.i, w.a / 100, w.c⟩
def Term.tp (w : Term) : Profile := ⟨2*w.j,0,1⟩
def Term.up (w : Term) : Profile := ⟨w.k,0,1⟩
def Term.field (w : Term) := ((S.eval w.sp).mul (T.eval w.tp)).mul (U12.eval w.up)
def Term.rhs (w : Term) (x : X) := polynomial w.image w.a (stu (pt x))

theorem field_value (w : Term) (x : X) : w.field.val x = w.value (stu (pt x)) := by
  simp only [Term.field, Field.mul, Field.eval, S,T,U12, Profile.v, Term.sp,Term.tp,
    Term.up, radialPrimitive, Term.value,stu,pt,s,t,u,r,q,neg_zero,zero_mul,Real.exp_zero,neg_div]
  ring


def cleared (a b c : Profile) (S T U : ℝ) :=
  -(weight S T U) * (a.dd S * b.v T * c.v U + a.v S * b.dd T * c.v U +
      a.v S * b.v T * c.dd U)
    - 4*S*U * a.w S * b.v T * c.v U + 4*T*U * a.v S * b.w T * c.v U
    - 2*(S^2-T^2) * a.v S * b.v T * c.w U
    - 2*S*(U^2-T^2) * a.w S * b.v T * c.w U
    - 2*T*(S^2-U^2) * a.v S * b.w T * c.w U
    + (S^2-T^2-8*S*U) * a.v S * b.v T * c.v U

private theorem clear_scalar (a b c : Profile) (S T U r q : ℝ)
    (hr : 0 < r) (hq : 0 < q) (hu : 0 < U) (hs : S = r + q) (ht : T = r - q) :
    let w := weight S T U
    let L := ((a.dd S*2 + a.w S*(2/r+2/q))*b.v T +
      a.v S*(b.dd T*2 + b.w T*(2/r-2/q)) + 2*(a.w S*b.w T*0))*c.v U +
      a.v S*b.v T*(c.dd U*2 + c.w U*(4/U)) +
      2*(a.w S*c.w U*(2*S*(U^2-T^2)/w)*b.v T +
        a.v S*(b.w T*c.w U*(2*T*(S^2-U^2)/w)))
    w * (-L/2 + (-2/r-2/q+1/U)*(a.v S*b.v T*c.v U)) = cleared a b c S T U := by
  have hw : weight S T U = 4*r*q*U := by rw [hs,ht,weight];ring
  dsimp only
  unfold cleared
  rw [hw]
  field_simp
  rw [hs,ht]
  ring

theorem action_clear (w : Term) {x : X} (hx : Regular x) :
    weight (s x) (t x) (u x) * (-(lap w.field.grad x)/2 + potential x*w.field.val x) =
      cleared w.sp w.tp w.up (s x) (t x) (u x) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := metric hx
  obtain ⟨l1,l2,l3⟩ := traces hx
  unfold Term.field
  rw [lap_mul _ _ hx,lap_mul _ _ hx, dot_mul, lap_eval _ _ hx, lap_eval _ _ hx,
    lap_eval _ _ hx, dot_eval, dot_eval, dot_eval]
  simp only [Field.mul,Field.eval,S,T,U12,h1,h2,h3,h4,h5,h6,l1,l2,l3]
  exact clear_scalar w.sp w.tp w.up (s x) (t x) (u x) (r x) (q x)
    hx.pos.1 hx.pos.2.1 hx.pos.2.2 rfl rfl

private def p1 (i : ℕ) (z : ℝ) : ℝ := i * z^(i-1)
private def p2 (i : ℕ) (z : ℝ) : ℝ := i * ((i:ℝ)-1) * z^(i-2)
private theorem p1_mul (i : ℕ) (z : ℝ) : z*p1 i z = i*z^i := by
  cases i <;> simp [p1,pow_succ]
  ring
private theorem p2_mul (i : ℕ) (z : ℝ) : z*p2 i z = (i-1:ℝ)*p1 i z := by
  cases i with
  | zero => simp [p1,p2]
  | succ i =>
    cases i <;> simp [p1,p2,pow_succ]
    ring
private theorem p2_sq (i : ℕ) (z : ℝ) : z^2*p2 i z = i*((i:ℝ)-1)*z^i := by
  rw [sq,mul_assoc,p2_mul,mul_left_comm,p1_mul]
  ring
private theorem p2_even (j : ℕ) (z : ℝ) :
    p2 (2*j) z = (2*j:ℝ)*(2*j-1) * z^(2*(j-1)) := by
  unfold p2
  rw [Nat.mul_sub, mul_one]
  push_cast
  rfl

private theorem slope_eq (n : ℕ) (a z : ℝ) :
    radialSlope n a z = (p1 n z - a*z^n)*Real.exp (-a*z) := by
  unfold radialSlope radialPrimitive p1
  ring
private theorem dd_eq (n : ℕ) (a z : ℝ) :
    n * radialSlope (n-1) a z - a * radialSlope n a z =
    (p2 n z - 2*a*p1 n z + a^2*z^n)*Real.exp (-a*z) := by
  have he : (n:ℝ)*p1 (n-1) z = p2 n z := by
    cases n <;> simp [p1,p2]
    ring
  simp only [slope_eq]
  rw [← he]
  unfold p1
  ring

private def coeffSum (S T U i m k a X Y Z X1 X2 Y2 Z1 : ℝ) :=
  -a^2 * (S^2-T^2)*U*X*Y*Z + (2*a*(i+2+k)-8)*S*U*X*Y*Z
  - 2*a*T^2*U*X1*Y*Z + (m-i)*(m+i+3+2*k)*U*X*Y*Z
  + T^2*U*X2*Y*Z - S^2*U*X*Y2*Z
  - S^2*(k+1+2*m)*X*Y*Z1 + T^2*(k+1+2*i)*X*Y*Z1
  - 2*a*S*T^2*X*Y*Z1 + (S^2-T^2)*X*Y*Z

private theorem reduce_terms (S T U i m k a X Y Z X1 X2 Y1 Y2 Z1 Z2 : ℝ)
    (h1 : S * X1 = i*X) (h2 : S^2 * X2 = i*(i-1)*X)
    (h3 : T * Y1 = m*Y) (h4 : T^2 * Y2 = m*(m-1)*Y)
    (h5 : U * Z1 = k*Z) (h6 : U * Z2 = (k-1)*Z1) :
    -(weight S T U) * ((X2-2*a*X1+a^2*X)*Y*Z + X*Y2*Z + X*Y*Z2)
      - 4*S*U*(X1-a*X)*Y*Z + 4*T*U*X*Y1*Z - 2*(S^2-T^2)*X*Y*Z1
      - 2*S*(U^2-T^2)*(X1-a*X)*Y*Z1 - 2*T*(S^2-U^2)*X*Y1*Z1
      + (S^2-T^2-8*S*U)*X*Y*Z =
    coeffSum S T U i m k a X Y Z X1 X2 Y2 Z1 := by
  unfold coeffSum weight
  linear_combination
    (2*a*S*U*Y*Z - 4*U*Y*Z - 2*(U^2-T^2)*Y*Z1)*h1 -
    (U*Y*Z)*h2 + (4*U*X*Z - 2*(S^2-U^2)*X*Z1)*h3 +
    (U*X*Z)*h4 + ((-2*i+2*a*S+2*m)*U*X*Y)*h5 + ((T^2-S^2)*X*Y)*h6


private def collected (w : Term) (S T U : ℝ) :=
  (w.c:ℝ) * Real.exp (-(w.a:ℝ)/100*S) *
    coeffSum S T U w.i (2*w.j) w.k (w.a/100) (S^w.i) (T^(2*w.j)) (U^w.k)
      (p1 w.i S) (p2 w.i S) (p2 (2*w.j) T) (p1 w.k U)

private theorem clear_collected (w : Term) (S T U : ℝ) :
    cleared w.sp w.tp w.up S T U = collected w S T U := by
  have h := reduce_terms S T U w.i ↑(2*w.j:ℕ) w.k (w.a/100) _ _ _ _ _ _ _ _ _
    (p1_mul w.i S) (p2_sq w.i S) (p1_mul (2*w.j) T) (p2_sq (2*w.j) T)
    (p1_mul w.k U) (p2_mul w.k U)
  push_cast at h
  unfold collected
  rw [← h]
  simp only [cleared,Term.sp,Term.tp,Term.up,Profile.dd,Profile.v,Profile.w,dd_eq]
  simp only [slope_eq,radialPrimitive,neg_zero,zero_mul,Real.exp_zero,neg_div]
  ring

private theorem ignore_zero (l : List Mono) (a : ℕ) (p : Triple) :
    polynomial (l.filter (fun m => m.c != 0)) a p = polynomial l a p := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    unfold polynomial at *
    by_cases hm : m.c = 0
    · have hz : m.value a p = 0 := by simp [Mono.value,hm]
      simp [hm,ih,hz]
    simp [hm,ih]

set_option maxHeartbeats 3500000 in
private theorem collected_eq (w : Term) (S T U : ℝ) (h : weight S T U ≠ 0) :
    weight S T U * polynomial w.image w.a (S,T,U) = collected w S T U := by
  have he (m : Mono) :
      weight S T U * m.value w.a (S,T,U) =
        (m.c:ℝ)/10000 * (S^m.i*T^(2*m.j)*U^m.k) * Real.exp (-(w.a:ℝ)/100*S) :=
    mul_div_cancel₀ _ h
  unfold Term.image
  dsimp only
  rw [ignore_zero]
  simp only [polynomial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    mul_add (weight S T U),he,add_zero,collected,coeffSum,p1,p2_even,
    show 2*(w.j+1) = 2*w.j+2 by omega,pow_add,pow_one]
  unfold p2
  push_cast
  ring

theorem Term.action (w : Term) {x : X} (hx : Regular x) :
    -(lap w.field.grad x)/2 + potential x * w.field.val x = w.rhs x := by
  have hp : 0 < weight (s x) (t x) (u x) := by
    obtain ⟨h1,h2,h3⟩ := hx.pos
    rw [weight_eq]
    positivity
  apply mul_left_cancel₀ hp.ne'
  rw [action_clear w hx,clear_collected]
  exact (collected_eq w _ _ _ hp.ne').symm


private theorem Smooth.aesm (h : Smooth f) : AEStronglyMeasurable f volume := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (cut_smooth h n).continuous.aestronglyMeasurable)
  filter_upwards [regular_ae] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [χ_event hx] with n hn
  simp only [hn.1,one_mul]

private def Slow (p : X → ℝ) := ∀ a : ℝ, 0 < a →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |p x| ≤ M * Real.exp (a * s x)

private theorem Slow.bounded {p : X → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, |p x| ≤ b) :
    Slow p := by
  intro a ha
  refine ⟨b,hb,fun x => (h x).trans ?_⟩
  exact le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (mul_nonneg ha.le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))))

private theorem Slow.const (c : ℝ) : Slow (fun _ => c) := Slow.bounded (abs_nonneg _) fun _ => le_rfl

private theorem Slow.linear {p : X → ℝ} (h : ∀ x, |p x| ≤ s x) : Slow p := by
  intro a ha
  refine ⟨a⁻¹,by positivity,fun x => (h x).trans ?_⟩
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (a*s x)]

private theorem Slow.add {p q : X → ℝ} (h : Slow p) (j : Slow q) :
    Slow (fun x => p x + q x) := by
  intro a ha
  obtain ⟨b,hb,u⟩ := h a ha
  obtain ⟨c,hc,v⟩ := j a ha
  exact ⟨b+c,by positivity,fun x => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (u x) (v x))⟩

private theorem Slow.mul {p q : X → ℝ} (h : Slow p) (j : Slow q) :
    Slow (fun x => p x * q x) := by
  intro a ha
  obtain ⟨b,hb,u⟩ := h (a/2) (half_pos ha)
  obtain ⟨c,hc,v⟩ := j (a/2) (half_pos ha)
  refine ⟨b*c,by positivity,fun x => ?_⟩
  rw [abs_mul,show a*s x = a/2*s x + a/2*s x by ring,Real.exp_add,mul_mul_mul_comm]
  exact mul_le_mul (u x) (v x) (abs_nonneg _) (by positivity)

private theorem Slow.pow {p : X → ℝ} (h : Slow p) (n : ℕ) : Slow (fun x => p x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Slow.const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

private theorem Slow.diff {p : X → ℝ} (h : Slow p) (n : ℕ) : Slow (fun x => p1 n (p x)) :=
  (Slow.const _).mul (h.pow _)

private theorem Slow.decay {p : X → ℝ} (h : Slow p) {a : ℝ} (ha : 0 < a)
    (sm : Smooth f) (he : ∀ x, f x = p x * Real.exp (-a * s x)) : MemLp f 2 := by
  obtain ⟨M,hM,hp⟩ := h (a/2) (half_pos ha)
  have ht := slater_memLp 0 (half_pos ha)
  refine (((memLp_tensor ht ht).comp_measurePreserving pt_mp).norm.const_mul M).mono sm.aesm ?_
  filter_upwards with x
  simp only [he,norm_mul,Real.norm_eq_abs (p _),Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg hM,Function.comp_apply,pt,slaterOrbital,radialPrimitive,
    pow_zero,one_mul,Complex.norm_real]
  apply (mul_le_mul_of_nonneg_right (hp x) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add,← Real.exp_add]
  unfold s r q
  congr 2
  ring

private theorem slow_s : Slow s := Slow.linear fun x => (abs_of_nonneg
  (show 0 ≤ s x from add_nonneg (norm_nonneg _) (norm_nonneg _))).le
private theorem slow_t : Slow t := Slow.linear fun x =>
  (abs_sub _ _).trans (by simp [s,r,q])
private theorem slow_u : Slow u := Slow.linear fun x => by
  rw [u,abs_norm]
  exact norm_sub_le _ _

private theorem slow_ds (k : K) : Slow (ds k) :=
  Slow.bounded zero_le_one fun _ => unit_le _ _
private theorem slow_dt (k : K) : Slow (dt k) := (Slow.const _).mul (slow_ds k)
private theorem slow_du (k : K) : Slow (du k) := (Slow.const _).mul
  (Slow.bounded (p := fun x => unit (x 0-x 1) k.2) zero_le_one fun _ => unit_le _ _)

theorem Term.mem (w : Term) (ha : 0 < w.a) : MemLp w.field.val 2 := by
  have hp := ((Slow.const (w.c:ℝ)).mul ((slow_s.pow w.i).mul
    (slow_t.pow (2*w.j)))).mul (slow_u.pow w.k)
  refine hp.decay (a := (w.a:ℝ)/100) (by positivity) w.field.sm (fun x => ?_)
  rw [field_value,Term.value]
  change _ * Real.exp (-(w.a:ℝ)/100 * s x) = _
  simp only [stu,pt,s,t,r,q,u,neg_div]
  ring

theorem Term.grad_mem (w : Term) (ha : 0 < w.a) (k : K) : MemLp (w.field.grad k) 2 := by
  let a := (w.a:ℝ)/100
  have h := slow_s.pow w.i
  have j := slow_t.pow (2*w.j)
  have l := slow_u.pow w.k
  have g1 := ((slow_s.diff w.i).add ((Slow.const (-a)).mul h)).mul (slow_ds k)
  have g2 := (slow_t.diff (2*w.j)).mul (slow_dt k)
  have g3 := (slow_u.diff w.k).mul (slow_du k)
  have hp := (Slow.const (w.c:ℝ)).mul ((((g1.mul j).add (h.mul g2)).mul l).add
    ((h.mul j).mul g3))
  refine hp.decay (a := a) (by unfold a; positivity) (w.field.sg k) (fun x => ?_)
  simp only [Term.field,Field.mul,Field.eval,S,T,U12,Term.sp,Term.tp,Term.up,
    Profile.v,Profile.w,radialPrimitive,slope_eq,neg_zero,zero_mul,Real.exp_zero,a]
  ring


theorem Term.solution (w : Term) (hw : w ∈ trial) :
    Solution w.field.val w.rhs w.field.grad := by
  have ha : 0 < w.a := by
    have H : trial.all (fun v => 0 < v.a) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp H w hw)
  refine ⟨w.mem ha,w.grad_mem ha,?_,w.field.sm,w.field.sg,w.field.diff,regular_ae.mono
    (fun _ hx => w.action hx)⟩
  have hm : Measurable (polynomial w.image w.a) := by
    generalize w.image = l
    unfold polynomial
    induction l with
    | nil => simp [measurable_const]
    | cons m l ih =>
      have h : Measurable (m.value w.a) := by unfold Mono.value weight; fun_prop
      simp only [List.map_cons, List.sum_cons]
      exact h.add ih
  have h := (matrix_element _ _ (.inr rfl) (.inr rfl) w hw w hw).1
  have hv : MemLp (fun p => polynomial w.image w.a (stu p)) 2 := by
    apply (memLp_two_iff_integrable_sq
      (hm.comp (show Measurable stu by unfold stu; fun_prop)).aestronglyMeasurable).mpr
    simpa only [sq,Function.comp_apply] using h
  exact hv.comp_measurePreserving pt_mp

def Symm (f : X → ℝ) := ∀ x, f (x ∘ heSpinSwap) = f x

theorem Term.symmetric (w : Term) : Symm w.field.val := by
  intro x
  rw [field_value,field_value]
  simp only [Term.value,pt,stu,Function.comp_apply,heSpinSwap,Equiv.swap_apply_left,
    Equiv.swap_apply_right,add_comm ‖x 1‖,norm_sub_rev (x 1),pow_mul]
  rw [← neg_sub (‖x 0‖),neg_sq]

theorem poly_symmetric (l : List Mono) (a : ℕ) :
    Symm (fun x => polynomial l a (stu (pt x))) := by
  intro x
  unfold polynomial
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Mono.value,weight,pt,stu,Function.comp_apply,heSpinSwap,Equiv.swap_apply_left,
    Equiv.swap_apply_right,add_comm ‖x 1‖,norm_sub_rev (x 1),pow_mul]
  rw [← neg_sub (‖x 0‖),neg_sq]

def valueSum (l : List Term) (x : X) := (l.map fun w => w.field.val x).sum
def gradSum (l : List Term) (k : K) (x : X) := (l.map fun w => w.field.grad k x).sum
def imageSum (l : List Term) (x : X) := (l.map fun w => w.rhs x).sum

theorem list_solution (l : List Term) (hl : ∀ w ∈ l, w ∈ trial) :
    Solution (valueSum l) (imageSum l) (gradSum l) := by
  induction l with
  | nil =>
    change Solution (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    refine ⟨MemLp.zero',fun _ => MemLp.zero',MemLp.zero',fun _ _ => contDiffAt_const,
      fun _ _ _ => contDiffAt_const,fun k _ _ => D_const k (EventuallyEq.refl _ _),?_⟩
    filter_upwards with x
    have he (k : K) : D k (fun _ => 0) x = 0 := D_const k (EventuallyEq.refl _ _)
    simp [lap,he]
  | cons w l ih =>
    exact (w.solution (hl _ List.mem_cons_self)).add
      (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)))

theorem trial_solution : Solution (valueSum trial) (imageSum trial) (gradSum trial) :=
  list_solution trial (fun _ h => h)

theorem valueSum_eq : valueSum trial =ᵐ[volume] fun x => tau (pt x) := by
  filter_upwards [pt_mp.quasiMeasurePreserving.ae tau_eq] with x hx
  simpa only [valueSum,field_value] using hx.symm

theorem valueSum_symm : Symm (valueSum trial) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => w.symmetric x))

theorem imageSum_symm : Symm (imageSum trial) := fun x =>
  congrArg List.sum (List.map_congr_left (fun w _ => poly_symmetric w.image w.a x))

theorem imageSum_eq (x : X) : imageSum trial x = image (pt x) := rfl


/- Spin singlet embedding into the sector L² space and the weak graph. -/
def asLp {p : X → ℝ} (h : MemLp p 2) : L :=
  (h.ofReal (K := ℂ)).toLp _

theorem asLp_ae {p : X → ℝ} (h : MemLp p 2) :
    (asLp h : X → ℂ) =ᵐ[volume] fun x => ↑(p x) := (h.ofReal (K := ℂ)).coeFn_toLp

theorem component_ae {p : X → ℝ} (h : MemLp p 2) (z : ℂ) :
    (fun x => (z • asLp h) x) =ᵐ[volume] fun x => z * (p x : ℂ) := by
  filter_upwards [Lp.coeFn_smul z (asLp h),asLp_ae h] with x hx hy
  exact hx.trans (congrArg (z * ·) hy)

def singlet {p : X → ℝ} (h : MemLp p 2) (hs : Symm p) : fermionSpace 2 := by
  let F : SectorHilbert 2 := WithLp.toLp 2 fun i => heSingletSpin i • asLp h
  refine ⟨F,(mem_fermionSpace_ae F).mpr ?_⟩
  intro π i
  filter_upwards [(permuteConfiguration_preserving π).quasiMeasurePreserving.ae
    (component_ae h (heSingletSpin (i ∘ π))),component_ae h (heSingletSpin i)] with x hx hy
  rw [permuteConfiguration_apply] at hx
  change (heSingletSpin (i ∘ π) • asLp h) (x ∘ π) = _ * (heSingletSpin i • asLp h) x
  rw [hx,hy]
  rcases he_two_perms π with rfl | rfl
  · simp
  rw [heSingletSpin_swap,hs]
  simp [heSpinSwap,Equiv.Perm.sign_swap (show (0:Fin 2) ≠ 1 by decide)]

theorem singlet_ae {p : X → ℝ} (h : MemLp p 2) (hs : Symm p) (i : Spins 2) :
    (fun x => (singlet h hs).val i x) =ᵐ[volume] fun x => heSingletSpin i * (p x : ℂ) :=
  component_ae h _

def Solution.spatial (h : Solution f y d) : U :=
  let v : WeakGraphAmbient X K := WithLp.toLp 2 fun k => match k with
    | none => asLp h.mem
    | some j => asLp (h.grad j)
  ⟨v,(mem_weakGraph _ _).mpr fun j => (h.test.weak j).congr_ae
    (asLp_ae h.mem).symm (asLp_ae (h.grad j)).symm⟩

def Solution.graph (h : Solution f y d) (hs : Symm f) : fermionGraph 2 :=
  ⟨WithLp.toLp 2 (fun i => heSingletSpin i • h.spatial), (singlet h.mem hs).property⟩

theorem Solution.graph_value (h : Solution f y d) (hs : Symm f) :
    fermionGraphValue 2 (h.graph hs) = singlet h.mem hs := rfl

theorem Solution.grad_ae (h : Solution f y d) (hs : Symm f) (i : Spins 2) (k : K) :
    (graphComponent i (some k) (h.graph hs) : X → ℂ) =ᵐ[volume]
      fun x => heSingletSpin i * (d k x : ℂ) := component_ae (h.grad k) _

private def pairInt (g : X → ℂ) (f : X → ℝ) := ∫ x, g x * (f x : ℂ)
private def quotient (f a : X → ℝ) (x : X) := f x / a x

private theorem Solution.pairing (h : Solution f y d) (ht : Test g dg) :
    (1/2:ℂ) * (∑ k, pairInt (dg k) (d k)) -
      2 * (pairInt g (quotient f r) + pairInt g (quotient f q)) + pairInt g (quotient f u) =
      pairInt g y := by
  have hi : pairInt g (lap d) = -∑ k, pairInt (dg k) (d k) :=
    ht.ibp id d h.grad h.smoothGrad (lap d) h.lapMem (Eventually.of_forall fun _ => rfl)
  have h1 : MemLp (quotient f r) 2 :=
    h.divMem A 0 (by intro a; simp [A,electronProjection,direction])
  have h2 : MemLp (quotient f q) 2 :=
    h.divMem B 1 (by intro a; simp [B,electronProjection,direction])
  have h3 : MemLp (quotient f u) 2 :=
    h.divMem R 0 (by intro a; simp [A,B,R,electronProjection,direction])
  have integ (p : X → ℝ) (hp : MemLp p 2) : Integrable (fun x => g x * (p x : ℂ)) :=
    ht.mem.integrable_mul hp.ofReal
  have i1 := integ _ h1
  have i2 := integ _ h2
  have i3 := integ _ h3
  have il := integ _ h.lapMem
  rw [show ∑ k, pairInt (dg k) (d k) = -pairInt g (lap d) by rw [hi,neg_neg]]
  unfold pairInt
  have ineg : Integrable (fun x => (1/2:ℂ) * -(g x * (lap d x : ℂ))) :=
    il.neg.const_mul _
  have inuc : Integrable (fun x => (2:ℂ) * (g x * (quotient f r x : ℂ) +
      g x * (quotient f q x : ℂ))) := (i1.add i2).const_mul _
  have ik : Integrable (fun x => (1/2:ℂ) * -(g x * (lap d x : ℂ)) -
      2 * (g x * (quotient f r x : ℂ) + g x * (quotient f q x : ℂ))) :=
    ineg.sub inuc
  rw [← integral_neg,← integral_const_mul,← integral_add i1 i2,← integral_const_mul,
    ← integral_sub ineg inuc,← integral_add ik i3]
  apply integral_congr_ae
  filter_upwards [h.eq] with x hx
  rw [← hx]
  simp only [quotient,r,q,u,potential]
  push_cast
  ring

private theorem slot_inner {F G : L} {p : X → ℝ} {z : ℂ}
    (h : (F : X → ℂ) =ᵐ[volume] fun x => z * (p x : ℂ)) :
    ⟪F,G⟫_ℂ = conj z * pairInt G p := by
  rw [L2.inner_def,pairInt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [RCLike.inner_apply,hx,map_mul,Complex.conj_ofReal]
  ring

private theorem root_inner {F G V : L} {p a : X → ℝ} {z : ℂ}
    (ha : ∀ x, 0 ≤ a x)
    (h : (F : X → ℂ) =ᵐ[volume] fun x => z * (p x : ℂ) / (Real.sqrt (a x) : ℂ))
    (j : (G : X → ℂ) =ᵐ[volume] fun x => V x / (Real.sqrt (a x) : ℂ)) :
    ⟪F,G⟫_ℂ = conj z * pairInt V (quotient p a) := by
  rw [L2.inner_def,pairInt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h,j] with x hx hy
  simp only [RCLike.inner_apply,hx,hy,map_div₀,map_mul,Complex.conj_ofReal,quotient,
    Complex.ofReal_div,div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (ha x)]
  ring


private def slotForm (F G : fermionGraph 2) (i : Spins 2) : ℂ :=
  1/2 * (∑ k : K, ⟪graphComponent i (some k) F, graphComponent i (some k) G⟫_ℂ) -
    2 * (∑ j, ⟪graphNuclear i j F, graphNuclear i j G⟫_ℂ) +
      ⟪graphPair i 0 1 (by decide) F, graphPair i 0 1 (by decide) G⟫_ℂ

private theorem slots (F G : fermionGraph 2) :
    ⟪F,coulombFormOperator 2 2 G⟫_ℂ = ∑ i, slotForm F G i := by
  unfold coulombFormOperator slotForm
  simp only [add_apply,sub_apply,smul_apply,sum_apply,inner_add_right,inner_sub_right,
    inner_smul_right,inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    Complex.ofReal_ofNat,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceDIte,
    show (0 : Fin 2) < 1 by decide, show ¬(1 : Fin 2) < 0 by decide,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    zero_apply, inner_zero_right, add_zero, zero_add]

attribute [local irreducible] graphComponent graphNuclear graphPair fermionGraphValue
  coulombFormOperator graphFormVector formEnergy

private theorem graph_test (F : fermionGraph 2) (i : Spins 2) :
    Test (graphComponent i none F) (fun k => graphComponent i (some k) F) := by
  refine ⟨Lp.memLp _,fun _ => Lp.memLp _,?_⟩
  intro k
  rw [graphComponent_apply,graphComponent_apply]
  exact (mem_weakGraph _ _).mp (F.val i).property k

private theorem Solution.value_ae (h : Solution f y d) (hf : Symm f) (i : Spins 2) :
    (graphComponent i none (h.graph hf) : X → ℂ) =ᵐ[volume]
      fun x => heSingletSpin i * (f x : ℂ) := by
  rw [graphComponent_apply,← fermionGraphValue_apply,h.graph_value]
  exact singlet_ae h.mem hf i

private theorem Solution.nucleus (h : Solution f y d) (hf : Symm f)
    (G : fermionGraph 2) (i : Spins 2) (j : Fin 2) :
    ⟪graphNuclear i j (h.graph hf), graphNuclear i j G⟫_ℂ =
      conj (heSingletSpin i) * pairInt (graphComponent i none G)
        (quotient f (fun x => ‖x j‖)) := by
  refine root_inner (F := graphNuclear i j (h.graph hf)) (G := graphNuclear i j G)
    (V := graphComponent i none G) (z := heSingletSpin i) (p := f) (a := fun x => ‖x j‖)
    (fun _ => norm_nonneg _) ?_ (graphNuclear_ae i j G)
  filter_upwards [graphNuclear_ae i j (h.graph hf),h.value_ae hf i] with x hx hh
  rw [hx,hh]

private theorem Solution.pair (h : Solution f y d) (hf : Symm f)
    (G : fermionGraph 2) (i : Spins 2) :
    ⟪graphPair i 0 1 (by decide) (h.graph hf), graphPair i 0 1 (by decide) G⟫_ℂ =
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f u) := by
  refine root_inner (F := graphPair i 0 1 (by decide) (h.graph hf))
    (G := graphPair i 0 1 (by decide) G) (V := graphComponent i none G)
    (p := f) (z := heSingletSpin i) (a := u)
    (fun _ => norm_nonneg _) ?_ (graphPair_ae i 0 1 (by decide) G)
  filter_upwards [graphPair_ae i 0 1 (by decide) (h.graph hf),h.value_ae hf i] with x hx hh
  unfold u
  rw [hx,hh]

private theorem factor_slot (z a b c d e : ℂ) (h : 1/2*a - 2*(b+c) + d = e) :
    1/2*(z*a) - 2*(z*b + z*c) + z*d = z*e := by rw [← h]; ring

private theorem Solution.slot (h : Solution f y d) (hf : Symm f) (hy : Symm y)
    (G : fermionGraph 2) (i : Spins 2) :
    slotForm (h.graph hf) G i =
      ⟪(singlet h.out hy).val i, (fermionGraphValue 2 G).val i⟫_ℂ := by
  have hg (k : K) :
      ⟪graphComponent i (some k) (h.graph hf),graphComponent i (some k) G⟫_ℂ =
        conj (heSingletSpin i) * pairInt (graphComponent i (some k) G) (d k) :=
    slot_inner (F := graphComponent i (some k) (h.graph hf))
      (G := graphComponent i (some k) G) (p := d k) (z := heSingletSpin i) (h.grad_ae hf i k)
  have ho := slot_inner (F := (singlet h.out hy).val i) (G := (fermionGraphValue 2 G).val i)
    (p := y) (z := heSingletSpin i) (singlet_ae h.out hy i)
  rw [fermionGraphValue_apply,← graphComponent_apply] at ho ⊢
  have hk : (∑ k : K, ⟪graphComponent i (some k) (h.graph hf),
      graphComponent i (some k) G⟫_ℂ) =
      conj (heSingletSpin i) * ∑ k : K, pairInt (graphComponent i (some k) G) (d k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hg k
  have hn : (∑ j, ⟪graphNuclear i j (h.graph hf),graphNuclear i j G⟫_ℂ) =
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f r) +
      conj (heSingletSpin i) * pairInt (graphComponent i none G) (quotient f q) :=
    (Fin.sum_univ_two _).trans (congrArg₂ (· + ·)
      (h.nucleus hf G i 0) (h.nucleus hf G i 1))
  have ht := congrArg₂ (fun (a b : ℂ) => 1/2*a - 2*b) hk hn
  have hs := congrArg₂ (· + ·) ht (h.pair hf G i)
  exact hs.trans ((factor_slot _ _ _ _ _ _ (h.pairing (graph_test G i))).trans ho.symm)

theorem Solution.weakImage (h : Solution f y d) (hf : Symm f) (hy : Symm y) :
    HeWeakImage (h.graph hf) (singlet h.out hy) := by
  intro G
  have he : ⟪coulombFormOperator 2 2 G,h.graph hf⟫_ℂ =
      ⟪G,coulombFormOperator 2 2 (h.graph hf)⟫_ℂ :=
    (coulombFormOperator_selfAdjoint 2 2).isSymmetric G (h.graph hf)
  have H : ⟪h.graph hf,coulombFormOperator 2 2 G⟫_ℂ =
      ⟪singlet h.out hy,fermionGraphValue 2 G⟫_ℂ := by
    rw [slots]
    change _ = ⟪(singlet h.out hy).val,(fermionGraphValue 2 G).val⟫_ℂ
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => h.slot hf hy G i
  exact he.symm.trans ((inner_conj_symm (𝕜 := ℂ) (coulombFormOperator 2 2 G)
    (h.graph hf)).symm.trans ((congrArg (conj : ℂ → ℂ) H).trans
      (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 G) (singlet h.out hy))))

theorem term_weakImage (w : Term) (hw : w ∈ trial) :
    HeWeakImage ((w.solution hw).graph w.symmetric)
      (singlet (w.solution hw).out (poly_symmetric w.image w.a)) :=
  (w.solution hw).weakImage w.symmetric (poly_symmetric w.image w.a)

theorem trial_weakImage :
    HeWeakImage (trial_solution.graph valueSum_symm) (singlet trial_solution.out imageSum_symm) :=
  trial_solution.weakImage valueSum_symm imageSum_symm


/- Ordered distance monomials with independent positive nuclear exponents.
The spatial identity holds without symmetry. Exchange symmetrization provides
the spin singlet on which the fermion operator is defined. -/

private theorem Slow.transfer {p b : X → ℝ} (hb : Slow b)
    (e : ∀ x, |p x| ≤ |b x|) : Slow p := by
  intro a ha
  obtain ⟨M,hM,j⟩ := hb a ha
  exact ⟨M,hM,fun x => (e x).trans (j x)⟩

private theorem Slow.replace {p b : X → ℝ} (hb : Slow b) (e : ∀ x, p x = b x) :
    Slow p := hb.transfer fun x => by rw [e x]

private theorem slow_sum {ι : Type} (l : Finset ι) (p : ι → X → ℝ) (h : ∀ i, Slow (p i)) :
    Slow (fun x => ∑ i ∈ l, p i x) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Slow.const 0
  | @insert i l hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private def V (x : X) := weight (s x) (t x) (u x) / s x

private theorem V_zero {x : X} (h : ¬Regular x) : V x = 0 := by
  rw [V,weight_eq]
  by_cases h0 : x 0 = 0
  · simp [r,h0]
  by_cases h1 : x 1 = 0
  · simp [q,h1]
  have h2 : x 0 - x 1 = 0 := by by_contra hh; exact h ⟨h0,h1,hh⟩
  simp [u,h2]

private theorem slow_r : Slow r := Slow.linear fun x => by simp [s,r,q]
private theorem slow_q : Slow q := Slow.linear fun x => by simp [s,r,q]

private theorem slow_V_div (z a b : X → ℝ) (ha : Slow a)
    (hz : ∀ x, Regular x → 0 < z x) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ s x)
    (he : ∀ x, r x*q x*u x = z x*a x*b x) : Slow (fun x => V x / z x) := by
  refine ((Slow.const 4).mul ha).transfer fun x => ?_
  by_cases hx : Regular x
  · have hs : 0 < s x := add_pos hx.pos.1 hx.pos.2.1
    have hd : V x / z x = 4*a x*(b x/s x) := by
      have hh := hz x hx
      rw [V,weight_eq,show 4*r x*q x*u x = 4*(r x*q x*u x) by ring,he]
      field_simp
    rw [hd,abs_mul,abs_of_nonneg (div_nonneg (hb x).1 hs.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hs).mpr (hb x).2)
  rw [V_zero hx,zero_div,abs_zero]
  exact abs_nonneg _

private theorem V_r : Slow (fun x => V x / r x) :=
  slow_V_div r q u slow_q (fun _ h => h.pos.1)
    (fun _ => ⟨norm_nonneg _,norm_sub_le _ _⟩) (fun _ => rfl)
private theorem V_q : Slow (fun x => V x / q x) :=
  slow_V_div q r u slow_r (fun _ h => h.pos.2.1)
    (fun _ => ⟨norm_nonneg _,norm_sub_le _ _⟩) (fun _ => by ring)
private theorem V_u : Slow (fun x => V x / u x) :=
  slow_V_div u r q slow_r (fun _ h => h.pos.2.2)
    (fun _ => ⟨norm_nonneg _,le_add_of_nonneg_left (norm_nonneg _)⟩) (fun _ => by ring)

private theorem slow_V : Slow V := by
  refine (V_u.mul slow_u).replace fun x => ?_
  by_cases hx : Regular x
  · rw [div_mul_cancel₀ _ hx.pos.2.2.ne']
  simp [V_zero hx]

private theorem slow_potential : Slow (fun x => V x * potential x) :=
  ((((Slow.const (-2)).mul V_r).add ((Slow.const (-2)).mul V_q)).add V_u).replace
    (by intro x; unfold potential r q u; ring)

private theorem smooth_D {p : X → ℝ} (hp : Smooth p) (k : K) : Smooth (D k p) := by
  intro x hx
  have hf := (hp x hx).fderiv_right (m := ∞) (by simp)
  apply (hf.clm_apply (contDiffAt_const (c := dir k))).congr_of_eventuallyEq
  have hg : ∀ᶠ y in 𝓝 x, Regular y := by
    exact (A.continuous.continuousAt.eventually_ne hx.1).and
      ((B.continuous.continuousAt.eventually_ne hx.2.1).and
        (R.continuous.continuousAt.eventually_ne hx.2.2))
  filter_upwards [hg] with z hz
  exact ((hp z hz).differentiableAt (by simp)).lineDeriv_eq_fderiv

private theorem V_mem {a : ℝ} (ha : 0 < a) :
    MemLp (fun x => Real.exp (-a * s x) / V x) 2 := by
  have hm : Measurable (fun x => Real.exp (-a * s x) / V x) := by
    unfold V weight s t u r q
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have H := (kernel_integral 2 0 0 (by decide) (add_pos ha ha)).1
  refine (pt_mp.integrable_comp_of_integrable H).congr ?_
  filter_upwards with x
  change kernel 2 0 0 (a+a) (s x,t x,u x) = _
  simp only [kernel,V,pow_zero,mul_zero,mul_one,show -(a+a)*s x = -a*s x + -a*s x by ring,
    Real.exp_add,div_div_eq_mul_div]
  ring

private theorem slow_mem {p b : X → ℝ} {a : ℝ} (ha : 0 < a)
    (hb : ∀ x, a * s x ≤ b x) (hp : Smooth p)
    (h : Slow (fun x => V x * p x * Real.exp (b x))) : MemLp p 2 := by
  obtain ⟨M,hM,hx⟩ := h (a/2) (half_pos ha)
  refine ((V_mem (half_pos ha)).const_mul M).mono hp.aesm ?_
  filter_upwards [regular_ae] with x hr
  have hv : 0 < V x := by
    obtain ⟨h1,h2,h3⟩ := hr.pos
    rw [V,weight_eq,s]
    positivity
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  have hi := hx x
  rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_pos (Real.exp_pos _)] at hi
  have h' := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb x))
    (mul_nonneg hv.le (abs_nonneg (p x)))).trans hi
  rw [← mul_div_assoc,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (a*s x))
  rw [mul_assoc M, ← Real.exp_add, show -(a/2)*s x + a*s x = a/2*s x by ring,mul_comm |p x|]
  exact h'

private structure Weighted (F : Field) (b : X → ℝ) : Prop where
  val : Slow (fun x => F.val x * Real.exp (b x))
  grad : ∀ k, Slow (fun x => F.grad k x * Real.exp (b x))
  laplace : Slow (fun x => V x * lap F.grad x * Real.exp (b x))

private theorem Weighted.mul {F G : Field} {a b : X → ℝ} (h : Weighted F a)
    (j : Weighted G b) : Weighted (F.mul G) (fun x => a x + b x) := by
  refine ⟨(h.val.mul j.val).replace ?_,fun k =>
    (((h.grad k).mul j.val).add (h.val.mul (j.grad k))).replace ?_, ?_⟩
  · intro x; rw [Real.exp_add]; simp only [Field.mul]; ring
  · intro x; rw [Real.exp_add]; simp only [Field.mul]; ring
  have hd := slow_sum Finset.univ _ (fun k => (h.grad k).mul (j.grad k))
  refine (((h.laplace.mul j.val).add (h.val.mul j.laplace)).add
    (((Slow.const 2).mul slow_V).mul hd)).replace fun x => ?_
  by_cases hx : Regular x
  · rw [lap_mul _ _ hx,Real.exp_add]
    have hi : ∑ k, F.grad k x * Real.exp (a x) * (G.grad k x * Real.exp (b x)) =
        dot F.grad G.grad x * Real.exp (a x) * Real.exp (b x) := by
      rw [dot,Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hi]
    ring
  simp [V_zero hx]

def Field.hamiltonian (F : Field) (x : X) := -(lap F.grad x)/2 + potential x * F.val x

private theorem Weighted.solution {F : Field} {b : X → ℝ} (h : Weighted F b)
    {a : ℝ} (ha : 0 < a) (hb : ∀ x, a*s x ≤ b x) : Solution F.val F.hamiltonian F.grad := by
  refine ⟨slow_mem ha hb F.sm ((slow_V.mul h.val).replace (fun _ => by ring)),
    fun k => slow_mem ha hb (F.sg k) ((slow_V.mul (h.grad k)).replace (fun _ => by ring)),
    slow_mem ha hb ?_ ?_,F.sm,F.sg,F.diff,Eventually.of_forall fun _ => rfl⟩
  · intro x hx
    have hl : ContDiffAt ℝ ∞ (lap F.grad) x :=
      ContDiffAt.sum fun k _ => smooth_D (F.sg k) k x hx
    have h1 : ContDiffAt ℝ ∞ r x := A.contDiff.contDiffAt.norm ℝ hx.1
    have h2 : ContDiffAt ℝ ∞ q x := B.contDiff.contDiffAt.norm ℝ hx.2.1
    have h3 := u_smooth x hx
    have hv : ContDiffAt ℝ ∞ potential x :=
      ((contDiffAt_const.div h1 hx.pos.1.ne').sub
        (contDiffAt_const.div h2 hx.pos.2.1.ne')).add
          (contDiffAt_const.div h3 hx.pos.2.2.ne')
    exact (hl.neg.div_const _).add (hv.mul (F.sm x hx))
  exact (((Slow.const (-1/2)).mul h.laplace).add (slow_potential.mul h.val)).replace
    (fun x => by unfold Field.hamiltonian; ring)

private theorem eval_weighted (F : Field) (p : Profile) (hv : Slow F.val)
    (hg : ∀ k, Slow (F.grad k)) (hl : Slow (fun x => V x * lap F.grad x)) :
    Weighted (F.eval p) (fun x => p.e * F.val x) := by
  have h0 := hv.pow p.n
  have h1 := hv.diff p.n
  have h2 : Slow (fun x => p2 p.n (F.val x)) :=
    (Slow.const _).mul (hv.pow _)
  have hw := (Slow.const p.c).mul (h1.add ((Slow.const (-p.e)).mul h0))
  have hd := (Slow.const p.c).mul
    ((h2.add ((Slow.const (-2*p.e)).mul h1)).add ((Slow.const (p.e^2)).mul h0))
  have hj : Slow (dot F.grad F.grad) := slow_sum Finset.univ _ (fun k => (hg k).mul (hg k))
  refine ⟨((Slow.const p.c).mul h0).replace ?_,
    fun k => (hw.mul (hg k)).replace ?_, ((slow_V.mul (hd.mul hj)).add (hw.mul hl)).replace ?_⟩
  · intro x
    simp only [Field.eval,Profile.v,radialPrimitive,neg_mul,Real.exp_neg]
    field_simp
  · intro x
    simp only [Field.eval,Profile.w,slope_eq,neg_mul,Real.exp_neg]
    field_simp
    ring
  intro x
  by_cases hx : Regular x
  · rw [lap_eval F p hx]
    simp only [Profile.dd,Profile.w,dd_eq]
    simp only [slope_eq,neg_mul,Real.exp_neg]
    field_simp
    ring
  simp [V_zero hx]

private def dr (i : Fin 2) (k : K) (x : X) := if k.1 = i then ds k x else 0
private theorem dr_smooth (i : Fin 2) (k : K) : Smooth (dr i k) := by
  by_cases h : k.1 = i
  · unfold dr
    simp only [h,↓reduceIte]
    exact ds_smooth k
  · intro x _
    unfold dr
    simp only [h,↓reduceIte]
    exact contDiffAt_const

private def radius (i : Fin 2) : Field where
  val x := ‖x i‖
  grad := dr i
  sm x hx := (electronProjection i).contDiff.contDiffAt.norm ℝ (hx.ne i)
  sg := dr_smooth i
  diff k x hx := by
    have he := (radial_D (electronProjection i) k (if k.1 = i then 1 else 0)
      (by by_cases h : k.1 = i
          · simp [electronProjection,dir,direction,h]
          · simp [electronProjection,dir,direction,h,Ne.symm h])
      (x := x) (hx.ne i)).1.lineDeriv
    change lineDeriv ℝ (fun y => ‖electronProjection i y‖) x (dir k) = dr i k x
    rw [he]
    by_cases h : k.1 = i <;> simp [dr,ds,h,electronProjection]

private theorem trace_radius (i : Fin 2) {x : X} (hx : Regular x) :
    lap (radius i).grad x = 2 / ‖x i‖ := by
  have he (k : K) : D k (dr i k) x =
      if k.1 = i then (1-unit (x k.1) k.2 ^ 2) / ‖x k.1‖ else 0 := by
    by_cases hi : k.1 = i
    · unfold dr ds
      simp only [hi,↓reduceIte]
      have h := (radial_D (electronProjection i) k 1
        (by simp [dir,direction,electronProjection,hi]) (x := x) (hx.ne i)).2
      rw [one_mul] at h
      exact h
    unfold dr
    simp only [hi,↓reduceIte]
    exact D_const k (EventuallyEq.refl _ _)
  change lap (dr i) x = _
  simp only [lap,he,Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases i <;> simp [radial_trace hx.1,radial_trace hx.2.1]

private theorem nuclear_weighted (i : Fin 2) (p : Profile) :
    Weighted ((radius i).eval p) (fun x => p.e * ‖x i‖) := by
  apply eval_weighted
  · fin_cases i
    · exact slow_r
    · exact slow_q
  · intro k
    change Slow (dr i k)
    by_cases h : k.1 = i
    · unfold dr
      simp only [h,↓reduceIte]
      exact slow_ds k
    unfold dr
    simp only [h,↓reduceIte]
    exact Slow.const _
  have hi : Slow (fun x : X => V x / ‖x i‖) := by
    fin_cases i
    · exact V_r
    · exact V_q
  refine ((Slow.const 2).mul hi).replace fun x => ?_
  by_cases hx : Regular x
  · rw [trace_radius i hx];ring
  simp [V_zero hx]

private theorem pair_weighted (k : ℕ) :
    Weighted (U12.eval ⟨k,0,1⟩) (fun _ => 0) := by
  have hl : Slow (fun x => V x * lap du x) := by
    refine ((Slow.const 4).mul V_u).replace fun x => ?_
    by_cases hx : Regular x
    · rw [(traces hx).2.2];ring
    simp [V_zero hx]
  simpa only [zero_mul] using eval_weighted U12 ⟨k,0,1⟩ slow_u slow_du hl

def ordered (i j k : ℕ) (a b : ℝ) :=
  (((radius 0).eval ⟨i,a,1⟩).mul ((radius 1).eval ⟨j,b,1⟩)).mul (U12.eval ⟨k,0,1⟩)

theorem ordered_val (i j k : ℕ) (a b : ℝ) (x : X) :
    (ordered i j k a b).val x = ‖x 0‖^i * ‖x 1‖^j * ‖x 0 - x 1‖^k *
      Real.exp (-a * ‖x 0‖ - b * ‖x 1‖) := by
  simp only [ordered,Field.mul,Field.eval,Profile.v,radialPrimitive,radius,U12,u,
    neg_zero,zero_mul,Real.exp_zero,sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem ordered_solution (i j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let F := ordered i j k a b
    Solution F.val F.hamiltonian F.grad := by
  apply (((nuclear_weighted 0 ⟨i,a,1⟩).mul (nuclear_weighted 1 ⟨j,b,1⟩)).mul
    (pair_weighted k)).solution (lt_min ha hb)
  intro x
  change min a b * (‖x 0‖ + ‖x 1‖) ≤ a * ‖x 0‖ + b * ‖x 1‖ + 0
  rw [mul_add,add_zero]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

private abbrev swapX := permuteConfiguration heSpinSwap
private def swapK : K ≃ K := Equiv.prodCongr heSpinSwap.symm (Equiv.refl _)

private theorem swap_regular {x : X} (hx : Regular x) : Regular (swapX x) := by
  have hh := sub_ne_zero.mp hx.2.2
  simpa [Regular,swapX,heSpinSwap] using And.intro hx.2.1
    (And.intro hx.1 (sub_ne_zero.mpr hh.symm))

private theorem D_swap (k : K) (p : X → ℝ) (x : X) :
    D k (p ∘ swapX) x = D (swapK k) p (swapX x) := by
  have he : swapX (dir k) = dir (swapK k) := sectorDirections_permute heSpinSwap k
  simp only [D,lineDeriv,Function.comp_apply,map_add,map_smul,he]

theorem Solution.swap (h : Solution f y d) :
    Solution (f ∘ swapX) (y ∘ swapX) (fun k => d (swapK k) ∘ swapX) := by
  have mp := permuteConfiguration_preserving heSpinSwap
  refine ⟨h.mem.comp_measurePreserving mp,fun k => (h.grad (swapK k)).comp_measurePreserving mp,
    h.out.comp_measurePreserving mp,
    fun x hx => (h.smooth _ (swap_regular hx)).comp x swapX.contDiff.contDiffAt,
    fun k x hx => (h.smoothGrad _ _ (swap_regular hx)).comp x swapX.contDiff.contDiffAt,
    fun k x hx => (D_swap k f x).trans (h.deriv _ _ (swap_regular hx)),?_⟩
  filter_upwards [mp.quasiMeasurePreserving.ae h.eq] with x hx
  have hv : potential (swapX x) = potential x := by
    simp only [potential,swapX,permuteConfiguration_apply,Function.comp_apply,heSpinSwap,
      Equiv.swap_apply_left,Equiv.swap_apply_right,norm_sub_rev (x 1)]
    ring
  have he : lap (fun k => d (swapK k) ∘ swapX) x = lap d (swapX x) := by
    simp only [lap,D_swap]
    exact Equiv.sum_comp swapK (fun j => D j (d j) (swapX x))
  rw [he,← hv]
  exact hx

private theorem symmetrize (p : X → ℝ) : Symm (fun x => p x + p (swapX x)) := by
  intro x
  simp [swapX,Function.comp_def,heSpinSwap,add_comm]

theorem ordered_singlet_weakImage (i j k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let F := ordered i j k a b
    let h := (ordered_solution i j k ha hb).add (ordered_solution i j k ha hb).swap
    HeWeakImage (h.graph (symmetrize F.val)) (singlet h.out (symmetrize F.hamiltonian)) := by
  exact ((ordered_solution i j k ha hb).add (ordered_solution i j k ha hb).swap).weakImage _ _

end
end W4Ionization.Unconditional.Hylleraas

