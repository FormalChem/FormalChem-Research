module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeTempleForm
public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasCertificate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hylleraas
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

def eps (n : ℕ) := 1 / ((n:ℝ)+1)
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

def tube (P : X →L[ℝ] Space) (n : ℕ) (x : X) :=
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

def C := Real.pi * smoothTransitionBound
private theorem Cpos : 0 < C := mul_pos Real.pi_pos smoothTransitionBound_pos

theorem D_const (k : K) {x : X} {f : X → ℝ} {c : ℝ}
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


abbrev A : X →L[ℝ] Space := electronProjection 0
abbrev B : X →L[ℝ] Space := electronProjection 1
abbrev R : X →L[ℝ] Space := A - B
def χ (n : ℕ) (x : X) : ℝ :=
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

theorem χ_event {x : X} (hx : Regular x) :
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

def W (x : X) := C + 2*C / ‖A x‖ + 2*C / ‖B x‖ + 2*C / ‖R x‖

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

theorem Test.weighted (h : Test g dg) :
    MemLp (fun x => ‖g x‖ * W x) 2 := by
  have h1 := h.hardy A 0 (by intro a; simp [A,electronProjection,direction])
  have h2 := h.hardy B 1 (by intro a; simp [B,electronProjection,direction])
  have h3 := h.hardy R 0 (by intro a; simp [A,B,R,electronProjection,direction])
  convert (((h.mem.norm.const_mul C).add (h1.const_mul (2*C))).add
    (h2.const_mul (2*C))).add (h3.const_mul (2*C)) using 1
  ext x
  simp only [W, Pi.add_apply]
  ring

theorem D_mul (k : K) {f p : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hp : DifferentiableAt ℝ p x) :
    D k (fun y => f y * p y) x = D k f x * p x + f x * D k p x := by
  change lineDeriv ℝ (f * p) x (dir k) = _
  rw [(hf.mul hp).lineDeriv_eq_fderiv,D,D,hf.lineDeriv_eq_fderiv,hp.lineDeriv_eq_fderiv]
  rw [fderiv_mul hf hp]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

def Smooth (f : X → ℝ) := ∀ x, Regular x → ContDiffAt ℝ ∞ f x

theorem cut_smooth {f : X → ℝ} (hf : Smooth f) (n : ℕ) :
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

theorem Solution.lapMem (h : Solution f y d) : MemLp (lap d) 2 := by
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

theorem unit_le (v : Space) (a : Fin 3) : |unit v a| ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,unit]
  rw [unit,abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hv)]
  exact PiLp.norm_apply_le v a

private theorem unit_smooth (P : X →L[ℝ] Space) (a : Fin 3) {x : X} (h : P x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => unit (P y) a) x := by
  have hc : ContDiff ℝ ∞ (fun y => P y a) := by fun_prop
  exact hc.contDiffAt.div (P.contDiff.contDiffAt.norm ℝ h) (norm_ne_zero_iff.mpr h)

theorem radial_D (P : X →L[ℝ] Space) (k : K) (b : ℝ)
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

theorem drq (k : K) {x : X} (hx : Regular x) :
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

theorem radial_trace {v : Space} (h : v ≠ 0) :
    ∑ a, (1 - unit v a ^ 2) / ‖v‖ = 2 / ‖v‖ := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib,sum_unit h]
  norm_num

private theorem D_scale (k : K) (c : ℝ) {p : X → ℝ} {x : X}
    (hp : ContDiffAt ℝ ∞ p x) : D k (fun y => c*p y) x = c*D k p x := by
  rw [D_mul k (differentiableAt_const _) (hp.differentiableAt (by simp)),
    D_const k (EventuallyEq.refl _ _), zero_mul, zero_add]

theorem traces {x : X} (hx : Regular x) :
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

theorem chain (k : K) {a : X → ℝ} {x : X} {p : ℝ → ℝ} {p' : ℝ}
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

def p1 (i : ℕ) (z : ℝ) : ℝ := i * z^(i-1)
def p2 (i : ℕ) (z : ℝ) : ℝ := i * ((i:ℝ)-1) * z^(i-2)
theorem p1_mul (i : ℕ) (z : ℝ) : z*p1 i z = i*z^i := by
  cases i <;> simp [p1,pow_succ]
  ring
theorem p2_mul (i : ℕ) (z : ℝ) : z*p2 i z = (i-1:ℝ)*p1 i z := by
  cases i with
  | zero => simp [p1,p2]
  | succ i =>
    cases i <;> simp [p1,p2,pow_succ]
    ring
theorem p2_sq (i : ℕ) (z : ℝ) : z^2*p2 i z = i*((i:ℝ)-1)*z^i := by
  rw [sq,mul_assoc,p2_mul,mul_left_comm,p1_mul]
  ring
theorem p2_even (j : ℕ) (z : ℝ) :
    p2 (2*j) z = (2*j:ℝ)*(2*j-1) * z^(2*(j-1)) := by
  unfold p2
  rw [Nat.mul_sub, mul_one]
  push_cast
  rfl

end
end AtomicIonization.Unconditional.Hylleraas
