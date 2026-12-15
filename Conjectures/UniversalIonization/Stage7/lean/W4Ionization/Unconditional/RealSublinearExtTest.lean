import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearConfig

namespace W4Ionization.Unconditional.Screening
open OAI.CoulombAtom MeasureTheory Filter Universal RealHamiltonian SublinearCoulomb
open scoped Topology Real ENNReal
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

open scoped InnerProductSpace ContDiff Convolution
attribute [-simp] graphComponent_apply
attribute [local irreducible] FermionMultiplier.apply coulombFormOperator weakGraph fermionGraphValue
variable {N m : ℕ} {u L : ℝ}

private structure Root where
  f : Space → ℝ
  smooth : ContDiff ℝ ∞ f
  bound : ∃ C, ∀ y, ‖f y‖ ≤ C
  lip : NNReal
  grad : ∀ y, ‖fderiv ℝ f y‖ ≤ lip

private def Root.w (p : Root) (y : Space) := p.f y ^ 2

private theorem Root.w_bound (p : Root) : ∃ C, ∀ y, ‖p.w y‖ ≤ C := by
  obtain ⟨C,hC⟩ := p.bound
  exact ⟨C^2,fun y => by rw [w,norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC _) _⟩

private theorem Root.line (p : Root) (i j : Fin N) (a : Fin 3) (x : Configuration N) :
    lineDeriv ℝ (fun z : Configuration N => p.f (z i)) x (direction j a) =
      if j = i then fderiv ℝ p.f (x i) (spaceDirections a) else 0 := by
  have h := (p.smooth.differentiable (by simp) (x i)).hasFDerivAt.comp
    x (electronProjection i).hasFDerivAt
  change HasFDerivAt (fun z : Configuration N => p.f (z i)) _ x at h
  rw [h.differentiableAt.lineDeriv_eq_fderiv,h.fderiv]
  change fderiv ℝ p.f (x i) (direction j a i) = _
  by_cases hij : j = i
  · subst j; simp [direction,spaceDirections]
  · simp [direction,hij,Ne.symm hij]

private def Root.coord (p : Root) (i : Fin N) : SmoothMultiplier (sectorDirections N) where
  value x := p.f (x i)
  regular := p.smooth.comp (electronProjection i).contDiff
  bound := by
    obtain ⟨C,hC⟩ := p.bound
    exact ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hC (x i)⟩
  gradient_bound := by
    rintro ⟨j,a⟩
    refine ⟨p.lip * ‖spaceDirections a‖,fun x => ?_⟩
    rw [sectorDirections,p.line]
    split
    · rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (p.grad _) (norm_nonneg _))
    · rw [abs_zero]; positivity

private def Root.total (p : Root) (N : ℕ) : FermionMultiplier N where
  toSmoothMultiplier := SmoothMultiplier.sumSquares p.coord
  symmetric perm x := Equiv.sum_comp perm (fun i => p.w (x i))

private theorem Root.derivative (p : Root) (x : Configuration N) (i : Fin N) (a : Fin 3) :
    lineDeriv ℝ (p.total N).value x (direction i a) =
      2 * (p.coord i).value x * lineDeriv ℝ (p.coord i).value x (direction i a) := by
  rw [show (p.total N).value = (fun z => ∑ j : Fin N, (p.coord j).value z ^ 2) from rfl,
    lineDeriv_sumSquares, Finset.sum_eq_single i]
  · intro j _ hj
    simp only [coord,p.line,ite_eq_right (Ne.symm hj),mul_zero]
  · simp

private theorem Root.integral (p : Root) {f : Configuration N → ℝ} (hf : Integrable f) :
    (∫ x, (p.total N).value x * f x) = ∑ i : Fin N, ∫ x, p.w (x i) * f x := by
  obtain ⟨C,hC⟩ := p.w_bound
  change (∫ x, (∑ i, p.w (x i)) * f x) = _
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => weighted_integrable hf
    ((p.smooth.continuous.pow 2).comp (continuous_apply i)) (fun x => hC (x i))


private theorem pairing_diff (r : Root) (u : fermionGraph N)
    (σ : Spins N) (i : Fin N) (a : Fin 3) :
    let P := r.total N
    let p := r.coord i
    let v := graphComponent σ (some (i,a)) u
    (⟪graphComponent σ (some (i,a)) (P.apply u), v⟫_ℂ).re -
      (∫ x, P.value x * ‖v x‖ ^ 2) =
    (⟪(p.apply (p.apply (u.val σ))).val (some (i,a)), v⟫_ℂ).re -
      ∫ x, r.w (x i) * ‖v x‖ ^ 2 := by
  intro P p v
  let A := graphComponent σ (some (i,a)) (P.apply u)
  let B := (p.apply (p.apply (u.val σ))).val (some (i,a))
  let w (x : Configuration N) := P.value x - r.w (x i)
  have he : ((A - B : Lp ℂ 2 (volume : Measure (Configuration N))) : Configuration N → ℂ)
      =ᵐ[volume] fun x => (w x : ℂ) * v x := by
    filter_upwards [Lp.coeFn_sub A B, P.apply_gradient u σ i a,
      p.apply_gradient (p.apply (u.val σ)) (i,a), p.apply_gradient (u.val σ) (i,a),
      p.apply_value (u.val σ)] with x h hA hB hg hv
    rw [h, Pi.sub_apply]
    dsimp only [A,B,v,w]
    rw [hA, hB, hg, hv, graphComponent_apply, graphComponent_apply,
      show lineDeriv ℝ P.value x (direction i a) =
        2 * p.value x * lineDeriv ℝ p.value x (direction i a) from
        r.derivative x i a]
    change _ = ((P.value x - p.value x ^ 2 : ℝ) : ℂ) * _
    simp only [sectorDirections, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  have hv : Integrable (fun x => ‖v x‖ ^ 2) := (Lp.memLp _).norm.integrable_sq
  obtain ⟨C,hC⟩ := P.bound
  obtain ⟨D,hD⟩ := r.w_bound
  have h₁ := weighted_integrable hv P.regular.continuous (C := C)
    (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have h₂ : Integrable (fun x => r.w (x i) * ‖v x‖ ^ 2) :=
    weighted_integrable hv ((r.smooth.continuous.pow 2).comp (continuous_apply i))
      (fun x => hD (x i))
  have hh := l2_real_weight_pairing w v (A-B) he
  simp only [w, sub_mul, inner_sub_left, Complex.sub_re, integral_sub h₁ h₂] at hh
  dsimp only [A,B] at hh
  linarith only [hh]

private theorem kinetic_diff (r : Root) (u : fermionGraph N) :
    let P := r.total N
    1/2 * (graphKineticPair (P.apply u) u - weightedKinetic u P.value) =
      ∑ i, ((∑ σ, hpsKinetic (r.coord i) i (u.val σ)) -
        1/2 * weightedGradient u (fun x => r.w (x i)) i) := by
  intro P
  rw [graphKineticPair, Finset.sum_comm, weightedKinetic, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weightedGradient, hpsKinetic, ← Finset.mul_sum, ← mul_sub,
    ← Finset.sum_sub_distrib, graphComponent_apply]
  have h := pairing_diff r u
  simp only [graphComponent_apply] at h
  simp only [P, h]


private theorem Root.cost (p : Root) (G : weakGraph (sectorDirections N)) (i : Fin N) :
    -(1/2)*(p.lip:ℝ)^2 * (∫ x, ‖G.val none x‖^2) ≤ hpsKinetic (p.coord i) i G := by
  rw [hpsKinetic_identity]
  have h (x : Configuration N) :
      (∑ a, lineDeriv ℝ (p.coord i).value x (direction i a) ^ 2) ≤ (p.lip:ℝ)^2 := by
    simp only [coord,p.line,ite_true]
    exact (grad_sq p.f (x i)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (p.grad _) 2)
  have hi := (Lp.memLp (G.val none)).norm.integrable_sq.const_mul ((p.lip:ℝ)^2)
  have he := integral_mono_of_nonneg
    (f := fun x => (∑ a, lineDeriv ℝ (p.coord i).value x (direction i a) ^ 2) * ‖G.val none x‖^2)
    (ae_of_all _ fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    hi (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
  rw [integral_const_mul] at he
  linarith only [he,show 0 ≤ ∑ a, ‖((p.coord i).apply G).val (some (i,a))‖^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _]

private theorem Root.removal {Z e : ℝ} {F : fermionGraph (m+1)}
    (hZ : 0 ≤ Z) (hF : WeakEigen Z e F) (he : e ≤ energy Z m)
    (hm : formMass (graphFormVector F) = 1) (p : Root) :
    let w := fun (i : Fin (m+1)) (x : Configuration (m+1)) => p.w (x i)
    (∑ i, weightedPairs F i (w i)) ≤ Z * (∑ i, weightedNuclear F i (w i)) +
      ((m+1:ℕ):ℝ) * ((p.lip:ℝ)^2/2) := by
  intro w
  let P := p.total (m+1)
  have hmass : weightedMass F P.value = ∑ i, weightedMass F (w i) := by
    unfold weightedMass
    simp only [P,w,p.integral (graph_sq_integrable F _)]
    exact Finset.sum_comm
  have hd : weightedFullDensity Z F P.value = ∑ i, weightedFullDensity Z F (w i) := by
    unfold weightedFullDensity
    simp only [P,w,p.integral ((graphFormVector_sobolev F).quantumEnergyDensity_integrable Z _)]
    exact Finset.sum_comm
  have hr := hF.smooth_pairing P
  rw [FermionMultiplier.form_weighted_packed, hmass, hd, kinetic_diff] at hr
  obtain ⟨C,hC⟩ := p.w_bound
  have hl (i) : weightedPairs F i (w i) - Z * weightedNuclear F i (w i) - (p.lip:ℝ)^2/2 ≤
      weightedFullDensity Z F (w i) + ((∑ σ, hpsKinetic (p.coord i) i (F.val σ)) -
        1/2 * weightedGradient F (w i) i) - e * weightedMass F (w i) := by
    rw [weightedFullDensity_delete Z F i (w i) ((p.smooth.continuous.pow 2).comp
      (continuous_apply i)) (fun x => hC (x i))]
    have hc : e * weightedMass F (w i) ≤ weightedCoreDensity Z F i (w i) :=
      (mul_le_mul_of_nonneg_right he (weightedMass_nonneg F (w := w i)
        (fun x => sq_nonneg _))).trans (weighted_core_coordinate F hZ i p.w
          (p.smooth.continuous.pow 2) (fun y => sq_nonneg _) hC)
    have hk := Finset.sum_le_sum (s := Finset.univ) fun σ _ => p.cost (F.val σ) i
    rw [← Finset.mul_sum] at hk
    have hm' := hm
    simp only [formMass, graphFormVector_value_eq,graphComponent_apply] at hm'
    rw [hm'] at hk
    linarith only [hc,hk]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h hr
  linarith only [h,hr]

private theorem smooth_roots {p : Space → ℝ} {C : NNReal} {B : ℝ}
    (hp : LipschitzWith C p) (hb : ∀ x, ‖p x‖ ≤ B) :
    ∃ r : ℕ → Root, (∀ n, (r n).lip = C) ∧ (∀ n x, ‖(r n).w x‖ ≤ B^2) ∧
      ∀ x, Tendsto (fun n => (r n).w x) atTop (𝓝 (p x ^ 2)) := by
  let k : ℕ → Space → ℝ := fun n => (shrinkingBump n).normed volume
  let A := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let f := fun n => k n ⋆[A] p
  have hk (n : ℕ) : ContDiff ℝ ∞ (k n) := (shrinkingBump n).contDiff_normed
  have hc (n : ℕ) : HasCompactSupport (k n) := (shrinkingBump n).hasCompactSupport_normed
  have hi n : Integrable (k n) := (hk n).continuous.integrable_of_hasCompactSupport (hc n)
  have hs n : ContDiff ℝ ∞ (f n) :=
    (hc n).contDiff_convolution_left A (hk n) hp.continuous.locallyIntegrable
  have hf n x : ‖f n x‖ ≤ B := convolution_bounded (hi n)
    (shrinkingBump n).nonneg_normed (shrinkingBump n).integral_normed hb x
  have hd n x : ‖fderiv ℝ (f n) x‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
    intro v
    unfold f A
    rw [mollified_lipschitz_derivative (hk n) (hc n) hp]
    exact convolution_bounded (hi n) (shrinkingBump n).nonneg_normed (shrinkingBump n).integral_normed
      (fun _ => norm_lineDeriv_le_of_lipschitz ℝ hp) x
  refine ⟨fun n => ⟨f n,hs n,⟨B,hf n⟩,C,hd n⟩,fun _ => rfl,?_,?_⟩
  · intro n x
    change ‖f n x ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf n x) _
  intro x
  exact (show Tendsto (fun n => f n x) atTop (𝓝 (p x)) from
    ContDiffBump.convolution_tendsto_right_of_continuous shrinkingBump_tendsto hp.continuous x).pow 2


def exteriorCut (u : ℝ) (x : Space) := min (max (‖x‖/u - 4) 0) 1

theorem exterior_range (u : ℝ) (x : Space) : exteriorCut u x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem exterior_zero (hu : 0 < u) {x : Space} (hx : ‖x‖ ≤ 4*u) : exteriorCut u x = 0 := by
  simp [exteriorCut,max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hu).mpr hx))]

theorem exterior_one (hu : 0 < u) {x : Space} (hx : 5*u ≤ ‖x‖) : exteriorCut u x = 1 := by
  have h := (le_div_iff₀ hu).mpr hx
  exact min_eq_right ((show 1 ≤ ‖x‖/u-4 by linarith).trans (le_max_left _ _))

theorem exterior_lip (hu : 0 < u) :
    LipschitzWith (NNReal.mk (1/u) (by positivity)) (exteriorCut u) := by
  refine LipschitzWith.min_const (LipschitzWith.max_const ?_ 0) 1
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hu,
    dist_eq_norm,NNReal.coe_mk]
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hu.le

def exteriorRoot (u L : ℝ) (x : Space) := exteriorCut u x * √(min ‖x‖ L)


private def raised (u L : ℝ) (x : Space) := min (√(max ‖x‖ (4*u))) (√L)

private theorem raised_eq (hu : 0 < u) (x : Space) :
    exteriorRoot u L x = exteriorCut u x * raised u L x := by
  rcases le_or_gt ‖x‖ (4*u) with h|h
  · simp [exteriorRoot,exterior_zero hu h]
  rw [exteriorRoot,raised,max_eq_left h.le,Monotone.map_min Real.sqrt_monotone]

private theorem raised_diff (hu : 0 < u) (x y : Space) :
    |raised u L x - raised u L y| ≤ ‖x-y‖ / (4*√u) := by
  let a := max ‖x‖ (4*u)
  let b := max ‖y‖ (4*u)
  have ha : 4*u ≤ a := le_max_right _ _
  have hb : 4*u ≤ b := le_max_right _ _
  have hr : 2*√u ≤ √(4*u) := by
    rw [Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by norm_num]
  have hlow := add_le_add (hr.trans (Real.sqrt_le_sqrt ha)) (hr.trans (Real.sqrt_le_sqrt hb))
  have hd : |a-b| ≤ ‖x-y‖ :=
    (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by rw [sub_self,abs_zero]; positivity))
  change |√a - √b| ≤ _
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (show 4*√u ≤ √a+√b by linarith only [hlow])
    (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ √a+√b by positivity),← abs_mul]
  have hs : (√a - √b) * (√a + √b) = a - b := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by linarith : (0:ℝ) ≤ a),
      Real.sq_sqrt (by linarith : (0:ℝ) ≤ b)]
  rw [hs]
  exact hd

private theorem root_diff (hu : 0 < u) (x y : Space) (hxy : ‖x‖ ≤ ‖y‖) :
    |exteriorRoot u L y - exteriorRoot u L x| ≤ 5/(2*√u)*‖y-x‖ := by
  have hd := (exterior_lip hu).dist_le_mul y x
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_mk] at hd
  have hs := Real.sq_sqrt hu.le
  have h₁ : |exteriorCut u y - exteriorCut u x| * |raised u L x| ≤ 9/(4*√u)*‖y-x‖ := by
    rcases le_or_gt (5*u) ‖x‖ with h|h
    · rw [exterior_one hu h,exterior_one hu (h.trans hxy),sub_self,abs_zero,zero_mul]; positivity
    have h' : |raised u L x| ≤ 9/4*√u := by
      unfold raised
      rw [abs_of_nonneg (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine (min_le_left _ _).trans ?_
      rw [Real.sqrt_le_iff,mul_pow,hs]
      exact ⟨by positivity,max_le (by linarith) (by linarith)⟩
    refine (mul_le_mul hd h' (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    all_goals nlinarith only [congrArg (fun a => a * ‖y-x‖) hs]
  rw [raised_eq hu,raised_eq hu,show exteriorCut u y * raised u L y - exteriorCut u x * raised u L x =
      (exteriorCut u y - exteriorCut u x)*raised u L x +
        exteriorCut u y*(raised u L y-raised u L x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (exterior_range u y).1]
  exact (add_le_add h₁ (mul_le_mul (exterior_range u y).2 (raised_diff hu y x)
    (abs_nonneg _) zero_le_one)).trans_eq (by ring)

theorem exteriorRoot_lip (hu : 0 < u) (L : ℝ) :
    LipschitzWith (NNReal.mk (5/(2*√u)) (by positivity)) (exteriorRoot u L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_mk]
  rcases le_total ‖y‖ ‖x‖ with h|h
  · exact root_diff hu y x h
  rw [abs_sub_comm,norm_sub_rev]
  exact root_diff hu x y h


def exteriorCount (u : ℝ) (X : Configuration N) := ∑ i, exteriorCut u (X i)^2

def exteriorPairs (u : ℝ) (X : Configuration N) :=
  ∑ i, ∑ j, (exteriorCut u (X i)^2 * ‖X i‖) * pairKernel i j X

private theorem smooth_limit {f : Configuration N → ℝ} (hf : Integrable f)
    {p : Space → ℝ} {r : ℕ → Root} {B : ℝ}
    (hb : ∀ n x, ‖(r n).w x‖ ≤ B)
    (ht : ∀ x, Tendsto (fun n => (r n).w x) atTop (𝓝 (p x ^ 2))) (i : Fin N) :
    Tendsto (fun n => ∫ x, (r n).w (x i) * f x) atTop (𝓝 (∫ x, p (x i)^2 * f x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => B * ‖f x‖)
    (fun n => ((((r n).smooth.continuous.pow 2).comp (continuous_apply i)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)) (hf.norm.const_mul B) (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => (ht (x i)).mul_const (f x))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)

theorem lipschitz_removal {Z e : ℝ} {F : fermionGraph (m+1)}
    (hZ : 0 ≤ Z) (hF : WeakEigen Z e F) (he : e ≤ energy Z m)
    (hm : formMass (graphFormVector F) = 1) {p : Space → ℝ} {C : NNReal} {B : ℝ}
    (hp : LipschitzWith C p) (hb : ∀ y, ‖p y‖ ≤ B) :
    let w := fun (i : Fin (m+1)) (x : Configuration (m+1)) => p (x i)^2
    (∑ i, weightedPairs F i (w i)) ≤ Z * (∑ i, weightedNuclear F i (w i)) +
      ((m+1:ℕ):ℝ) * ((C:ℝ)^2/2) := by
  obtain ⟨r,hr,hrb,ht⟩ := smooth_roots hp hb
  have hw n := (r n).removal hZ hF he hm
  simp only [hr,weightedPairs,weightedNuclear] at hw ⊢
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun j _ =>
      smooth_limit (hps_pair_density_integrable F s i j) hrb ht i)
    (((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun s _ =>
      smooth_limit (graph_nuclear_integrable F s i) hrb ht i).const_mul Z).add_const _) hw

private def capPairs (u L : ℝ) (X : Configuration N) :=
  ∑ i, ∑ j, exteriorRoot u L (X i)^2 * pairKernel i j X

private theorem root_cap (u : ℝ) (hl : 0 ≤ L) (x : Space) :
    exteriorRoot u L x ^ 2 = exteriorCut u x ^ 2 * min ‖x‖ L := by
  rw [exteriorRoot,mul_pow,Real.sq_sqrt (le_min (norm_nonneg _) hl)]

private theorem root_bound (u : ℝ) (_hl : 0 ≤ L) (x : Space) : ‖exteriorRoot u L x‖ ≤ √L := by
  rw [exteriorRoot,norm_mul,Real.norm_of_nonneg (exterior_range u x).1,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (by positivity) (exterior_range u x).2).trans
    (Real.sqrt_le_sqrt (min_le_right _ _))

private theorem cap_int (F : fermionGraph N) (hu : 0 < u) (hl : 0 ≤ L) (i j : Fin N) :
    Integrable (fun x => exteriorRoot u L (x i)^2 * pairKernel i j x) (configLaw F) := by
  apply (pair_int F i j).bdd_mul (c := (√L)^2)
    ((((exteriorRoot_lip hu L).continuous.pow 2).comp (continuous_apply i)).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply,Pi.pow_apply]
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (root_bound u hl _) _

private theorem cap_integral (F : fermionGraph N) (hu : 0 < u) (hl : 0 ≤ L) :
    (∫ x, capPairs u L x ∂configLaw F) =
      ∑ i, weightedPairs F i (fun x => exteriorRoot u L (x i)^2) := by
  unfold capPairs weightedPairs
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => cap_int F hu hl i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => cap_int F hu hl i j),Finset.sum_comm
    (f := fun s j => ∫ x, exteriorRoot u L (x i)^2 *
      (if i ≠ j then ‖graphComponent s none F x‖^2 / ‖x i-x j‖ else 0))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [config_integral (cap_int F hu hl i j),weightedMass]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : i = j
  · simp [pairKernel,h]
  simp only [pairKernel,ite_eq_left (Ne.symm (Ne.symm h)),mul_assoc,one_div,inv_mul_eq_div]

theorem count_int (F : fermionGraph N) (hu : 0 < u) (i : Fin N) :
    Integrable (fun x => exteriorCut u (x i)^2) (configLaw F) := by
  refine (integrable_const (μ := configLaw F) (1:ℝ)).mono_nonneg
    ((((exterior_lip hu).continuous.pow 2).comp (continuous_apply i)).aestronglyMeasurable)
    (ae_of_all _ fun _ => sq_nonneg _) ?_
  exact ae_of_all _ fun x => pow_le_one₀ (exterior_range u (x i)).1 (exterior_range u (x i)).2

private theorem cap_nuclear (F : fermionGraph N) (hu : 0 < u) (hl : 0 ≤ L) :
    (∑ i, weightedNuclear F i (fun x => exteriorRoot u L (x i)^2)) ≤
      ∫ x, exteriorCount u x ∂configLaw F := by
  unfold exteriorCount weightedNuclear
  rw [integral_finsetSum _ (fun i _ => count_int F hu i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [config_integral (count_int F hu i),weightedMass]
  refine Finset.sum_le_sum fun s _ => integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (norm_nonneg _)))
    ((config_int F _).mp (count_int F hu i) s) ?_
  filter_upwards [configuration_ae_nonsingular N] with x hx
  rw [root_cap u hl,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (sq_nonneg _) (norm_nonneg _))).trans_eq
    (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hx.1 i)))

