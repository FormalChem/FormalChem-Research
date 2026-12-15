import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRiccatiBridge
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealAngularS0
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5RiccatiData
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Interpolation

namespace W4Ionization.Unconditional
open MeasureTheory Set Filter Topology LithiumDianion HeliumDianion.Bernstein
open scoped ContDiff InnerProductSpace
noncomputable section

def li5RadialPotential (ell tau r : ℝ) : ℝ :=
  ell * (ell + 1) / (2 * r ^ 2) - 15 / (2 * r * (5 / 2 + r ^ 2)) +
    (li5Screen r - tau) / (5 / 2 + r ^ 2) - r ^ 2 / (2 * (5 / 2 + r ^ 2) ^ 2)

def li5RadialFormComplex (ell tau : ℝ) (u : RadialTestComplex) : ℝ :=
  ∫ r in Ioi (0 : ℝ),
    ((1 / 2 : ℝ) * ‖deriv u.val r‖ ^ 2 + li5RadialPotential ell tau r * ‖u.val r‖ ^ 2)

theorem li5RadialPotential_num (ell tau : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * r * (5/2 + r^2)^2 * (li5RadialPotential ell tau r - ell*(ell+1)/(2*r^2)) =
      -15 * (5/2 + r^2) + 2*r*(5/2 + r^2)*(li5Screen r - tau) - r^3 := by
  unfold li5RadialPotential
  have ha : 0 < 5/2 + r^2 := by positivity
  field_simp
  ring

private theorem join_screen {f g : ℝ → ℝ} {a : ℝ} (h : f a = g a)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r => if r < a then f r else g r) := by
  refine Continuous.if (fun r hr => ?_) hf hg
  change r ∈ frontier (Iio a) at hr
  rw [frontier_Iio, mem_singleton_iff] at hr
  exact hr ▸ h

set_option maxHeartbeats 1600000 in
theorem li5Screen_continuous : Continuous li5Screen := by
  rw [show li5Screen = _ from funext li5Screen_formula]
  repeat' refine join_screen (by norm_num) (by fun_prop) ?_
  exact continuous_const

def li5RadialDensity {𝕂 : Type} [RCLike 𝕂] (ell tau : ℝ) (u : ℝ → 𝕂) (r : ℝ) : ℝ :=
  1 / 2 * ‖deriv u r‖ ^ 2 + li5RadialPotential ell tau r * ‖u r‖ ^ 2

theorem li5RadialDensity_natCast {𝕂 : Type} [RCLike 𝕂] (ell : ℕ) (tau : ℝ) (u : ℝ → 𝕂) :
    li5RadialDensity ell tau u = radialDensity 3 (5/2) li5Screen ell tau u := by
  funext r
  unfold li5RadialDensity li5RadialPotential radialDensity radialPotential
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem li5RadialFormComplex_natCast (ell : ℕ) (tau : ℝ) :
    li5RadialFormComplex ell tau = radialFormComplex 3 (5/2) li5Screen ell tau := by
  funext u
  change (∫ r in Ioi (0 : ℝ), li5RadialDensity ell tau u.val r) = _
  rw [li5RadialDensity_natCast]
  rfl

theorem li5RadialFormComplex_zero (tau : ℝ) :
    li5RadialFormComplex 0 tau = radialFormComplex 3 (5/2) li5Screen 0 tau := by
  simpa only [Nat.cast_zero] using li5RadialFormComplex_natCast 0 tau

/-- Interpolate in the centrifugal coefficient, keeping the singularities inside
the two already integrable densities. -/
private theorem density_affine {𝕂 : Type} [RCLike 𝕂] (ell tau : ℝ) (u : ℝ → 𝕂) (r : ℝ) :
    li5RadialDensity ell tau u r =
      radialDensity 3 (5/2) li5Screen 0 tau u r + ell*(ell+1)/2 *
        (radialDensity 3 (5/2) li5Screen 1 tau u r - radialDensity 3 (5/2) li5Screen 0 tau u r) := by
  rw [← li5RadialDensity_natCast, ← li5RadialDensity_natCast, Nat.cast_zero, Nat.cast_one]
  unfold li5RadialDensity li5RadialPotential
  ring

theorem li5RadialDensity_integrableOn {𝕂 : Type} [RCLike 𝕂] (ell tau : ℝ) (u : radialTests 𝕂) :
    IntegrableOn (li5RadialDensity ell tau u.val) (Ioi 0) := by
  have hi (n : ℕ) := radialDensity_integrableOn (Z := 3) (ell := n) (τ := tau)
    (by norm_num : (0:ℝ) < 5/2) li5Screen_continuous u
  refine ((hi 0).add (((hi 1).sub (hi 0)).const_mul (ell*(ell+1)/2))).congr_fun
    (fun r _ => (density_affine ell tau u.val r).symm) measurableSet_Ioi

private theorem split_complex (ell tau : ℝ) (u : RadialTestComplex) :
    li5RadialFormComplex ell tau u =
      (∫ r in Ioi (0 : ℝ), li5RadialDensity ell tau (radialRe u).val r) +
      ∫ r in Ioi (0 : ℝ), li5RadialDensity ell tau (radialIm u).val r := by
  rw [← integral_add (li5RadialDensity_integrableOn ell tau (radialRe u))
    (li5RadialDensity_integrableOn ell tau (radialIm u))]
  apply integral_congr_ae
  filter_upwards with r
  have hd (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p u).val r = p (deriv u.val r) :=
    (p.hasFDerivAt.comp_hasDerivAt r
      ((u.property.1.differentiable (by simp) r).hasDerivAt)).deriv
  simp only [li5RadialDensity, radialRe, radialIm, hd, Complex.sq_norm,
    Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  simp only [radialPart, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem li5RadialFormComplex_mono_ell {ell₁ ell₂ : ℝ} (h : 0 ≤ ell₁) (hle : ell₁ ≤ ell₂)
    (tau : ℝ) (u : RadialTestComplex) :
    li5RadialFormComplex ell₁ tau u ≤ li5RadialFormComplex ell₂ tau u := by
  refine setIntegral_mono_on (li5RadialDensity_integrableOn ell₁ tau u)
    (li5RadialDensity_integrableOn ell₂ tau u) measurableSet_Ioi ?_
  intro r _
  unfold li5RadialPotential
  gcongr
  exact h.trans hle

theorem li5_negIndexComplex_mono_ell {ell₁ ell₂ tau : ℝ} (h : 0 ≤ ell₁) (hle : ell₁ ≤ ell₂) :
    negIndexComplex (li5RadialFormComplex ell₂ tau) ≤
      negIndexComplex (li5RadialFormComplex ell₁ tau) := by
  refine iSup_le fun V => iSup_le fun hfd => iSup_le fun hV => ?_
  exact le_iSup_of_le V (le_iSup_of_le hfd (le_iSup_of_le
    (fun x hx => (li5RadialFormComplex_mono_ell h hle tau x.val).trans_lt (hV x hx)) le_rfl))

namespace Li5Riccati
open private pole_continuous pole_sum_cont boundary split_integral radial_deriv
  evC ev0 evAdd evScale evMul dp evDeriv cutPoly cut_ne log_deriv res potNum res_identity
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRiccatiBridge
open private scalePoly derivPoly from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Riccati

private theorem interval_bound {ell τ : ℝ} (u : RadialTestReal)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn (li5RadialDensity ell τ u.val) (Ioi 0))
    (y : ℝ → ℝ) (hc : ContinuousOn (boundary u y) (Icc a b))
    (hs : ∀ r ∈ Ioo a b, Supersolution (li5RadialPotential ell τ) y r) :
    boundary u y b - boundary u y a ≤ ∫ r in a..b, li5RadialDensity ell τ u.val r := by
  let g := boundary u y
  have hg (r : ℝ) (hr : r ∈ Ioo a b) : ∃ d, HasDerivAt g d r ∧
      d ≤ li5RadialDensity ell τ u.val r := by
    obtain ⟨d, hd, hd'⟩ := hs r hr
    refine ⟨_, (hd.fun_mul ((radial_deriv u r).fun_pow 2)).div_const 2, ?_⟩
    simp only [li5RadialDensity, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg (u.val r)),
      sq_nonneg (deriv u.val r - y r * u.val r)]
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv g)
    hab hc (fun r hr => ?_) ?_ (fun r hr => ?_)
  · obtain ⟨_, hd, _⟩ := hg r hr
    exact hd.differentiableAt.hasDerivAt.hasDerivWithinAt
  · exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      (hf.mono_set fun _ hr => ha.trans_lt hr.1)
  · obtain ⟨_, hd, hle⟩ := hg r hr
    rw [hd.deriv]
    exact hle

private theorem tail_bound {ell τ α a : ℝ} (u : RadialTestReal)
    (ha : 0 < a) (hf : IntegrableOn (li5RadialDensity ell τ u.val) (Ioi 0))
    (hs : ∀ r, a < r → Supersolution (li5RadialPotential ell τ) (fun x => α / x) r) :
    -boundary u (fun x => α / x) a ≤ ∫ r in Ioi a, li5RadialDensity ell τ u.val r := by
  obtain ⟨m, hm⟩ := u.property.2.1.isCompact.bddAbove
  let b := max a m + 1
  have hab : a ≤ b := by unfold b; linarith [le_max_left a m]
  have hz (x : ℝ) (hx : b ≤ x) : x ∉ tsupport u.val := by
    intro h
    unfold b at hx
    linarith [hm h, le_max_right a m]
  have hzero : (∫ r in Ioi b, li5RadialDensity ell τ u.val r) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have h := hz r (le_of_lt hr)
    have hd : r ∉ tsupport (deriv u.val) := fun he => h (tsupport_deriv_subset he)
    simp [li5RadialDensity, image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport hd]
  rw [split_integral hf ha.le hab, hzero, add_zero]
  have hc : ContinuousOn (boundary u (fun x => α / x)) (Icc a b) :=
    ((continuousOn_const.div (s := Icc a b) continuousOn_id (fun _ hx => (ha.trans_le hx.1).ne')).mul
      (u.property.1.continuous.continuousOn.pow 2)).div_const 2
  have h := interval_bound u ha.le hab hf _ hc (fun x hx => hs x hx.1)
  simpa [boundary, image_eq_zero_of_notMem_tsupport (hz b le_rfl)] using h


private abbrev Knot := ℚ × ℚ

private def riccatiY (ell : ℝ) (cuts : List ℚ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  (ell + 1) / r + poleSum cuts r + z r

private theorem boundary_cont (u : RadialTestReal) (ell : ℝ) (cuts : List ℚ)
    (hu : ∀ c ∈ cuts, u.val c = 0) {z : ℝ → ℝ} {s : Set ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (boundary u (riccatiY ell cuts z)) s := by
  have h0 := (pole_continuous u u.property.2.2).const_mul (ell + 1)
  simp only [sub_zero, ← mul_assoc, ← mul_div_assoc, mul_one] at h0
  unfold boundary riccatiY
  simp_rw [add_mul]
  exact (((h0.add (pole_sum_cont u cuts hu)).continuousOn).add
    (hz.mul (u.property.1.continuous.continuousOn.pow 2))).div_const 2

private def RiccatiPiece (V : ℝ → ℝ) (ell : ℝ) (cuts : List ℚ) (l h : ℚ × ℚ) : Prop :=
  ∃ z : ℝ → ℝ, ContinuousOn z (Icc l.1 h.1) ∧ z l.1 = l.2 ∧ z h.1 = h.2 ∧
    ∀ r : ℝ, (l.1 : ℝ) < r → r < (h.1 : ℝ) → 0 < r →
      (∀ c ∈ cuts, r ≠ (c : ℝ)) → Supersolution V (riccatiY ell cuts z) r

private def knotTerm (u : RadialTestReal) (ell : ℝ) (cuts : List ℚ) (k : Knot) : ℝ :=
  boundary u (riccatiY ell cuts (fun _ => k.2)) k.1

private theorem knots_bound {ell τ : ℝ}
    (u : RadialTestReal) (cuts : List ℚ) (hu : ∀ c ∈ cuts, u.val c = 0)
    (hf : IntegrableOn (li5RadialDensity ell τ u.val) (Ioi 0))
    (l : Knot) (ks : List Knot) (hl : 0 ≤ l.1)
    (hord : ((l :: ks).map Prod.fst).IsChain (· < ·))
    (hcuts : ∀ c ∈ cuts, c ≤ l.1 ∨ c ∈ ks.map Prod.fst)
    (hseg : ∀ p ∈ (l :: ks).zip ks, 0 ≤ p.1.1 → p.1.1 < p.2.1 →
      RiccatiPiece (li5RadialPotential ell τ) ell cuts p.1 p.2)
    (htail : let k := (l :: ks).getLastD (0,0);
             -knotTerm u ell cuts k ≤ ∫ r in Ioi (k.1 : ℝ), li5RadialDensity ell τ u.val r) :
    -knotTerm u ell cuts l ≤ ∫ r in Ioi (l.1 : ℝ), li5RadialDensity ell τ u.val r := by
  induction ks generalizing l with
  | nil => exact htail
  | cons h ks ih =>
    simp only [List.map_cons, List.isChain_cons_cons] at hord
    have hlt : l.1 < h.1 := hord.1
    have hleft : (0 : ℝ) ≤ l.1 := by exact_mod_cast hl
    have hlh : (l.1 : ℝ) < h.1 := by exact_mod_cast hlt
    have hc (c : ℚ) (hmem : c ∈ cuts) : c ≤ l.1 ∨ h.1 ≤ c ∧ (c = h.1 ∨ c ∈ ks.map Prod.fst) := by
      rcases hcuts c hmem with he | he
      · exact Or.inl he
      simp only [List.map_cons, List.mem_cons] at he
      exact Or.inr ⟨he.elim (fun he => he.ge)
        (fun he => (List.pairwise_cons.mp hord.2.pairwise |>.1 c he).le), he⟩
    have ht := ih h (hl.trans hlt.le) hord.2 (by
      intro c hmem
      rcases hc c hmem with ha | ⟨_, hb | hb⟩
      · exact Or.inl (ha.trans hlt.le)
      · exact Or.inl hb.le
      · exact Or.inr hb) (fun p hp => hseg p (List.mem_cons_of_mem _ hp)) htail
    obtain ⟨z, hz, hz₁, hz₂, hy⟩ := hseg (l,h) (by simp) hl hlt
    have hs := interval_bound u hleft hlh.le hf _ (boundary_cont u ell cuts hu hz)
      (fun r hr => hy r hr.1 hr.2 (hleft.trans_lt hr.1) (by
        intro c hmem he
        subst r
        rcases hc c hmem with he | he
        · exact hr.1.not_ge (Rat.cast_le.mpr he)
        · exact hr.2.not_ge (Rat.cast_le.mpr he.1)))
    have hbound : knotTerm u ell cuts h - knotTerm u ell cuts l ≤
        ∫ r in (l.1 : ℝ)..(h.1 : ℝ), li5RadialDensity ell τ u.val r := by
      change z l.1 = l.2 at hz₁
      change z h.1 = h.2 at hz₂
      simpa only [boundary, riccatiY, knotTerm, hz₁, hz₂] using hs
    rw [split_integral hf hleft hlh.le]
    linarith only [ht, hbound]


/-- Integrate on every consecutive pair, then on the final half-line.
The boundary values are shared at regular knots and vanish at poles. -/
private theorem piecewise_riccati_nonneg {ell : ℚ} {τ : ℝ}
    (cuts : List ℚ) (knots : List (ℚ × ℚ)) (α : ℚ)
    (hlen : 2 ≤ knots.length) (hord : (knots.map Prod.fst).IsChain (· < ·))
    (hhead : ∃ z, knots.head? = some (0,z))
    (hcuts : ∀ c ∈ cuts, c ∈ knots.map Prod.fst)
    (hj : let k := knots.getLastD (0,0);
          k.2 = (α - (ell + 1)) / k.1 - (cuts.map (fun c => 1 / (k.1 - c))).sum)
    (hseg : ∀ p ∈ knots.zip knots.tail, 0 ≤ p.1.1 → p.1.1 < p.2.1 →
      RiccatiPiece (li5RadialPotential ell τ) ell cuts p.1 p.2)
    (htail : ∀ r : ℝ, ((knots.getLastD (0,0)).1 : ℝ) < r → 0 < r →
      Supersolution (li5RadialPotential ell τ) (fun x => α / x) r)
    (u : RadialTestReal) (hu : ∀ c ∈ cuts, u.val c = 0) :
    0 ≤ ∫ r in Ioi (0 : ℝ), li5RadialDensity ell τ u.val r := by
  obtain ⟨z, he⟩ := hhead
  obtain _ | ⟨l, _ | ⟨h, ks⟩⟩ := knots
  · simp at hlen
  · simp at hlen
  have hel : l = (0,z) := Option.some.inj he
  subst l
  let k := ((0,z) :: h :: ks).getLastD (0,0)
  have hk : k ∈ h :: ks := by
    change (h :: ks).getLastD (0,0) ∈ h :: ks
    rw [List.getLastD_cons]
    exact List.getLastD_mem_cons
  have hp : (0 : ℝ) < k.1 := by
    have hh := hord.pairwise
    rw [List.map_cons, List.pairwise_cons] at hh
    exact_mod_cast hh.1 k.1 (List.mem_map_of_mem hk)
  have hjk : k.2 = (α - (ell + 1)) / k.1 - (cuts.map (fun c => 1 / (k.1 - c))).sum := hj
  have heq : riccatiY ell cuts (fun _ => k.2) k.1 = (α : ℝ) / k.1 := by
    simp only [riccatiY, poleSum, hjk, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
      Rat.cast_one, Rat.cast_list_sum, List.map_map, Function.comp_def]
    ring
  have hf := li5RadialDensity_integrableOn ell τ u
  have ht : -knotTerm u ell cuts k ≤ ∫ r in Ioi (k.1 : ℝ), li5RadialDensity ell τ u.val r := by
    unfold knotTerm boundary
    rw [heq]
    exact tail_bound (α := (α : ℝ)) u hp hf (fun r hr => htail r hr (hp.trans hr))
  have h := knots_bound u cuts hu hf (0,z) (h :: ks) le_rfl hord (by
    intro c hc
    have hc' := hcuts c hc
    rw [List.map_cons, List.mem_cons] at hc'
    exact hc'.imp_left Eq.le) hseg ht
  simpa [knotTerm, boundary, u.property.2.2] using h

private def residual (ell tau r : ℝ) (cuts : List ℚ) (z d : ℝ) :=
  let p := cutPoly cuts
  let a := 5/2 + r^2
  res r a ell (potNum 3 (5/2) (li5Screen r - tau) r a) (evalPolyReal p r)
    (evalPolyReal (dp p) r) (evalPolyReal (dp (dp p)) r) z d

private theorem segment_sound {ell tau r d : ℝ} {z : ℝ → ℝ} {cuts : List ℚ}
    (hr : 0 < r) (hne : ∀ c ∈ cuts, r ≠ (c : ℝ)) (hz : HasDerivAt z d r)
    (h : 0 ≤ residual ell tau r cuts (z r) d) :
    Supersolution (li5RadialPotential ell tau) (riccatiY ell cuts z) r := by
  let p := cutPoly cuts
  have hp : evalPolyReal p r ≠ 0 := cut_ne cuts hne
  have ha : 0 < 5/2 + r^2 := by positivity
  have hlog : HasDerivAt (poleSum cuts)
      ((evalPolyReal (dp (dp p)) r * evalPolyReal p r -
        evalPolyReal (dp p) r * evalPolyReal (dp p) r) / evalPolyReal p r ^ 2) r := by
    apply ((evDeriv (dp p) r).fun_div (evDeriv p r) hp).congr_of_eventuallyEq
    filter_upwards [(evDeriv p r).continuousAt.eventually_ne hp] with x hx
    exact log_deriv cuts hx
  have hfirst : HasDerivAt (fun x : ℝ => (ell + 1) / x) (-(ell + 1) / r^2) r := by
    simpa using (hasDerivAt_const r (ell + 1)).fun_div (hasDerivAt_id' r) hr.ne'
  refine ⟨_, (hfirst.fun_add hlog).fun_add hz, ?_⟩
  have hv : li5RadialPotential ell tau r =
      ell * (ell + 1) / (2 * r^2) - 3 * (5/2) / (r * (5/2 + r^2)) -
        r^2 / (2 * (5/2 + r^2)^2) + (li5Screen r - tau) / (5/2 + r^2) := by
    simp only [li5RadialPotential, div_eq_mul_inv, mul_inv_rev]
    ring
  unfold residual at h
  dsimp only at h
  rw [res_identity hr ha hp] at h
  unfold riccatiY
  rw [log_deriv cuts hp, hv]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private theorem screen_eval (l h : Knot) (tau : ℚ) (h0 : 0 ≤ l.1) (hlh : l.1 < h.1)
    (hs : ∀ p ∈ li5ScreenKnots, p.1 ≤ l.1 ∨ h.1 ≤ p.1)
    (r : ℝ) (hl : (l.1 : ℝ) ≤ r) (hh : r ≤ h.1) :
    let m := (li5ScreenRat h.1 - li5ScreenRat l.1) / (h.1 - l.1)
    evalPolyReal [li5ScreenRat l.1 - m * l.1 - tau, m] r = li5Screen r - tau := by
  simp only [evC, ev0, li5Screen_segment_eq l.1 h.1 h0 hlh hs r hl hh]
  push_cast
  ring

set_option maxHeartbeats 800000 in
private theorem segment_eval (s : RiccatiCert) (l h : Knot) (h0 : 0 ≤ l.1)
    (hlh : l.1 < h.1) (hs : ∀ p ∈ li5ScreenKnots, p.1 ≤ l.1 ∨ h.1 ≤ p.1)
    (r : ℝ) (hl : (l.1 : ℝ) ≤ r) (hh : r ≤ h.1) :
    evalPolyReal (riccatiSegmentPoly s l h) r =
      residual s.ell s.tau r s.cuts
        (evalPolyReal (correctionCoeffs l h (segmentBend s l.1)) r)
        (evalPolyReal (correctionDerivative l h (segmentBend s l.1)) r) := by
  have hg := screen_eval l h s.tau h0 hlh hs r hl hh
  dsimp only at hg
  have hd : derivPoly = dp := rfl
  simp only [riccatiSegmentPoly, scalePoly, hd, evAdd, evMul, evScale, hg]
  simp only [evC, ev0, evAdd, evMul, evScale, residual, res, potNum, cutPoly]
  push_cast
  ring

private theorem li5_piece (s : RiccatiCert) (hc : RiccatiCertValid s)
    (l h : Knot) (hp : (l,h) ∈ riccatiSegments s) (h0 : 0 ≤ l.1) (hlh : l.1 < h.1) :
    RiccatiPiece (li5RadialPotential s.ell s.tau) s.ell s.cuts l h := by
  let b := segmentBend s l.1
  obtain ⟨hl, hh⟩ := li5_correction_endpoints l h b hlh
  refine ⟨evalPolyReal (correctionCoeffs l h b),
    (continuous_iff_continuousAt.mpr fun r =>
      (li5_correction_derivative l h b r).continuousAt).continuousOn, hl, hh, ?_⟩
  intro r hr₁ hr₂ hr hn
  obtain ⟨hk, hcert⟩ := hc.2.1 (l,h) hp
  have hs : 0 ≤ evalPolyReal (riccatiSegmentPoly s l h) r := hcert r hr₁.le hr₂.le
  rw [segment_eval s l h h0 hlh hk r hr₁.le hr₂.le] at hs
  exact segment_sound hr hn (li5_correction_derivative l h b r) hs

private def tailResidual (ell g r α : ℝ) :=
  let a := 5/2 + r^2
  (-15) * (r*a) + 2*g*(r*(r*a)) - r^4 + (ell * (ell + 1) - α * (α - 1)) * (a*a)

private theorem tail_eval (s : RiccatiCert) (r : ℝ) :
    evalPolyReal (riccatiTailPoly s) r =
      tailResidual s.ell (li5Screen (endRadius s) - s.tau) r s.tailAlpha := by
  simp only [riccatiTailPoly, scalePoly, evAdd, evMul, evScale, evC, ev0, tailResidual,
    endRadius]
  push_cast
  rw [li5Screen_cast]
  ring

private theorem tail_sound (s : RiccatiCert) (hc : RiccatiCertValid s)
    (r : ℝ) (he : (endRadius s : ℝ) < r) (hr : 0 < r) :
    Supersolution (li5RadialPotential s.ell s.tau) (fun x => s.tailAlpha / x) r := by
  let α := (s.tailAlpha : ℝ)
  have hd : HasDerivAt (fun x : ℝ => α / x) (-α / r^2) r := by
    simpa using (hasDerivAt_const r α).fun_div (hasDerivAt_id' r) hr.ne'
  refine ⟨_, hd, ?_⟩
  have ha : 0 < 5/2 + r^2 := by positivity
  have hend : (11/2 : ℝ) ≤ endRadius s := by
    have h := (Rat.cast_le (K := ℝ)).mpr (show (11/2 : ℚ) ≤ endRadius s from hc.1.2.2.2.2.1)
    norm_num at h
    exact h
  have hS := li5Screen_tail_mono hend he.le
  have h : 0 ≤ tailResidual s.ell (li5Screen r - s.tau) r α := by
    have ht := hc.2.2 r he.le
    rw [tail_eval] at ht
    refine ht.trans ?_
    unfold tailResidual α
    dsimp only
    gcongr
  have hi : tailResidual s.ell (li5Screen r - s.tau) r α =
      r^2 * (5/2 + r^2)^2 *
        (2 * li5RadialPotential s.ell s.tau r - (-α / r^2 + (α/r)^2)) := by
    unfold tailResidual li5RadialPotential
    field_simp
    ring
  rw [hi] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private theorem nonneg (s : RiccatiCert) (hc : RiccatiCertValid s)
    (u : RadialTestReal) (hu : ∀ c ∈ s.cuts, u.val c = 0) :
    0 ≤ ∫ r in Ioi (0 : ℝ), li5RadialDensity s.ell s.tau u.val r := by
  obtain ⟨_, hlen, _, hord, _, hhead, hcuts, hj⟩ := hc.1
  exact piecewise_riccati_nonneg s.cuts s.knots s.tailAlpha hlen hord ⟨_, hhead⟩
    (fun c h => List.mem_map.mpr ⟨_, (hcuts c h).2.2, rfl⟩) hj
    (fun p hp => li5_piece s hc p.1 p.2 hp) (tail_sound s hc) u hu

end Li5Riccati

theorem li5_riccati_negIndex_le (cert : RiccatiCert) (hc : RiccatiCertValid cert) :
    negIndexComplex (li5RadialFormComplex cert.ell cert.tau) ≤ (cert.cuts.length : ENat) := by
  apply negIndexComplex_le_of_real_kernel
    (QR := fun u => ∫ r in Ioi (0 : ℝ), li5RadialDensity cert.ell cert.tau u.val r)
    (split_complex _ _) (radialCutEvaluation cert.cuts)
  intro u hu
  apply Li5Riccati.nonneg cert hc u
  intro c h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact congrFun hu i

theorem li5S0_negIndex_le :
    negIndexComplex (li5RadialFormComplex 0 (-(271/20))) ≤ 0 := by
  have h := li5_riccati_negIndex_le li5S0 li5S0_valid
  change negIndexComplex (li5RadialFormComplex ((0 : ℚ) : ℝ) ((-271/20 : ℚ) : ℝ)) ≤
    ((0 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem li5S1_negIndex_le :
    negIndexComplex (li5RadialFormComplex 0 (-(5053/500))) ≤ 1 := by
  have h := li5_riccati_negIndex_le li5S1 li5S1_valid
  change negIndexComplex (li5RadialFormComplex ((0 : ℚ) : ℝ) ((-5053/500 : ℚ) : ℝ)) ≤
    ((1 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem li5S2_negIndex_le :
    negIndexComplex (li5RadialFormComplex 0 (-(173/20))) ≤ 2 := by
  have h := li5_riccati_negIndex_le li5S2 li5S2_valid
  change negIndexComplex (li5RadialFormComplex ((0 : ℚ) : ℝ) ((-173/20 : ℚ) : ℝ)) ≤
    ((2 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem li5P0_negIndex_le :
    negIndexComplex (li5RadialFormComplex (61803/100000) (-(9921/1000))) ≤ 0 := by
  have h := li5_riccati_negIndex_le li5P0 li5P0_valid
  change negIndexComplex
    (li5RadialFormComplex ((61803/100000 : ℚ) : ℝ) ((-9921/1000 : ℚ) : ℝ)) ≤
      ((0 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

private theorem li5_no_cuts (s : RiccatiCert) (hc : RiccatiCertValid s)
    (h : s.cuts = []) (u : RadialTestComplex) :
    0 ≤ li5RadialFormComplex s.ell s.tau u := by
  rw [split_complex]
  exact add_nonneg (Li5Riccati.nonneg s hc _ (by simp [h]))
    (Li5Riccati.nonneg s hc _ (by simp [h]))

theorem li5S0_nonneg (u : RadialTestComplex) :
    0 ≤ li5RadialFormComplex 0 (-(271/20)) u := by
  have h := li5_no_cuts li5S0 li5S0_valid rfl u
  change 0 ≤ li5RadialFormComplex ((0 : ℚ) : ℝ) ((-271/20 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

theorem li5P0_nonneg (u : RadialTestComplex) :
    0 ≤ li5RadialFormComplex (61803/100000) (-(9921/1000)) u := by
  have h := li5_no_cuts li5P0 li5P0_valid rfl u
  change 0 ≤ li5RadialFormComplex ((61803/100000 : ℚ) : ℝ) ((-9921/1000 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

/-- The change of dependent variable on the Dirichlet test space. -/
def li5RadialTransform : RadialTestComplex →ₗ[ℂ] RadialTestComplex where
  toFun v := ⟨fun r => Real.sqrt (5/2 + r^2) • v.val r,
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (by intro r; change (5/2 : ℝ) + r^2 ≠ 0; positivity)).smul v.property.1,
    v.property.2.1.smul_left (f := fun r : ℝ => Real.sqrt (5/2 + r^2)),
    by simp [v.property.2.2]⟩
  map_add' v w := Subtype.ext (funext fun r => smul_add _ (v.val r) (w.val r))
  map_smul' c v := Subtype.ext (funext fun r => smul_comm _ c (v.val r))

@[simp] theorem li5RadialTransform_apply (v : RadialTestComplex) (r : ℝ) :
    (li5RadialTransform v).val r = Real.sqrt (5/2 + r^2) • v.val r := rfl

/-- Integrating the cross term of the transformed kinetic energy contributes
`-‖v‖²/2`. The primitive is `r ‖v‖²/2` and vanishes at both ends. -/
def li5WeightedDensity (ell tau : ℝ) (v : RadialTestComplex) (r : ℝ) : ℝ :=
  (5/2 + r^2) * ‖deriv v.val r‖^2 / 2 +
    (ell*(ell+1)*(5/2+r^2)/(2*r^2) - 15/(2*r) + li5Screen r - tau - 1/2) * ‖v.val r‖^2

private def li5Primitive (v : RadialTestComplex) (r : ℝ) := r/2 * ‖v.val r‖^2

private theorem li5Primitive_regular (v : RadialTestComplex) :
    ContDiff ℝ 1 (li5Primitive v) ∧ HasCompactSupport (li5Primitive v) := by
  refine ⟨((contDiff_id.div_const (2:ℝ)).mul (v.property.1.norm_sq ℂ)).of_le (by simp),
    HasCompactSupport.intro v.property.2.1.isCompact ?_⟩
  intro r hr
  simp [li5Primitive, image_eq_zero_of_notMem_tsupport hr]

private theorem li5WeightedDensity_eq (ell tau : ℝ) (v : RadialTestComplex) {r : ℝ} (hr : 0 < r) :
    li5WeightedDensity ell tau v r =
      li5RadialDensity ell tau (li5RadialTransform v).val r - deriv (li5Primitive v) r := by
  have ha : 0 < 5/2 + r^2 := by positivity
  have hs := Real.sqrt_pos.mpr ha
  have hi := hasDerivAt_id' r
  have hd := (v.property.1.differentiable (by simp) r).hasDerivAt
  have hb : HasDerivAt (li5Primitive v)
      (1/2 * ‖v.val r‖^2 + r/2 * (2 * ⟪v.val r,deriv v.val r⟫_ℝ)) r :=
    (hi.div_const 2).mul hd.norm_sq
  have hw : HasDerivAt (fun t : ℝ => Real.sqrt (5/2 + t^2)) (r / Real.sqrt (5/2+r^2)) r := by
    apply (((hi.pow 2).const_add (5/2)).sqrt ha.ne').congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp
  have hu : HasDerivAt (li5RadialTransform v).val
      (Real.sqrt (5/2+r^2) • deriv v.val r + (r / Real.sqrt (5/2+r^2)) • v.val r) r :=
    hw.smul hd
  rw [li5RadialDensity, hu.deriv, li5RadialTransform_apply, hb.deriv, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (v.val r)]
  have he : Real.sqrt (5/2+r^2) *
      (r / Real.sqrt (5/2+r^2) * ⟪v.val r,deriv v.val r⟫_ℝ) =
      r * ⟪v.val r,deriv v.val r⟫_ℝ := by field_simp
  rw [he]
  simp only [li5WeightedDensity, li5RadialPotential, norm_smul, Real.norm_eq_abs, mul_pow,
    div_pow, sq_abs, Real.sq_sqrt ha.le]
  field_simp
  ring

theorem li5WeightedDensity_integrableOn (ell tau : ℝ) (v : RadialTestComplex) :
    IntegrableOn (li5WeightedDensity ell tau v) (Ioi 0) := by
  obtain ⟨hb,hc⟩ := li5Primitive_regular v
  have hi := li5RadialDensity_integrableOn ell tau (li5RadialTransform v)
  have hd : IntegrableOn (deriv (li5Primitive v)) (Ioi 0) :=
    ((hb.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn
  exact (hi.sub hd).congr_fun (fun _ hr => (li5WeightedDensity_eq ell tau v hr).symm)
    measurableSet_Ioi

theorem li5RadialFormComplex_eq_weighted (ell tau : ℝ) (v : RadialTestComplex) :
    li5RadialFormComplex ell tau (li5RadialTransform v) =
      ∫ r in Ioi (0 : ℝ), li5WeightedDensity ell tau v r := by
  obtain ⟨hb,hc⟩ := li5Primitive_regular v
  have hi := li5RadialDensity_integrableOn ell tau (li5RadialTransform v)
  have hd : IntegrableOn (deriv (li5Primitive v)) (Ioi 0) :=
    ((hb.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn
  have h := hc.integral_Ioi_deriv_eq hb 0
  rw [show li5Primitive v 0 = 0 by simp [li5Primitive], neg_zero] at h
  symm
  calc
    _ = ∫ r in Ioi (0 : ℝ), li5RadialDensity ell tau (li5RadialTransform v).val r -
          deriv (li5Primitive v) r :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hr => li5WeightedDensity_eq ell tau v hr)
    _ = _ := by rw [integral_sub hi hd, h, sub_zero]; rfl

theorem li5RadialFormComplex_shift (ell tau : ℝ) (v : RadialTestComplex) :
    li5RadialFormComplex ell tau (li5RadialTransform v) =
      li5RadialFormComplex ell 0 (li5RadialTransform v) -
        tau * ∫ r in Ioi (0 : ℝ), ‖v.val r‖^2 := by
  have hc : HasCompactSupport (fun r => ‖v.val r‖^2) :=
    v.property.2.1.comp_left (g := fun z : ℂ => ‖z‖^2) (by simp)
  have hm : IntegrableOn (fun r => ‖v.val r‖^2) (Ioi 0) :=
    ((v.property.1.continuous.norm.pow 2).integrable_of_hasCompactSupport hc).integrableOn
  rw [li5RadialFormComplex_eq_weighted, li5RadialFormComplex_eq_weighted, ← integral_const_mul,
    ← integral_sub (li5WeightedDensity_integrableOn ell 0 v) (hm.const_mul tau)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  unfold li5WeightedDensity
  ring

private theorem li5AngularTerm_integrable (c : ℝ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (hc : HasCompactSupport p) :
    IntegrableOn (fun r : ℝ => c/2 * (5/2 + r^2) * ‖p r‖^2) (Ioi 0) := by
  have hn : HasCompactSupport (fun r => ‖p r‖^2) :=
    hc.comp_left (g := fun z : ℂ => ‖z‖^2) (by simp)
  have hw : Continuous (fun r : ℝ => c/2 * (5/2 + r^2)) := by fun_prop
  exact ((hw.mul (hp.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    (hn.mul_left (f := fun r : ℝ => c/2 * (5/2 + r^2)))).integrableOn

/-- On a three-dimensional ray, the Dirichlet amplitude is `v r = r • p r`.
Only the centrifugal term differs from the spherical channel. -/
theorem li5RadialFormComplex_eq_rayEnergy (ell tau : ℝ) {p : ℝ → ℂ}
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    li5RadialFormComplex ell tau (Angular.rayTest (by norm_num : (0:ℝ) < 5/2) p hp hc) =
      ∫ r in Ioi (0 : ℝ), Angular.rayEnergy 3 (5/2) li5Screen 0 tau p r +
        ell*(ell+1)/2 * (5/2 + r^2) * ‖p r‖^2 := by
  have hβ : (0 : ℝ) < 5/2 := by norm_num
  let u := Angular.rayTest hβ p hp hc
  have h0 : li5RadialFormComplex 0 tau u =
      ∫ r in Ioi (0 : ℝ), Angular.rayEnergy 3 (5/2) li5Screen 0 tau p r := by
    rw [li5RadialFormComplex_zero]
    exact Angular.radialForm_eq_rayEnergy hβ 3 li5Screen_continuous 0 tau hp hc
  have hi := li5AngularTerm_integrable (ell*(ell+1)) hp hc
  rw [integral_add (Angular.rayEnergy_integrable 3 (5/2) li5Screen_continuous 0 tau hp hc).integrableOn
    hi, ← h0]
  change (∫ r in Ioi (0 : ℝ), li5RadialDensity ell tau u.val r) =
    (∫ r in Ioi (0 : ℝ), li5RadialDensity 0 tau u.val r) + _
  rw [← integral_add (li5RadialDensity_integrableOn 0 tau u) hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hu : ‖u.val r‖^2 = r^2 * (5/2 + r^2) * ‖p r‖^2 := by
    change ‖(r * Real.sqrt (5/2 + r^2)) • p r‖^2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [li5RadialDensity, li5RadialPotential, hu]
  have ha : 0 < 5/2 + r^2 := by positivity
  field_simp
  ring

/-- At half angular kinetic energy, the first nonspherical eigenvalue gives
coefficient one, which dominates the fractional certificate. -/
theorem li5P0_half_angular_nonneg {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    0 ≤ ∫ r in Ioi (0 : ℝ), Angular.rayEnergy 3 (5/2) li5Screen 0 (-(9921/1000)) p r +
      1/2 * (5/2 + r^2) * ‖p r‖^2 := by
  have h := li5P0_nonneg (Angular.rayTest (by norm_num : (0:ℝ) < 5/2) p hp hc)
  rw [li5RadialFormComplex_eq_rayEnergy] at h
  have hi := (Angular.rayEnergy_integrable 3 (5/2) li5Screen_continuous 0 (-(9921/1000)) hp hc
    ).integrableOn (s := Ioi 0)
  refine h.trans (setIntegral_mono_on
    (hi.add (li5AngularTerm_integrable ((61803/100000)*(61803/100000+1)) hp hc))
    (hi.add (li5AngularTerm_integrable 1 hp hc)) measurableSet_Ioi ?_)
  intro r _
  gcongr
  norm_num

end
end W4Ionization.Unconditional
