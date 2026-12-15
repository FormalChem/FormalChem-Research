import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIndex
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4RiccatiData
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.LiGe6Data

namespace W4Ionization.Unconditional
open MeasureTheory Set Filter Topology
noncomputable section

private theorem deriv_cont (u : RadialTestReal) : Continuous (deriv u.val) :=
  u.property.1.continuous_deriv (by simp)

private theorem radial_deriv (u : RadialTestReal) (r : ℝ) :
    HasDerivAt u.val (deriv u.val r) r :=
  (u.property.1.differentiable (by simp) r).hasDerivAt

private theorem radial_diff_sq (u : RadialTestReal) {a b : ℝ} (hab : a ≤ b) :
    (u.val b - u.val a)^2 ≤ (b - a) * ∫ x in a..b, (deriv u.val x)^2 := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  have hp := sub_pos.mpr h
  let m := (u.val b - u.val a) / (b - a)
  have hd := deriv_cont u
  have hc := hd.intervalIntegrable a b (μ := volume)
  have hm : (∫ x in a..b, (2*m) * deriv u.val x) ≤
      ∫ x in a..b, (deriv u.val x)^2 + m^2 := by
    refine intervalIntegral.integral_mono_on h.le (hc.const_mul _)
      (((hd.pow 2).add continuous_const).intervalIntegrable _ _) ?_
    intro x _
    nlinarith only [sq_nonneg (deriv u.val x - m)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => radial_deriv u x) hc, intervalIntegral.integral_add
      (f := fun x => (deriv u.val x)^2) (g := fun _ => m^2)
      ((hd.pow 2).intervalIntegrable a b) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hm
  have he : m * (b - a) = u.val b - u.val a := div_mul_cancel₀ _ hp.ne'
  rw [← he] at hm ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hm hp.le]

/-- Cauchy–Schwarz on the unoriented interval, valid on either side of a zero. -/
theorem radial_zero_estimate (u : RadialTestReal) {c : ℝ} (hu : u.val c = 0) (r : ℝ) :
    (u.val r)^2 ≤ |r - c| * ∫ x in uIcc c r, (deriv u.val x)^2 := by
  rcases le_total c r with h | h
  · rw [uIcc_of_le h, integral_Icc_eq_integral_Ioc, abs_of_nonneg (sub_nonneg.mpr h),
      ← intervalIntegral.integral_of_le h]
    simpa [hu] using radial_diff_sq u h
  · rw [uIcc_of_ge h, integral_Icc_eq_integral_Ioc, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h), ← intervalIntegral.integral_of_le h]
    simpa [hu] using radial_diff_sq u h

private theorem pole_continuous (u : RadialTestReal) {c : ℝ} (hu : u.val c = 0) :
    Continuous (fun r => 1 / (r - c) * (u.val r)^2) := by
  have hc := u.property.1.continuous
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : r = c
  · subst r
    have hlim : Continuous (fun r => |∫ x in c..r, (deriv u.val x)^2|) :=
      (intervalIntegral.continuous_primitive
        (fun a b => ((deriv_cont u).pow 2).intervalIntegrable a b) c).abs
    rw [ContinuousAt]
    simp only [sub_self, div_zero, zero_mul]
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (g := fun r => |∫ x in c..r, (deriv u.val x)^2|)
      (fun _ => abs_nonneg _) ?_ (by simpa [ContinuousAt] using hlim.continuousAt (x := c))
    intro r
    have hest := radial_zero_estimate u hu r
    rw [Function.comp_apply, abs_mul, abs_div, abs_one, abs_of_nonneg (sq_nonneg (u.val r)), one_div, ← div_eq_inv_mul]
    rcases eq_or_ne r c with h | h
    · simp [h]
    refine (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mpr (hest.trans ?_)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases le_total c r with hr | hr
    · rw [uIcc_of_le hr, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr]
      exact le_abs_self _
    · rw [uIcc_of_ge hr, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_symm,
        abs_neg, intervalIntegral.integral_of_le hr]
      exact le_abs_self _
  · exact ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr h)).mul (hc.continuousAt.pow 2))


private def boundary (u : RadialTestReal) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  y r * (u.val r)^2 / 2

def Supersolution (V y : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt y d r ∧ d + (y r)^2 ≤ 2 * V r

private theorem interval_bound {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ} (u : RadialTestReal)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn (radialDensity Z β S ell τ u.val) (Ioi 0))
    (y : ℝ → ℝ) (hc : ContinuousOn (boundary u y) (Icc a b))
    (hs : ∀ r ∈ Ioo a b, Supersolution (radialPotential Z β S ell τ) y r) :
    boundary u y b - boundary u y a ≤ ∫ r in a..b, radialDensity Z β S ell τ u.val r := by
  let g := boundary u y
  have hg (r : ℝ) (hr : r ∈ Ioo a b) : ∃ d, HasDerivAt g d r ∧
      d ≤ radialDensity Z β S ell τ u.val r := by
    obtain ⟨d, hd, hd'⟩ := hs r hr
    refine ⟨_, (hd.fun_mul ((radial_deriv u r).fun_pow 2)).div_const 2, ?_⟩
    simp only [radialDensity, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat, Nat.reduceSub, pow_one]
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

private theorem split_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioi a, f x) = (∫ x in a..b, f x) + ∫ x in Ioi b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← Ioc_union_Ioi_eq_Ioi hab]
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set fun _ hx => ha.trans_lt hx.1) (hf.mono_set (Ioi_subset_Ioi (ha.trans hab)))

private theorem tail_bound {Z β τ α a : ℝ} {S : ℝ → ℝ} {ell : ℕ} (u : RadialTestReal)
    (ha : 0 < a) (hf : IntegrableOn (radialDensity Z β S ell τ u.val) (Ioi 0))
    (hs : ∀ r, a < r → Supersolution (radialPotential Z β S ell τ) (fun x => α / x) r) :
    -boundary u (fun x => α / x) a ≤ ∫ r in Ioi a, radialDensity Z β S ell τ u.val r := by
  obtain ⟨m, hm⟩ := u.property.2.1.isCompact.bddAbove
  let b := max a m + 1
  have hab : a ≤ b := by unfold b; linarith [le_max_left a m]
  have hz (x : ℝ) (hx : b ≤ x) : x ∉ tsupport u.val := by
    intro h
    unfold b at hx
    linarith [hm h, le_max_right a m]
  have hzero : (∫ r in Ioi b, radialDensity Z β S ell τ u.val r) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have h := hz r (le_of_lt hr)
    have hd : r ∉ tsupport (deriv u.val) := fun he => h (tsupport_deriv_subset he)
    simp [radialDensity, image_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport hd]
  rw [split_integral hf ha.le hab, hzero, add_zero]
  have hc : ContinuousOn (boundary u (fun x => α / x)) (Icc a b) :=
    ((continuousOn_const.div (s := Icc a b) continuousOn_id (fun _ hx => (ha.trans_le hx.1).ne')).mul
      (u.property.1.continuous.continuousOn.pow 2)).div_const 2
  have h := interval_bound u ha.le hab hf _ hc (fun x hx => hs x hx.1)
  simpa [boundary, image_eq_zero_of_notMem_tsupport (hz b le_rfl)] using h


private abbrev Knot := ℚ × ℚ

def poleSum (cuts : List ℚ) (r : ℝ) : ℝ :=
  (cuts.map fun c : ℚ => 1 / (r - (c : ℝ))).sum

def riccatiY (ell : ℕ) (cuts : List ℚ) (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((ell : ℝ) + 1) / r + poleSum cuts r + z r

private theorem pole_sum_cont (u : RadialTestReal) (cuts : List ℚ)
    (hu : ∀ c ∈ cuts, u.val c = 0) :
    Continuous (fun r => poleSum cuts r * (u.val r)^2) := by
  induction cuts with
  | nil => simp [poleSum, continuous_const]
  | cons c cs ih =>
    change Continuous (fun r => (1 / (r - (c : ℝ)) + poleSum cs r) * (u.val r)^2)
    simp_rw [add_mul]
    exact (pole_continuous u (hu c (by simp))).add (ih (fun d hd => hu d (by simp [hd])))

private theorem boundary_cont (u : RadialTestReal) (ell : ℕ) (cuts : List ℚ)
    (hu : ∀ c ∈ cuts, u.val c = 0) {z : ℝ → ℝ} {s : Set ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (boundary u (riccatiY ell cuts z)) s := by
  have h0 := (pole_continuous u u.property.2.2).const_mul ((ell : ℝ) + 1)
  simp only [sub_zero, ← mul_assoc, ← mul_div_assoc, mul_one] at h0
  unfold boundary riccatiY
  simp_rw [add_mul]
  exact (((h0.add (pole_sum_cont u cuts hu)).continuousOn).add
    (hz.mul (u.property.1.continuous.continuousOn.pow 2))).div_const 2

def RiccatiPiece (V : ℝ → ℝ) (ell : ℕ) (cuts : List ℚ) (l h : ℚ × ℚ) : Prop :=
  ∃ z : ℝ → ℝ, ContinuousOn z (Icc l.1 h.1) ∧ z l.1 = l.2 ∧ z h.1 = h.2 ∧
    ∀ r : ℝ, (l.1 : ℝ) < r → r < (h.1 : ℝ) → 0 < r →
      (∀ c ∈ cuts, r ≠ (c : ℝ)) → Supersolution V (riccatiY ell cuts z) r

private def knotTerm (u : RadialTestReal) (ell : ℕ) (cuts : List ℚ) (k : Knot) : ℝ :=
  boundary u (riccatiY ell cuts (fun _ => k.2)) k.1

private theorem knots_bound {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (u : RadialTestReal) (cuts : List ℚ) (hu : ∀ c ∈ cuts, u.val c = 0)
    (hf : IntegrableOn (radialDensity Z β S ell τ u.val) (Ioi 0))
    (l : Knot) (ks : List Knot) (hl : 0 ≤ l.1)
    (hord : ((l :: ks).map Prod.fst).IsChain (· < ·))
    (hcuts : ∀ c ∈ cuts, c ≤ l.1 ∨ c ∈ ks.map Prod.fst)
    (hseg : ∀ p ∈ (l :: ks).zip ks, p.1.1 < p.2.1 →
      RiccatiPiece (radialPotential Z β S ell τ) ell cuts p.1 p.2)
    (htail : let k := (l :: ks).getLastD (0,0);
             -knotTerm u ell cuts k ≤ ∫ r in Ioi (k.1 : ℝ), radialDensity Z β S ell τ u.val r) :
    -knotTerm u ell cuts l ≤ ∫ r in Ioi (l.1 : ℝ), radialDensity Z β S ell τ u.val r := by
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
    obtain ⟨z, hz, hz₁, hz₂, hy⟩ := hseg (l,h) (by simp) hlt
    have hs := interval_bound u hleft hlh.le hf _ (boundary_cont u ell cuts hu hz)
      (fun r hr => hy r hr.1 hr.2 (hleft.trans_lt hr.1) (by
        intro c hmem he
        subst r
        rcases hc c hmem with he | he
        · exact hr.1.not_ge (Rat.cast_le.mpr he)
        · exact hr.2.not_ge (Rat.cast_le.mpr he.1)))
    have hbound : knotTerm u ell cuts h - knotTerm u ell cuts l ≤
        ∫ r in (l.1 : ℝ)..(h.1 : ℝ), radialDensity Z β S ell τ u.val r := by
      change z l.1 = l.2 at hz₁
      change z h.1 = h.2 at hz₂
      simpa only [boundary, riccatiY, knotTerm, hz₁, hz₂] using hs
    rw [split_integral hf hleft hlh.le]
    linarith only [ht, hbound]


/-- Integrate on every consecutive pair, then on the final half-line.
The boundary values are shared at regular knots and vanish at poles. -/
theorem piecewise_riccati_nonneg {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (hβ : 0 < β) (hS : Continuous S) (cuts : List ℚ) (knots : List (ℚ × ℚ)) (α : ℚ)
    (hlen : 2 ≤ knots.length) (hord : (knots.map Prod.fst).IsChain (· < ·))
    (hhead : ∃ z, knots.head? = some (0,z))
    (hcuts : ∀ c ∈ cuts, c ∈ knots.map Prod.fst)
    (hj : let k := knots.getLastD (0,0);
          k.2 = (α - ((ell : ℚ) + 1)) / k.1 - (cuts.map (fun c => 1 / (k.1 - c))).sum)
    (hseg : ∀ p ∈ knots.zip knots.tail, p.1.1 < p.2.1 →
      RiccatiPiece (radialPotential Z β S ell τ) ell cuts p.1 p.2)
    (htail : ∀ r : ℝ, ((knots.getLastD (0,0)).1 : ℝ) < r → 0 < r →
      Supersolution (radialPotential Z β S ell τ) (fun x => α / x) r)
    (u : RadialTestReal) (hu : ∀ c ∈ cuts, u.val c = 0) :
    0 ≤ radialFormReal Z β S ell τ u := by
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
  have hjk : k.2 = (α - ((ell : ℚ) + 1)) / k.1 - (cuts.map (fun c => 1 / (k.1 - c))).sum := hj
  have heq : riccatiY ell cuts (fun _ => k.2) k.1 = (α : ℝ) / k.1 := by
    simp only [riccatiY, poleSum, hjk, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_list_sum, List.map_map, Function.comp_def]
    ring
  have hf := radialDensity_integrableOn (Z := Z) (τ := τ) (ell := ell) hβ hS u
  have ht : -knotTerm u ell cuts k ≤ ∫ r in Ioi (k.1 : ℝ), radialDensity Z β S ell τ u.val r := by
    unfold knotTerm boundary
    rw [heq]
    exact tail_bound (α := (α : ℝ)) u hp hf (fun r hr => htail r hr (hp.trans hr))
  have h := knots_bound u cuts hu hf (0,z) (h :: ks) le_rfl hord (by
    intro c hc
    have hc' := hcuts c hc
    rw [List.map_cons, List.mem_cons] at hc'
    exact hc'.imp_left Eq.le) hseg ht
  simpa [radialFormReal, knotTerm, boundary, u.property.2.2] using h


private abbrev Poly := List ℚ
open HeliumDianion.Bernstein

-- The two certificate libraries use distinct copies of the dense polynomial operations.
private theorem sp_eval : SecondPeriod.Bernstein.evalPolyReal = evalPolyReal := by
  funext p r
  unfold SecondPeriod.Bernstein.evalPolyReal evalPolyReal
  induction p with
  | nil => rfl
  | cons a p ih => rw [SecondPeriod.Bernstein.horner, horner, ih]

private theorem sp_add : @SecondPeriod.Bernstein.addPoly ℚ _ = @addPoly ℚ _ := by
  funext p q
  unfold SecondPeriod.Bernstein.addPoly addPoly
  induction p generalizing q with
  | nil => rfl
  | cons x p ih =>
    cases q with
    | nil => rfl
    | cons y q => rw [SecondPeriod.Bernstein.addWith, addWith, ih]

private theorem sp_mul : @SecondPeriod.Bernstein.mulPoly ℚ _ _ _ = @mulPoly ℚ _ _ _ := by
  funext p q
  induction p with
  | nil => rfl
  | cons a p ih => rw [SecondPeriod.Bernstein.mulPoly, mulPoly, sp_add, ih]

private theorem ev0 (r : ℝ) : evalPolyReal [] r = 0 := rfl

private theorem evC (a : ℚ) (p : Poly) (r : ℝ) :
    evalPolyReal (a :: p) r = a + r * evalPolyReal p r := rfl

private theorem evAdd (p q : Poly) (r : ℝ) :
    evalPolyReal (addPoly p q) r = evalPolyReal p r + evalPolyReal q r := by
  induction p generalizing q with
  | nil => simp [addPoly, addWith, ev0]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly, addWith, ev0]
    | cons b q =>
      change evalPolyReal ((a+b) :: addPoly p q) r = _
      rw [evC, evC, evC, ih, Rat.cast_add]
      ring

private theorem evScale (c : ℚ) (p : Poly) (r : ℝ) :
    evalPolyReal (p.map (c * ·)) r = c * evalPolyReal p r := by
  induction p with
  | nil => simp [ev0]
  | cons a p ih =>
    rw [List.map_cons, evC, evC, ih, Rat.cast_mul]
    ring

private theorem evMul (p q : Poly) (r : ℝ) :
    evalPolyReal (mulPoly p q) r = evalPolyReal p r * evalPolyReal q r := by
  induction p with
  | nil => simp [mulPoly, ev0]
  | cons a p ih =>
    rw [mulPoly, evAdd, evScale, evC, evC, ih, Rat.cast_zero]
    ring

private def weighted (p : Poly) (i : ℕ) : Poly :=
  (p.zipIdx i).map fun (a,k) => ((k+1 : ℕ) : ℚ)*a

private def dp (p : Poly) := weighted p.tail 0

private theorem evWeighted (p : Poly) (r : ℝ) (i : ℕ) :
    evalPolyReal (weighted p i) r =
      ((i : ℝ) + 1) * evalPolyReal p r + r * evalPolyReal (dp p) r := by
  induction p generalizing i with
  | nil => simp [weighted, dp, ev0]
  | cons a p ih =>
    change evalPolyReal (weighted (a :: p) i) r = _ + r * evalPolyReal (weighted p 0) r
    have he : weighted (a :: p) i = ((i+1 : ℕ) : ℚ)*a :: weighted p (i+1) := by
      rw [weighted, List.zipIdx_cons, List.map_cons]; rfl
    rw [he, evC, evC, ih, ih]
    push_cast
    ring

private theorem evDeriv (p : Poly) (r : ℝ) :
    HasDerivAt (evalPolyReal p) (evalPolyReal (dp p) r) r := by
  induction p with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
    exact hasDerivAt_const r 0
  | cons a p ih =>
    change HasDerivAt (fun x => (a : ℝ) + x * evalPolyReal p x) (evalPolyReal (weighted p 0) r) r
    rw [evWeighted]
    simpa using ((hasDerivAt_id' r).fun_mul ih).const_add (a : ℝ)

private def cutPoly (cs : List ℚ) : Poly := cs.foldr (fun c p => mulPoly [-c,1] p) [1]

private theorem evCut (c : ℚ) (cs : List ℚ) (r : ℝ) :
    evalPolyReal (cutPoly (c :: cs)) r = (r - c) * evalPolyReal (cutPoly cs) r := by
  change evalPolyReal (mulPoly [-c,1] (cutPoly cs)) r = _
  rw [evMul]
  simp only [evC, ev0, Rat.cast_neg, Rat.cast_one]
  ring

private theorem cut_ne (cs : List ℚ) {r : ℝ} (h : ∀ c ∈ cs, r ≠ (c : ℝ)) :
    evalPolyReal (cutPoly cs) r ≠ 0 := by
  induction cs with
  | nil => simp [cutPoly, evC, ev0]
  | cons c cs ih =>
    rw [evCut]
    exact mul_ne_zero (sub_ne_zero.mpr (h c (by simp))) (ih (fun d hd => h d (by simp [hd])))

private theorem log_deriv (cs : List ℚ) {r : ℝ} (h : evalPolyReal (cutPoly cs) r ≠ 0) :
    poleSum cs r = evalPolyReal (dp (cutPoly cs)) r / evalPolyReal (cutPoly cs) r := by
  induction cs with
  | nil => simp [cutPoly, dp, weighted, ev0, poleSum]
  | cons c cs ih =>
    rw [evCut, mul_ne_zero_iff] at h
    have he : evalPolyReal (dp (cutPoly (c :: cs))) r =
        1 * evalPolyReal (cutPoly cs) r + (r - c) * evalPolyReal (dp (cutPoly cs)) r := by
      apply (evDeriv _ r).unique
      rw [show evalPolyReal (cutPoly (c :: cs)) =
        (fun x => (x - c) * evalPolyReal (cutPoly cs) x) from funext (evCut c cs)]
      exact ((hasDerivAt_id' r).sub_const _).fun_mul (evDeriv _ _)
    change 1 / (r - (c : ℝ)) + poleSum cs r = _
    rw [ih h.2, he, evCut]
    field_simp [h.1, h.2]


private def res (r a L w p q t z d : ℝ) : ℝ :=
  w * p * p - a * a * p * (2 * (L + 1) * (q + z*p) +
    r * (t + 2 * (z*q) + (d + z*z)*p))

private def resInv (r a L w p q t rz b : ℝ) : ℝ :=
  (r*w) * p * p - a * a * p * (2 * (L + 1) * (r*q + rz*p) +
    (r*(r*t) + 2*(r*(rz*q)) + (-b + rz*rz)*p))

private def potNum (Z β g r a : ℝ) := -2 * Z * β * a + 2 * (r * a * g) - r^3

private theorem res_identity {r a p : ℝ} (hr : 0 < r) (ha : 0 < a) (hp : p ≠ 0)
    (Z β g L q t z d : ℝ) :
    res r a L (potNum Z β g r a) p q t z d =
      r * a^2 * p^2 * (2 * (L * (L + 1) / (2 * r^2) - Z * β / (r * a) -
        r^2 / (2 * a^2) + g / a) -
      ((-(L + 1) / r^2 + (t * p - q * q) / p^2 + d) + ((L + 1) / r + q / p + z)^2)) := by
  unfold res potNum
  field_simp
  ring

private theorem resInv_identity {r : ℝ} (hr : 0 < r) (a L w p q t rz b : ℝ) :
    resInv r a L w p q t rz b =
      r * res r a L w p q t (rz / r) (-b / r^2) := by
  unfold resInv res
  field_simp

private def segmentResidual (Z β g r : ℝ) (ell : ℕ) (cuts : List ℚ) (z d : ℝ) :=
  let p := cutPoly cuts
  let a := β + r^2
  res r a ell (potNum Z β g r a) (evalPolyReal p r) (evalPolyReal (dp p) r)
    (evalPolyReal (dp (dp p)) r) z d

private theorem segment_sound {Z β τ r d : ℝ} {S z : ℝ → ℝ} {ell : ℕ} {cuts : List ℚ}
    (hβ : 0 < β) (hr : 0 < r) (hne : ∀ c ∈ cuts, r ≠ (c : ℝ)) (hz : HasDerivAt z d r)
    (h : 0 ≤ segmentResidual Z β (S r - τ) r ell cuts (z r) d) :
    Supersolution (radialPotential Z β S ell τ) (riccatiY ell cuts z) r := by
  let p := cutPoly cuts
  have hp : evalPolyReal p r ≠ 0 := cut_ne cuts hne
  have ha : 0 < β + r^2 := by positivity
  have hlog : HasDerivAt (poleSum cuts)
      ((evalPolyReal (dp (dp p)) r * evalPolyReal p r -
        evalPolyReal (dp p) r * evalPolyReal (dp p) r) / evalPolyReal p r ^ 2) r := by
    apply ((evDeriv (dp p) r).fun_div (evDeriv p r) hp).congr_of_eventuallyEq
    filter_upwards [(evDeriv p r).continuousAt.eventually_ne hp] with x hx
    exact log_deriv cuts hx
  have hfirst : HasDerivAt (fun x : ℝ => ((ell : ℝ) + 1) / x) (-((ell : ℝ) + 1) / r^2) r := by
    simpa using (hasDerivAt_const r ((ell : ℝ) + 1)).fun_div (hasDerivAt_id' r) hr.ne'
  refine ⟨_, (hfirst.fun_add hlog).fun_add hz, ?_⟩
  unfold segmentResidual at h
  dsimp only at h
  rw [res_identity hr ha hp] at h
  unfold riccatiY radialPotential
  rw [log_deriv cuts hp]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private def tailResidual (Z β g r : ℝ) (ell : ℕ) (α : ℝ) :=
  let a := β + r^2;
  -2 * Z * β * (r*a) + 2*g*(r*(r*a)) - r^4 +
    ((ell : ℝ) * (ell + 1 : ℝ) - α * (α - 1)) * (a*a)

private theorem tail_sound {Z β τ r α : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (hβ : 0 < β) (hr : 0 < r) (h : 0 ≤ tailResidual Z β (S r - τ) r ell α) :
    Supersolution (radialPotential Z β S ell τ) (fun x => α / x) r := by
  have hd : HasDerivAt (fun x : ℝ => α / x) (-α / r^2) r := by
    simpa using (hasDerivAt_const r α).fun_div (hasDerivAt_id' r) hr.ne'
  refine ⟨_, hd, ?_⟩
  have ha : 0 < β + r^2 := by positivity
  have he : tailResidual Z β (S r - τ) r ell α =
      r^2 * (β + r^2)^2 * (2 * radialPotential Z β S ell τ r - (-α / r^2 + (α/r)^2)) := by
    unfold tailResidual radialPotential
    field_simp
    ring
  rw [he] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))


local infixl:65 " +ₚ " => addPoly
local infixl:70 " *ₚ " => mulPoly
private def scaleP (s : ℚ) (p : Poly) := p.map (s * ·)

private def ordinaryPoly (β : ℚ) (ell : ℕ) (cuts : List ℚ) (v : Poly) (b m : ℚ) : Poly :=
  let a := [β,0,1]
  let p := cutPoly cuts
  let q := dp p
  let z := [b,m]
  let first := scaleP (2 * ((ell : ℚ) + 1)) (q +ₚ z *ₚ p)
  let second := dp q +ₚ scaleP 2 (z *ₚ q) +ₚ ([m] +ₚ z *ₚ z) *ₚ p
  v *ₚ p *ₚ p +ₚ scaleP (-1) (a *ₚ a *ₚ p *ₚ (first +ₚ (0 :: second)))

private def inversePoly (β : ℚ) (ell : ℕ) (cuts : List ℚ) (v : Poly) (b m : ℚ) : Poly :=
  let a := [β,0,1]
  let p := cutPoly cuts
  let q := dp p
  let rz := [b,m]
  let first := scaleP (2 * ((ell : ℚ) + 1)) ((0 :: q) +ₚ rz *ₚ p)
  let second := (0 :: 0 :: dp q) +ₚ scaleP 2 (0 :: (rz *ₚ q)) +ₚ
    ([-b] +ₚ rz *ₚ rz) *ₚ p
  (0 :: v) *ₚ p *ₚ p +ₚ scaleP (-1) (a *ₚ a *ₚ p *ₚ (first +ₚ second))

private theorem ordinary_eval {Z g r : ℝ} {β : ℚ} {ell : ℕ} {cuts : List ℚ}
    {v : Poly} {b m : ℚ} (hv : evalPolyReal v r = potNum Z β g r (β + r^2)) :
    evalPolyReal (ordinaryPoly β ell cuts v b m) r =
      segmentResidual Z β g r ell cuts (b + r*m) m := by
  simp only [ordinaryPoly, segmentResidual, scaleP, evAdd, evMul, evScale, evC, ev0, hv, res]
  push_cast
  ring

private theorem inverse_eval {Z g r : ℝ} {β : ℚ} {ell : ℕ} {cuts : List ℚ}
    {v : Poly} {b m : ℚ} (hv : evalPolyReal v r = potNum Z β g r (β + r^2)) (hr : 0 < r) :
    evalPolyReal (inversePoly β ell cuts v b m) r =
      r * segmentResidual Z β g r ell cuts (b / r + m) (-(b : ℝ) / r^2) := by
  have he : (b : ℝ) / r + m = (b + r*m)/r := by field_simp
  rw [he]
  unfold segmentResidual
  dsimp only
  rw [← resInv_identity hr]
  simp only [inversePoly, scaleP, evAdd, evMul, evScale, evC, ev0, hv, resInv]
  push_cast
  ring

private def slopeR (l h : Knot) := (h.2 - l.2) / (h.1 - l.1)
private def slopeInv (l h : Knot) := (h.1*h.2 - l.1*l.2) / (h.1 - l.1)

private theorem ordinary_piece {Z τ : ℝ} {S : ℝ → ℝ} {β : ℚ} {ell : ℕ} {cuts : List ℚ}
    {v : Poly} {l h : Knot} (hβ : (0 : ℝ) < β) (hlh : l.1 < h.1)
    (hv : ∀ r : ℝ, (l.1 : ℝ) ≤ r → r ≤ h.1 →
      evalPolyReal v r = potNum Z β (S r - τ) r (β + r^2))
    (hc : ∀ r : ℝ, (l.1 : ℝ) ≤ r → r ≤ h.1 → 0 ≤ evalPolyReal
      (ordinaryPoly β ell cuts v (l.2 - slopeR l h * l.1) (slopeR l h)) r) :
    RiccatiPiece (radialPotential Z β S ell τ) ell cuts l h := by
  let m := slopeR l h
  let b := l.2 - m*l.1
  have hlh' : (l.1 : ℝ) < h.1 := Rat.cast_lt.mpr hlh
  refine ⟨fun x => (b : ℝ) + x*m, by fun_prop, ?_, ?_, ?_⟩
  · simp only [b, Rat.cast_sub, Rat.cast_mul]
    ring
  · unfold b m slopeR
    push_cast
    field_simp [(sub_pos.mpr hlh').ne']
    ring
  intro r hl hh hr hn
  have hs := hc r hl.le hh.le
  rw [ordinary_eval (hv r hl.le hh.le)] at hs
  have hd : HasDerivAt (fun x => (b : ℝ) + x*m) (m : ℝ) r := by
    simpa using ((hasDerivAt_id' r).mul_const (m : ℝ)).const_add (b : ℝ)
  exact segment_sound hβ hr hn hd hs

private theorem inverse_piece {Z τ : ℝ} {S : ℝ → ℝ} {β : ℚ} {ell : ℕ} {cuts : List ℚ}
    {v : Poly} {l h : Knot} (hβ : (0 : ℝ) < β) (hlh : l.1 < h.1) (hl : 1 ≤ l.1)
    (hv : ∀ r : ℝ, (l.1 : ℝ) ≤ r → r ≤ h.1 →
      evalPolyReal v r = potNum Z β (S r - τ) r (β + r^2))
    (hc : ∀ r : ℝ, (l.1 : ℝ) ≤ r → r ≤ h.1 → 0 ≤ evalPolyReal
      (inversePoly β ell cuts v (l.1 * (l.2 - slopeInv l h)) (slopeInv l h)) r) :
    RiccatiPiece (radialPotential Z β S ell τ) ell cuts l h := by
  let m := slopeInv l h
  let b := l.1 * (l.2 - m)
  have hlh' : (l.1 : ℝ) < h.1 := Rat.cast_lt.mpr hlh
  have hl' : (0 : ℝ) < l.1 := Rat.cast_pos.mpr (zero_lt_one.trans_le hl)
  have hh' := hl'.trans hlh'
  refine ⟨fun x => (b : ℝ) / x + m, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_const.div (s := Icc (l.1 : ℝ) h.1) continuousOn_id
      (fun _ hx => (hl'.trans_le hx.1).ne')).add continuousOn_const
  · simp only [b, Rat.cast_mul, Rat.cast_sub]
    field_simp
    ring
  · unfold b m slopeInv
    push_cast
    field_simp [(sub_pos.mpr hlh').ne']
    ring
  intro r h₁ h₂ hr hn
  have hs := hc r h₁.le h₂.le
  rw [inverse_eval (hv r h₁.le h₂.le) hr] at hs
  have hd : HasDerivAt (fun x => (b : ℝ) / x + m) (-(b : ℝ) / r^2) r := by
    simpa using ((hasDerivAt_const r (b : ℝ)).fun_div (hasDerivAt_id' r) hr.ne').add_const (m : ℝ)
  exact segment_sound hβ hr hn hd (nonneg_of_mul_nonneg_right hs hr)


open HeliumDianion

theorem he4Screen_continuous : Continuous he4Screen := by
  suffices ∀ rows : List (Knot × Knot), Continuous (fun r : ℝ =>
      (rows.map (fun ((x,u),(y,v)) =>
        ((v : ℝ) - u) / ((y : ℝ) - x) * max 0 (min r y - x))).sum) from this he4ScreenSegments
  intro rows
  induction rows with
  | nil => exact continuous_const
  | cons p ps ih =>
    obtain ⟨⟨x,u⟩,⟨y,v⟩⟩ := p
    simp only [List.map_cons, List.sum_cons]
    have hc : Continuous (fun r : ℝ => ((v : ℝ) - u) / ((y : ℝ) - x) * max 0 (min r y - x)) := by fun_prop
    exact hc.add ih

private def heV (l h : Knot) (τ : ℚ) : Poly :=
  let a : Poly := [4,0,1]
  let m := (he4ScreenRat h.1 - he4ScreenRat l.1) / (h.1 - l.1)
  let g := [he4ScreenRat l.1 - m*l.1 - τ, m]
  scaleP (-16) a +ₚ scaleP 2 ((0 :: a) *ₚ g) +ₚ [0,0,0,-1]

private theorem heV_eval (l h : Knot) (τ : ℚ) (hlh : l.1 < h.1)
    (hs : ∀ p ∈ he4ScreenKnots, p.1 ≤ l.1 ∨ h.1 ≤ p.1)
    (r : ℝ) (hl : (l.1 : ℝ) ≤ r) (hh : r ≤ h.1) :
    evalPolyReal (heV l h τ) r =
      potNum 2 ((4 : ℚ) : ℝ) (he4Screen r - τ) r (((4 : ℚ) : ℝ) + r^2) := by
  let t := (r - l.1) / ((h.1 : ℝ) - l.1)
  have hxy : (l.1 : ℝ) < h.1 := Rat.cast_lt.mpr hlh
  have hd := sub_pos.mpr hxy
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : (1-t)*l.1 + t*h.1 = r := by
    unfold t
    field_simp
    ring
  have hi := he4Screen_interpolate l.1 h.1 t hxy.le ht ht' (fun p hp =>
    (hs p hp).imp (fun h => Rat.cast_le.mpr h) (fun h => Rat.cast_le.mpr h))
  rw [he] at hi
  simp only [heV, scaleP, potNum, evAdd, evMul, evScale, evC, ev0]
  push_cast
  rw [he4Screen_cast, he4Screen_cast, hi]
  unfold t
  field_simp
  ring

private def generalV (Z : ℕ) (β τ : ℚ) : Poly :=
  let a := [β,0,1]
  scaleP (-2 * Z * β) a +ₚ scaleP (-2 * τ) (0 :: a) +ₚ [0,0,0,-1]

private theorem generalV_eval (Z : ℕ) (β τ : ℚ) (r : ℝ) :
    evalPolyReal (generalV Z β τ) r = potNum Z β (0 - τ) r (β + r^2) := by
  simp only [generalV, scaleP, potNum, evAdd, evScale, evC, ev0]
  push_cast
  ring

private def tailPoly (β : ℚ) (ell : ℕ) (α A B : ℚ) : Poly :=
  let a := [β,0,1]
  let l : ℚ := ell
  scaleP A (0 :: a) +ₚ scaleP B (0 :: 0 :: a) +ₚ [0,0,0,0,-1] +ₚ
    scaleP (l*(l+1) - α*(α-1)) (a *ₚ a)

private theorem tail_eval {β α A B : ℚ} (ell : ℕ) (r : ℝ) {Z g : ℝ}
    (hA : (A : ℝ) = -2 * Z * β) (hB : (B : ℝ) = 2*g) :
    evalPolyReal (tailPoly β ell α A B) r = tailResidual Z β g r ell α := by
  simp only [tailPoly, scaleP, tailResidual, evAdd, evMul, evScale, evC, ev0, hA, hB]
  push_cast
  ring


theorem he4_riccati_nonneg (s : HeliumDianion.RiccatiCert) (hc : HeliumDianion.RiccatiCertValid s)
    (u : RadialTestReal) (hu : ∀ c ∈ s.cuts, u.val c = 0) :
    0 ≤ radialFormReal 2 4 he4Screen s.ell s.tau u := by
  obtain ⟨⟨hlen, _, hord, hend, hhead, hcuts, hj⟩, hs, ht⟩ := hc
  refine piecewise_riccati_nonneg (by norm_num) he4Screen_continuous s.cuts s.knots s.tailAlpha
    hlen hord ⟨_, hhead⟩ (fun c h => List.mem_map.mpr ⟨_, (hcuts c h).2.2, rfl⟩) hj ?_ ?_ u hu
  · rintro ⟨l,h⟩ hp hlh
    obtain ⟨hk, hh⟩ := hs (l,h) hp
    have h' := ordinary_piece (Z := 2) (τ := s.tau) (S := he4Screen) (β := 4)
      (ell := s.ell) (cuts := s.cuts) (l := l) (h := h) (by norm_num) hlh
      (heV_eval l h s.tau hlh hk) hh
    rw [show ((4 : ℚ) : ℝ) = 4 by norm_num] at h'
    exact h'
  · intro r hr hr0
    have h := ht r hr.le
    change 0 ≤ evalPolyReal (tailPoly 4 s.ell s.tailAlpha (-16) (2 * (-133/20 - s.tau))) r at h
    have hge : (11/2 : ℝ) ≤ r := by
      have he : ((11/2 : ℚ) : ℝ) ≤ r := (Rat.cast_le.mpr hend).trans hr.le
      norm_num at he
      exact he
    apply tail_sound (by norm_num) hr0
    rw [he4Screen_tail r hge]
    rw [tail_eval (Z := 2) (g := -(133/20 : ℝ) - s.tau) s.ell r
      (by norm_num) (by push_cast; ring)] at h
    simpa only [show ((4 : ℚ) : ℝ) = 4 by norm_num] using h

private theorem general_piece {Z : ℕ} {β : ℚ} (s : SecondPeriod.GeneralRiccati.RiccatiCert Z β)
    (hβ : 0 < β) (l h : Knot) (hlh : l.1 < h.1)
    (hc : ∀ r : ℝ, (l.1 : ℝ) ≤ r → r ≤ h.1 →
      0 ≤ SecondPeriod.Bernstein.evalPolyReal
        (SecondPeriod.GeneralRiccati.riccatiSegmentPoly s l h) r) :
    RiccatiPiece (radialPotential Z β (fun _ => 0) s.ell s.tau) s.ell s.cuts l h := by
  unfold SecondPeriod.GeneralRiccati.riccatiSegmentPoly at hc
  simp only [sp_eval, sp_add, sp_mul] at hc
  by_cases hb : (s.reciprocal && decide (1 ≤ l.1)) = true
  · rw [ite_eq_left hb] at hc
    exact inverse_piece (v := generalV Z β s.tau) (Rat.cast_pos.mpr hβ) hlh
      (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2)
      (fun r _ _ => generalV_eval Z β s.tau r) hc
  · rw [ite_eq_right hb] at hc
    exact ordinary_piece (v := generalV Z β s.tau) (Rat.cast_pos.mpr hβ) hlh
      (fun r _ _ => generalV_eval Z β s.tau r) hc

theorem general_riccati_nonneg {Z : ℕ} {β : ℚ} (s : SecondPeriod.GeneralRiccati.RiccatiCert Z β)
    (hc : SecondPeriod.GeneralRiccati.RiccatiCertValid s)
    (u : RadialTestReal) (hu : ∀ c ∈ s.cuts, u.val c = 0) :
    0 ≤ radialFormReal Z β (fun _ => 0) s.ell s.tau u := by
  obtain ⟨⟨hβ, hlen, _, hord, hhead, hcuts, hj⟩, hs, ht⟩ := hc
  refine piecewise_riccati_nonneg (Rat.cast_pos.mpr hβ) continuous_const s.cuts s.knots s.tailAlpha
    hlen hord ⟨_, hhead⟩ (fun c h => List.mem_map.mpr ⟨_, (hcuts c h).2.2, rfl⟩) hj
    (fun p hp hlh => general_piece s hβ p.1 p.2 hlh (hs p hp)) ?_ u hu
  intro r hr hr0
  have h := ht r hr.le
  unfold SecondPeriod.GeneralRiccati.riccatiTailPoly at h
  simp only [sp_eval, sp_add, sp_mul] at h
  change 0 ≤ evalPolyReal (tailPoly β s.ell s.tailAlpha (-2 * Z * β) (-2*s.tau)) r at h
  apply tail_sound (Rat.cast_pos.mpr hβ) hr0
  rw [tail_eval (Z := (Z : ℝ)) (g := 0 - (s.tau : ℝ)) s.ell r
    (by push_cast; rfl) (by push_cast; ring)] at h
  exact h


def radialCutEvaluation (cuts : List ℚ) :
    RadialTestReal →ₗ[ℝ] (Fin cuts.length → ℝ) where
  toFun u i := u.val (cuts.get i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem index_from_cuts {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ}
    (hβ : 0 < β) (hS : Continuous S) (cuts : List ℚ)
    (hc : ∀ u : RadialTestReal, (∀ c ∈ cuts, u.val c = 0) → 0 ≤ radialFormReal Z β S ell τ u) :
    negIndexComplex (radialFormComplex Z β S ell τ) ≤ cuts.length := by
  apply negIndexComplex_le_of_real_kernel (radialFormComplex_eq_add hβ hS) (radialCutEvaluation cuts)
  intro u hu
  apply hc u
  intro c h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact congrFun hu i

theorem he4_riccati_negIndex_le (cert : HeliumDianion.RiccatiCert)
    (h : HeliumDianion.RiccatiCertValid cert) :
    negIndexComplex (radialFormComplex 2 4 he4Screen cert.ell cert.tau) ≤ cert.cuts.length :=
  index_from_cuts (by norm_num) he4Screen_continuous cert.cuts (he4_riccati_nonneg cert h)

theorem general_riccati_negIndex_le {Z : ℕ} {beta : ℚ}
    (cert : SecondPeriod.GeneralRiccati.RiccatiCert Z beta)
    (h : SecondPeriod.GeneralRiccati.RiccatiCertValid cert) :
    negIndexComplex (radialFormComplex Z beta (fun _ => 0) cert.ell cert.tau) ≤ cert.cuts.length :=
  index_from_cuts (Rat.cast_pos.mpr h.1.1) continuous_const cert.cuts
    (general_riccati_nonneg cert h)

private theorem no_cuts {Z β τ : ℝ} {S : ℝ → ℝ} {ell : ℕ} {cuts : List ℚ}
    (hβ : 0 < β) (hS : Continuous S)
    (hc : ∀ u : RadialTestReal, (∀ c ∈ cuts, u.val c = 0) → 0 ≤ radialFormReal Z β S ell τ u)
    (hn : cuts = []) (u : RadialTestComplex) : 0 ≤ radialFormComplex Z β S ell τ u := by
  rw [radialFormComplex_eq_add hβ hS]
  exact add_nonneg (hc _ (by simp [hn])) (hc _ (by simp [hn]))

theorem he4S0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 2 4 he4Screen 0 (-21 / 2) u := by
  have h := no_cuts (by norm_num : (0 : ℝ) < 4) he4Screen_continuous
    (he4_riccati_nonneg he4S0 he4S0_valid) rfl u
  change 0 ≤ radialFormComplex 2 4 he4Screen 0 ((-21 / 2 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

theorem he4S1_negIndex_le :
    negIndexComplex (radialFormComplex 2 4 he4Screen 0 (-771 / 100)) ≤ 1 := by
  have h := he4_riccati_negIndex_le he4S1 he4S1_valid
  change negIndexComplex (radialFormComplex 2 4 he4Screen 0 ((-771 / 100 : ℚ) : ℝ)) ≤
    ((1 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem he4P0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 2 4 he4Screen 1 (-69 / 10) u := by
  have h := no_cuts (by norm_num : (0 : ℝ) < 4) he4Screen_continuous
    (he4_riccati_nonneg he4P0 he4P0_valid) rfl u
  change 0 ≤ radialFormComplex 2 4 he4Screen 1 ((-69 / 10 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

open LithiumDianion

theorem liGe6_S0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 3 (1/2) (fun _ => 0) 0 (-5/2) u := by
  have h := no_cuts (Rat.cast_pos.mpr liGe6_S0_valid.1.1) continuous_const
    (general_riccati_nonneg liGe6_S0 liGe6_S0_valid) rfl u
  change 0 ≤ radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 0
    ((-5 / 2 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

theorem liGe6_S1_negIndex_le :
    negIndexComplex (radialFormComplex 3 (1/2) (fun _ => 0) 0 (-4/5)) ≤ 1 := by
  have h := general_riccati_negIndex_le liGe6_S1 liGe6_S1_valid
  change negIndexComplex (radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 0
    ((-4 / 5 : ℚ) : ℝ)) ≤ ((1 : ℕ) : ℕ∞) at h
  norm_num at h ⊢
  exact h

theorem liGe6_P0_nonneg (u : RadialTestComplex) :
    0 ≤ radialFormComplex 3 (1/2) (fun _ => 0) 1 (-4/5) u := by
  have h := no_cuts (Rat.cast_pos.mpr liGe6_P0_valid.1.1) continuous_const
    (general_riccati_nonneg liGe6_P0 liGe6_P0_valid) rfl u
  change 0 ≤ radialFormComplex ((3 : ℕ) : ℝ) ((1/2 : ℚ) : ℝ) (fun _ => 0) 1
    ((-4 / 5 : ℚ) : ℝ) u at h
  norm_num at h ⊢
  exact h

end
end W4Ionization.Unconditional
