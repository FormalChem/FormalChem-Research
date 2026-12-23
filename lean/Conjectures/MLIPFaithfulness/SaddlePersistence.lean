import Mathlib

/-! Local persistence on a fixed finite-dimensional slice. All operator norms
are induced by the inner product. The two critical values compared below
belong to the continued local branches, with no assumption on path connectivity. -/

noncomputable section
open Metric Set Module
open scoped NNReal RealInnerProductSpace

namespace MLIPFaithfulness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev hessian (V : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient V) x

/-- Pointwise differentiability includes the boundary. Only radial control of
the reference Hessian and the force error at the centre are needed. -/
structure LocalBounds (V W : E → ℝ) (x : E) (R γ L F H : ℝ) : Prop where
  gap : 0 < γ
  lip : 0 ≤ L
  critical : gradient V x = 0
  inverse : ∃ K : E →L[ℝ] E, Function.LeftInverse K (hessian V x) ∧
    Function.Injective K ∧ ‖K‖ ≤ 1 / γ
  smooth : ∀ z ∈ closedBall x R, DifferentiableAt ℝ V z ∧ DifferentiableAt ℝ W z ∧
    DifferentiableAt ℝ (gradient V) z ∧ DifferentiableAt ℝ (gradient W) z
  symmetric : ∀ z ∈ closedBall x R, (hessian V z).toLinearMap.IsSymmetric ∧
    (hessian W z).toLinearMap.IsSymmetric
  variation : ∀ z ∈ closedBall x R, ‖hessian V z - hessian V x‖ ≤ L * ‖z - x‖
  force : ‖gradient W x - gradient V x‖ ≤ F
  curvature : ∀ z ∈ closedBall x R, ‖hessian W z - hessian V z‖ ≤ H

variable {V W : E → ℝ} {x : E} {R γ L F H r : ℝ}

theorem LocalBounds.hessian_error (h : LocalBounds V W x R γ L F H)
    {z : E} (hz : z ∈ closedBall x R) :
    ‖hessian W z - hessian V x‖ ≤ H + L * ‖z - x‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (hessian V z) _).trans
    (add_le_add (h.curvature z hz) (h.variation z hz))

/-- Uniqueness quantifies over *all* critical points of the smaller closed ball. -/
def Continuation (W : E → ℝ) (x : E) (r : ℝ) (y : E) : Prop :=
  y ∈ closedBall x r ∧ gradient W y = 0 ∧
    ∀ z ∈ closedBall x r, gradient W z = 0 → z = y

/-- A1. The quadratic radius condition ensures invariance independently of
the strict contraction condition. This includes a zero-radius ball. -/
theorem saddle_persistence (h : LocalBounds V W x R γ L F H)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hc : H + L * r < γ)
    (hb : F ≤ (γ - H - L * r) * r) :
    ∃ y, Continuation W x r y ∧ ‖y - x‖ ≤ F / (γ - H - L * r) := by
  obtain ⟨K, hleft, hinj, hK⟩ := h.inverse
  have hg := h.gap
  have hx := mem_closedBall_self (x := x) hr
  have sub : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrR
  have hh := (norm_nonneg _).trans (h.curvature x (sub hx))
  have hL := h.lip
  let q : ℝ≥0 := ⟨(H + L * r) / γ, by positivity⟩
  let T (z : E) := z - K (gradient W z)
  have lipT (u v : E) (hu : u ∈ closedBall x r) (hv : v ∈ closedBall x r) :
      dist (T u) (T v) ≤ (q : ℝ) * dist u v := by
    have hmv : ‖gradient W u - gradient W v - hessian V x (u - v)‖ ≤
        (H + L * r) * ‖u - v‖ := by
      apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
        (fun z hz => (h.smooth z (sub hz)).2.2.2) _ hv hu
      intro z hz
      refine (h.hessian_error (sub hz)).trans ?_
      rw [mem_closedBall, dist_eq_norm] at hz
      gcongr
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev]
    have eq : T v - T u = K (gradient W u - gradient W v - hessian V x (u - v)) := by
      rw [map_sub, map_sub, hleft _]
      unfold T
      abel
    rw [eq]
    exact (K.le_opNorm _).trans ((mul_le_mul hK hmv (norm_nonneg _) (by positivity)).trans
      (by change _ ≤ (H + L * r) / γ * _; exact le_of_eq (by ring)))
  have init : dist (T x) x ≤ F / γ := by
    have hf := h.force
    rw [h.critical, sub_zero] at hf
    rw [dist_eq_norm, show T x - x = -K (gradient W x) by unfold T; abel, norm_neg]
    exact (K.le_opNorm _).trans ((mul_le_mul hK hf (norm_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))
  have step (z : E) (hz : z ∈ closedBall x r) :
      dist (T z) x ≤ (q : ℝ) * dist z x + F / γ :=
    (dist_triangle _ (T x) _).trans (add_le_add (lipT z x hz hx) init)
  have maps : MapsTo T (closedBall x r) (closedBall x r) := by
    intro z hz
    apply mem_closedBall.mpr
    have scaled := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) q.property
    refine (step z hz).trans ((add_le_add scaled le_rfl).trans ?_)
    change (H + L * r) / γ * r + F / γ ≤ r
    field_simp
    linarith
  let S := maps.restrict T (closedBall x r) (closedBall x r)
  have con : ContractingWith q S := by
    refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun u v => lipT u v u.property v.property⟩
    change (H + L * r) / γ < 1
    exact (div_lt_one hg).mpr hc
  let a : closedBall x r := ⟨x, hx⟩
  obtain ⟨y, hy, _⟩ := con.exists_fixedPoint a (edist_ne_top _ _)
  have hy' : T y = y := congrArg Subtype.val hy
  have zero : gradient W y = 0 := by
    apply hinj
    rw [map_zero]
    exact sub_eq_self.mp hy'
  refine ⟨y, ⟨y.property, zero, ?_⟩, ?_⟩
  · intro z hz hzero
    have fix : Function.IsFixedPt S ⟨z, hz⟩ := by
      apply Subtype.ext
      change T z = z
      simp [T, hzero]
    exact congrArg Subtype.val (con.fixedPoint_unique' fix hy)
  · have est := step y y.property
    rw [hy', dist_eq_norm] at est
    change ‖(y : E) - x‖ ≤ (H + L * r) / γ * ‖(y : E) - x‖ + F / γ at est
    field_simp at est
    apply (le_div_iff₀ (by linarith : 0 < γ - H - L * r)).mpr
    linarith

theorem saddle_persistence_half (h : LocalBounds V W x R γ L F H)
    (hrR : r ≤ R) (hc : H + L * r ≤ γ / 2) (hb : 2 * F / γ ≤ r) :
    ∃ y, Continuation W x r y ∧ ‖y - x‖ ≤ F / (γ - H - L * r) ∧
      ‖y - x‖ ≤ 2 * F / γ := by
  have hg := h.gap
  have hf := (norm_nonneg _).trans h.force
  have hr : 0 ≤ r := le_trans (by positivity) hb
  have hbudget := (div_le_iff₀ hg).mp hb
  obtain ⟨y, hy, he⟩ := saddle_persistence h hr hrR (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hc hr])
  refine ⟨y, hy, he, he.trans ?_⟩
  rw [div_le_div_iff₀ (by linarith : 0 < γ - H - L * r) hg]
  nlinarith [mul_le_mul_of_nonneg_right hc hf]

/-- A direct radius choice from the force budget. No division by L is
needed, so this also applies to a constant reference Hessian. -/
theorem persistence_of_force_budget (h : LocalBounds V W x R γ L F H)
    (hr : 2 * F / γ ≤ R) (hb : 4 * L * F + 2 * γ * H ≤ γ ^ 2) :
    ∃ y, Continuation W x (2 * F / γ) y ∧ ‖y - x‖ ≤ 2 * F / γ := by
  have hg := h.gap
  have hc : H + L * (2 * F / γ) ≤ γ / 2 := by
    field_simp
    linarith
  obtain ⟨y, hy, _, hd⟩ := saddle_persistence_half h hr hc le_rfl
  exact ⟨y, hy, hd⟩

/-- Signed dimension witnesses together with the spectral margin. -/
structure SplitGap (A : E →L[ℝ] E) (N P : Submodule ℝ E) (γ : ℝ) : Prop where
  dim : finrank ℝ N + finrank ℝ P = finrank ℝ E
  neg : ∀ v ∈ N, ⟪v, A v⟫ ≤ -γ * ‖v‖ ^ 2
  pos : ∀ v ∈ P, γ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫

def NegativeOn (A : E →L[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ v ∈ S, v ≠ 0 → ⟪v, A v⟫ < 0

def PositiveOn (A : E →L[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ v ∈ S, v ≠ 0 → 0 < ⟪v, A v⟫

/-- Inertia via the maximal dimensions of strictly definite subspaces. -/
structure HasInertia (A : E →L[ℝ] E) (k p : ℕ) : Prop where
  symmetric : A.toLinearMap.IsSymmetric
  nondegenerate : Function.Injective A
  negative : ∃ S, NegativeOn A S ∧ finrank ℝ S = k
  positive : ∃ S, PositiveOn A S ∧ finrank ℝ S = p
  neg_max : ∀ S, NegativeOn A S → finrank ℝ S ≤ k
  pos_max : ∀ S, PositiveOn A S → finrank ℝ S ≤ p

variable {A B : E →L[ℝ] E} {N P : Submodule ℝ E}

private theorem signed_rank (hn : NegativeOn A N) (hp : PositiveOn A P) :
    finrank ℝ (N ⊔ P : Submodule ℝ E) = finrank ℝ N + finrank ℝ P := by
  have hd : Disjoint N P := Submodule.disjoint_def.mpr fun v hv hw =>
    by_contra fun h => (hn v hv h).not_ge (hp v hw h).le
  have heq := N.finrank_sup_add_finrank_inf_eq P
  rw [disjoint_iff.mp hd, finrank_bot, add_zero] at heq
  exact heq

theorem SplitGap.inertia (h : SplitGap A N P γ) (hg : 0 < γ)
    (hs : A.toLinearMap.IsSymmetric) : HasInertia A (finrank ℝ N) (finrank ℝ P) := by
  have hn : NegativeOn A N := fun v hv hne =>
    (h.neg v hv).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hg)
      (pow_pos (norm_pos_iff.mpr hne) 2))
  have hp : PositiveOn A P := fun v hv hne =>
    (mul_pos hg (pow_pos (norm_pos_iff.mpr hne) 2)).trans_le (h.pos v hv)
  have dim := h.dim
  refine ⟨hs, ?_, ⟨N, hn, rfl⟩, ⟨P, hp, rfl⟩, ?_, ?_⟩
  · have top := Submodule.eq_top_of_finrank_eq ((signed_rank hn hp).trans dim)
    intro a b hab
    have hz : A (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.mp
      (show a - b ∈ N ⊔ P by rw [top]; trivial)
    rw [← eq, map_add] at hz
    have sym : ⟪u, A v⟫ = ⟪v, A u⟫ := (hs u v).symm.trans (real_inner_comm _ _)
    have heq : ⟪u, A u⟫ = ⟪v, A v⟫ := by
      have hu0 := congrArg (fun z => ⟪u, z⟫) hz
      have hv0 := congrArg (fun z => ⟪v, z⟫) hz
      simp only [inner_add_right, inner_zero_right] at hu0 hv0
      linarith
    have m := h.pos v hv
    have u0 : u = 0 := by
      by_contra hne
      exact (hn u hu hne).not_ge (heq.symm ▸ (le_trans (by positivity) m) : 0 ≤ ⟪u, A u⟫)
    have v0 : v = 0 := by
      by_contra hne
      apply (hp v hv hne).not_ge
      rw [← heq, u0, inner_zero_left]
    exact sub_eq_zero.mp (by rw [← eq, u0, v0, add_zero])
  · intro S hS
    have bound := (S ⊔ P : Submodule ℝ E).finrank_le
    rw [signed_rank hS hp] at bound
    omega
  · intro S hS
    have bound := (N ⊔ S : Submodule ℝ E).finrank_le
    rw [signed_rank hn hS] at bound
    omega

omit [FiniteDimensional ℝ E] in
theorem rayleigh_error (A B : E →L[ℝ] E) (v : E) :
    |⟪v, B v⟫ - ⟪v, A v⟫| ≤ ‖B - A‖ * ‖v‖ ^ 2 := by
  rw [← inner_sub_right, ← sub_apply]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left ((B - A).le_opNorm v) (norm_nonneg v)).trans
      (le_of_eq (by ring)))

/-- A2. The same subspaces retain a quantitative margin. The strict inequality
excludes null directions, even if the eigenspaces have rotated. -/
theorem morse_index_preserved (h : SplitGap A N P γ)
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric)
    (he : ‖B - A‖ < γ) :
    HasInertia A (finrank ℝ N) (finrank ℝ P) ∧ HasInertia B (finrank ℝ N) (finrank ℝ P) ∧
      SplitGap B N P (γ - ‖B - A‖) := by
  have shift : SplitGap B N P (γ - ‖B - A‖) := by
    refine ⟨h.dim, ?_, ?_⟩
    · intro v hv
      linarith [(abs_le.mp (rayleigh_error A B v)).2, h.neg v hv]
    · intro v hv
      linarith [(abs_le.mp (rayleigh_error A B v)).1, h.pos v hv]
  exact ⟨h.inertia ((norm_nonneg _).trans_lt he) ha, shift.inertia (sub_pos.mpr he) hb, shift⟩

theorem first_order_saddle (h : LocalBounds V W x R γ L F H)
    (hrR : r ≤ R) (hc : H + L * r ≤ γ / 2) (hb : 2 * F / γ ≤ r)
    (hs : SplitGap (hessian V x) N P γ) (hn : finrank ℝ N = 1) :
    ∃ y, Continuation W x r y ∧ ‖y - x‖ ≤ 2 * F / γ ∧
      ‖hessian W y - hessian V x‖ ≤ H + L * ‖y - x‖ ∧
      HasInertia (hessian W y) 1 (finrank ℝ E - 1) := by
  obtain ⟨y, hy, _, hd⟩ := saddle_persistence_half h hrR hc hb
  have hyR := closedBall_subset_closedBall hrR hy.1
  have hess := h.hessian_error hyR
  have hdist := mem_closedBall.mp hy.1
  rw [dist_eq_norm] at hdist
  have he : ‖hessian W y - hessian V x‖ < γ :=
    hess.trans_lt ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist h.lip)).trans_lt
      (hc.trans_lt (half_lt_self h.gap)))
  have hx := mem_closedBall_self (x := x) (((norm_nonneg _).trans hdist).trans hrR)
  have hi := (morse_index_preserved hs (h.symmetric x hx).1 (h.symmetric y hyR).2 he).2.1
  have dim := hs.dim
  rw [hn, show finrank ℝ P = finrank ℝ E - 1 by omega] at hi
  exact ⟨y, hy, hd, hess, hi⟩

variable {G D : ℝ}

/-- Radial gradient bound implied by a Lipschitz gradient at a stationary centre. -/
def EnergyBounds (V W : E → ℝ) (x : E) (R G D : ℝ) : Prop :=
  ∀ z ∈ closedBall x R, |W z - V z| ≤ D ∧ ‖gradient V z‖ ≤ G * ‖z - x‖

/-- The comparison parabola integrates the linear growth of the derivative
along the segment, retaining the factor 1/2. -/
theorem stationary_value_error (h : LocalBounds V W x R γ L F H)
    (e : EnergyBounds V W x R G D) {y : E} (hy : y ∈ closedBall x R) :
    |W y - V x| ≤ D + G / 2 * ‖y - x‖ ^ 2 := by
  let v := y - x
  let p (t : ℝ) := x + t • v
  have hv : ‖v‖ ≤ R := by simpa [v, dist_eq_norm] using mem_closedBall.mp hy
  have len (t : ℝ) (ht : 0 ≤ t) : ‖p t - x‖ = t * ‖v‖ := by
    simp [p, norm_smul, abs_of_nonneg ht]
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, len t ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => V (p s) - V x) ⟪gradient V (p t), v⟫ t := by
    have path : HasDerivAt p v t := by
      simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (((h.smooth _ (mem t ht)).1.hasGradientAt.hasFDerivAt.comp_hasDerivAt
      t path).sub_const (V x))
  have parabola (t : ℝ) : HasDerivAt (fun s : ℝ => G / 2 * ‖v‖ ^ 2 * s ^ 2)
      (G * (t * ‖v‖) * ‖v‖) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (G / 2 * ‖v‖ ^ 2) using 1
    ring
  have bound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖⟪gradient V (p t), v⟫‖ ≤ G * (t * ‖v‖) * ‖v‖ := by
    rw [Real.norm_eq_abs, ← len t ht.1]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (e _ (mem t (Ico_subset_Icc_self ht))).2 (norm_nonneg _))
  have est := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [p]) parabola bound (right_mem_Icc.mpr zero_le_one)
  have val : |V y - V x| ≤ G / 2 * ‖y - x‖ ^ 2 := by
    simpa [p, v, Real.norm_eq_abs] using est
  exact (abs_sub_le (W y) (V y) (V x)).trans (add_le_add (e y hy).1 val)

variable {u : E} {R' γ' L' H' r' : ℝ}

/-- A3 with the actual displacements. -/
theorem barrier_error (h : LocalBounds V W x R γ L F H)
    (h' : LocalBounds V W u R' γ' L' F H')
    (e : EnergyBounds V W x R G D) (e' : EnergyBounds V W u R' G D)
    {y w : E} (hy : y ∈ closedBall x R) (hw : w ∈ closedBall u R') :
    |(W y - W w) - (V x - V u)| ≤ 2 * D + G / 2 * (‖y - x‖ ^ 2 + ‖w - u‖ ^ 2) := by
  rw [show W y - W w - (V x - V u) = W y - V x - (W w - V u) by ring]
  refine (abs_sub _ _).trans ?_
  linarith [stationary_value_error h e hy, stationary_value_error h' e' hw]

/-- A3 for the two unique continuations, with independent radii, gaps and
Hessian budgets. Only reference quantities enter the final bound. -/
theorem barrier_error_closed (h : LocalBounds V W x R γ L F H)
    (h' : LocalBounds V W u R' γ' L' F H')
    (e : EnergyBounds V W x R G D) (e' : EnergyBounds V W u R' G D) (hg : 0 ≤ G)
    (hr : r ≤ R) (hc : H + L * r ≤ γ / 2) (hb : 2 * F / γ ≤ r)
    (hr' : r' ≤ R') (hc' : H' + L' * r' ≤ γ' / 2) (hb' : 2 * F / γ' ≤ r') :
    ∃ y w, Continuation W x r y ∧ Continuation W u r' w ∧
      |(W y - W w) - (V x - V u)| ≤ 2 * D + 2 * G * F ^ 2 * (γ⁻¹ ^ 2 + γ'⁻¹ ^ 2) := by
  obtain ⟨y, hy, _, dy⟩ := saddle_persistence_half h hr hc hb
  obtain ⟨w, hw, _, dw⟩ := saddle_persistence_half h' hr' hc' hb'
  refine ⟨y, w, hy, hw, (barrier_error h h' e e' (closedBall_subset_closedBall hr hy.1)
    (closedBall_subset_closedBall hr' hw.1)).trans ?_⟩
  calc
    _ ≤ 2 * D + G / 2 * ((2 * F / γ) ^ 2 + (2 * F / γ') ^ 2) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

end MLIPFaithfulness
