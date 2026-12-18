import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Chemlib.Dynamics.Flow

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.LyapunovInstability

open Set Filter Metric
open scoped Topology NNReal

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/-- The library's forward solution predicate transported through Euclidean coordinates. -/
abbrev IsEuclideanForwardSolution (F : E → E) (u₀ : E) (u : ℝ → E) : Prop :=
  let e := EuclideanSpace.equiv ι ℝ
  Chemlib.Dynamics.IsGlobalForwardSolution (e ∘ F ∘ e.symm) (e u₀) (e ∘ u)

theorem isEuclideanForwardSolution_iff {F : E → E} {u₀ : E} {u : ℝ → E} :
    IsEuclideanForwardSolution F u₀ u ↔
      u 0 = u₀ ∧ ∀ t ≥ 0, HasDerivWithinAt u (F (u t)) (Ici 0) t := by
  let e := EuclideanSpace.equiv ι ℝ
  change Chemlib.Dynamics.IsGlobalForwardSolution
    (e ∘ F ∘ e.symm) (e u₀) (e ∘ u) ↔ _
  rw [Chemlib.Dynamics.isGlobalForwardSolution_iff_ici]
  constructor
  · intro h
    refine ⟨e.injective h.1, fun t ht => ?_⟩
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h.2 t ht)
    simpa only [Function.comp_apply, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd
  · rintro ⟨h₀, hu⟩
    refine ⟨congrArg e h₀, fun t ht => ?_⟩
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd

private theorem segment_dist_le
    {G : E → E} {L : ℝ≥0} (hL : LipschitzWith L G)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → E}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (G (u t)) (Icc 0 T) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (G (v t)) (Icc 0 T) t) :
    dist (u T) (v T) ≤ dist (u 0) (v 0) * Real.exp (L * T) := by
  have rightDerivative {w : ℝ → E}
      (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (G (w t)) (Icc 0 T) t)
      (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt w (G (w t)) (Ici t) t :=
    (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  simpa only [sub_zero] using
    dist_le_of_trajectories_ODE (v := fun _ => G) (fun _ => hL)
      (fun t ht => (hu t ht).continuousWithinAt) (rightDerivative hu)
      (fun t ht => (hv t ht).continuousWithinAt) (rightDerivative hv)
      le_rfl T ⟨hT, le_rfl⟩

private theorem reverse_segment {G : E → E} {T : ℝ} {u : ℝ → E}
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (G (u t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => u (T - s))
      (-G (u (T - t))) (Icc 0 T) t := by
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  intro t ht
  have hd := (hu (T - t) (hmaps ht)).scomp t
    ((hasDerivAt_id t).const_sub T).hasDerivWithinAt hmaps
  simpa only [id, Function.comp_def, neg_smul, one_smul] using hd

/-- A prescribed ball of initial values sends an open neighborhood onto a neighborhood
of the reference endpoint. The inverse curves only need to solve the cutoff equation. -/
private theorem flow_reaches_ball {G : E → E} {L : ℝ≥0}
    (hL : LipschitzWith L G) (hbound : ∃ M : ℝ, ∀ z, ‖G z‖ ≤ M)
    {Ω : Set E} {X : Ω → ℝ → E}
    (hX₀ : ∀ a, X a 0 = a.val)
    (hX : ∀ a : Ω, ∀ t ≥ 0, HasDerivWithinAt (X a) (G (X a t)) (Ici 0) t)
    {x₀ : Ω} {r : ℝ} (hr : 0 < r) (hrΩ : ball x₀.val r ⊆ Ω)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ η > 0, ∀ w ∈ ball (X x₀ T) η, ∃ a : Ω, a.val ∈ ball x₀.val r ∧ X a T = w := by
  by_cases hT₀ : T = 0
  · subst T
    refine ⟨r, hr, fun w hw => ?_⟩
    rw [hX₀] at hw
    exact ⟨⟨w, hrΩ hw⟩, hw, hX₀ _⟩
  have hseg (a : Ω) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (X a) (G (X a t)) (Icc 0 T) t :=
    (hX a t ht.1).mono fun _ hs => hs.1
  let η := r * Real.exp (-(L * T)) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, fun w hw => ?_⟩
  have hneg : LipschitzWith L (fun z => -G z) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_neg_neg] using hL.dist_le_mul a b
  obtain ⟨M, hM⟩ := hbound
  let m : ℝ≥0 := ⟨M, (norm_nonneg (G w)).trans (hM w)⟩
  let n : ℝ≥0 := ⟨T, hT⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hpic : IsPicardLindelof (fun _ z => -G z) t₀ w (m * n) 0 m L :=
    IsPicardLindelof.of_time_independent (fun z _ => by
      change ‖-G z‖ ≤ M
      simpa only [norm_neg] using hM z)
      hneg.lipschitzOnWith (by
        change (m : ℝ) * max (T - 0) (0 - 0) ≤ ((m * n : ℝ≥0) : ℝ) - 0
        simp only [sub_zero, max_eq_left hT, NNReal.coe_mul]
        exact le_rfl)
  obtain ⟨y, hy₀, hy⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hclose := segment_dist_le hneg hT hy (reverse_segment (hseg x₀))
  change dist (y T) (X x₀ (T - T)) ≤
    dist (y 0) (X x₀ (T - 0)) * Real.exp (L * T) at hclose
  rw [sub_self, sub_zero, hX₀, hy₀] at hclose
  have hrad : y T ∈ ball x₀.val r := by
    apply mem_ball.mpr
    calc
      dist (y T) x₀.val ≤ dist w (X x₀ T) * Real.exp (L * T) := hclose
      _ < η * Real.exp (L * T) :=
        mul_lt_mul_of_pos_right (mem_ball.mp hw) (Real.exp_pos _)
      _ = r / 2 := by
        dsimp [η]
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ < r := half_lt_self hr
  let a : Ω := ⟨y T, hrΩ hrad⟩
  have hyrev (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => y (T - s)) (G (y (T - t))) (Icc 0 T) t := by
    simpa only [neg_neg] using reverse_segment (G := fun z => -G z) hy t ht
  have heq := segment_dist_le hL hT (hseg a) hyrev
  change dist (X a T) (y (T - T)) ≤ dist (X a 0) (y (T - 0)) * Real.exp (L * T) at heq
  rw [sub_self, sub_zero, hy₀, hX₀, show a.val = y T from rfl, dist_self, zero_mul] at heq
  exact ⟨a, hrad, dist_le_zero.mp heq⟩

/-- Baire's theorem gives a common entry time into the closed ball on an open set
of initial conditions. -/
private theorem uniform_entry_ball {Ω : Set E} {uStar : E} {δ : ℝ}
    (hδ : 0 < δ) (hδΩ : closedBall uStar δ ⊆ Ω)
    {X : Ω → ℝ → E}
    (hcont : ∀ t ≥ 0, Continuous (fun a : Ω => X a t))
    (hlim : ∀ a : Ω, Tendsto (X a) atTop (𝓝 uStar)) :
    ∃ (N : ℕ) (x₀ : Ω) (r : ℝ), 0 < r ∧ ball x₀.val r ⊆ Ω ∧
      ∀ a : Ω, a.val ∈ ball x₀.val r → ∀ t ≥ (N : ℝ), X a t ∈ closedBall uStar δ := by
  let B := closedBall uStar (δ / 2)
  have hsmall : δ / 2 ≤ δ := half_le_self hδ.le
  let toΩ (a : B) : Ω := ⟨a.val, hδΩ (closedBall_subset_closedBall hsmall a.property)⟩
  have htoΩ : Continuous toΩ := continuous_subtype_val.subtype_mk _
  let K (n : ℕ) : Set B := ⋂ (t : ℝ) (_ : (n : ℝ) ≤ t),
    (fun a : B => X (toΩ a) t) ⁻¹' closedBall uStar δ
  have hK (n : ℕ) (a : B) :
      a ∈ K n ↔ ∀ t ≥ (n : ℝ), X (toΩ a) t ∈ closedBall uStar δ := by
    simp only [K, mem_iInter, mem_preimage]
  have hclosed (n : ℕ) : IsClosed (K n) := by
    exact isClosed_iInter fun t => isClosed_iInter fun ht =>
      isClosed_closedBall.preimage ((hcont t ((Nat.cast_nonneg n : (0 : ℝ) ≤ n).trans ht)).comp htoΩ)
  have hcover : ⋃ n, K n = univ := by
    refine eq_univ_of_forall fun a => ?_
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp (hlim (toΩ a)) δ hδ
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact mem_iUnion.mpr ⟨n, (hK n a).mpr fun t ht => mem_closedBall.mpr (hs t (hn.trans ht)).le⟩
  let : CompleteSpace B := (isClosed_closedBall (x := uStar) (ε := δ / 2)).isComplete.completeSpace_coe
  have hdense := dense_iUnion_interior_of_closed hclosed hcover
  let U : Set B := (fun a : B => a.val) ⁻¹' ball uStar (δ / 2)
  have hU : IsOpen U :=
    (isOpen_ball : IsOpen (ball uStar (δ / 2))).preimage
      (continuous_subtype_val : Continuous (fun a : B => a.val))
  let center : B := ⟨uStar, mem_closedBall_self (half_pos hδ).le⟩
  have hU₀ : U.Nonempty := by
    refine ⟨center, ?_⟩
    change uStar ∈ ball uStar (δ / 2)
    exact mem_ball_self (half_pos hδ)
  obtain ⟨a, ha, haU⟩ := hdense.exists_mem_open hU hU₀
  obtain ⟨N, haN⟩ := mem_iUnion.mp ha
  obtain ⟨r₁, hr₁, hrel⟩ := Metric.isOpen_iff.mp isOpen_interior a haN
  have haBall : a.val ∈ ball uStar (δ / 2) := haU
  obtain ⟨r₂, hr₂, hamb⟩ := Metric.isOpen_iff.mp isOpen_ball a.val haBall
  let r := min r₁ r₂
  have hrB : ball a.val r ⊆ B :=
    (ball_subset_ball (min_le_right _ _)).trans (hamb.trans ball_subset_closedBall)
  refine ⟨N, toΩ a, r, lt_min hr₁ hr₂,
    fun z hz => hδΩ (closedBall_subset_closedBall hsmall (hrB hz)), ?_⟩
  intro b hb
  let b' : B := ⟨b.val, hrB hb⟩
  have hb' : b' ∈ interior (K N) := hrel <| mem_ball.mpr
    ((mem_ball.mp hb).trans_le (min_le_left _ _))
  exact (hK N b').mp (interior_subset hb')

private theorem quadratic_growth_contradiction {F : E → E} {J P : E →L[ℝ] E}
    {uStar : E} {δ α : ℝ}
    (hα : 0 < α)
    (hPsym : ∀ x y : E, inner ℝ x (P y) = inner ℝ (P x) y)
    (hCoerc : ∀ y : E, α * ‖y‖ ^ 2 ≤ 2 * inner ℝ y (P (J y)))
    (hrem : ∀ x ∈ closedBall uStar δ, ∀ y ∈ closedBall uStar δ,
      ‖(F y - J y) - (F x - J x)‖ ≤ α / (4 * (‖P‖ + 1)) * ‖y - x‖)
    {u₁ u₂ : ℝ → E}
    (hd₁ : ∀ t ≥ 0, HasDerivWithinAt u₁ (F (u₁ t)) (Ici 0) t)
    (hd₂ : ∀ t ≥ 0, HasDerivWithinAt u₂ (F (u₂ t)) (Ici 0) t)
    (hb₁ : ∀ t ≥ 0, u₁ t ∈ closedBall uStar δ)
    (hb₂ : ∀ t ≥ 0, u₂ t ∈ closedBall uStar δ)
    (hpos : 0 < inner ℝ (u₂ 0 - u₁ 0) (P (u₂ 0 - u₁ 0))) : False := by
  let A := ‖P‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hP (x : E) : ‖P x‖ ≤ A * ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (norm_nonneg x))
  let z (t : ℝ) := u₂ t - u₁ t
  let d (t : ℝ) := F (u₂ t) - F (u₁ t)
  let q (t : ℝ) := inner ℝ (z t) (P (z t))
  let dq (t : ℝ) := 2 * inner ℝ (z t) (P (d t))
  have hqd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt q (dq t) (Ici 0) t := by
    have hz : HasDerivWithinAt z (d t) (Ici 0) t := (hd₂ t ht).sub (hd₁ t ht)
    have hPz := P.hasFDerivAt.comp_hasDerivWithinAt t hz
    have hd := hz.inner ℝ hPz
    change HasDerivWithinAt q (inner ℝ (z t) (P (d t)) + inner ℝ (d t) (P (z t)))
      (Ici 0) t at hd
    have hsym : inner ℝ (d t) (P (z t)) = inner ℝ (z t) (P (d t)) :=
      (hPsym _ _).trans (real_inner_comm _ _)
    rwa [hsym, ← two_mul] at hd
  have hdq (t : ℝ) (ht : 0 ≤ t) : α / 2 * ‖z t‖ ^ 2 ≤ dq t := by
    let e := (F (u₂ t) - J (u₂ t)) - (F (u₁ t) - J (u₁ t))
    have he : ‖e‖ ≤ α / (4 * A) * ‖z t‖ := hrem _ (hb₁ t ht) _ (hb₂ t ht)
    have hde : d t = J (z t) + e := by
      dsimp only [d, z, e]
      rw [map_sub]
      abel
    have herr : |inner ℝ (z t) (P e)| ≤ α / 4 * ‖z t‖ ^ 2 := by
      calc
        |inner ℝ (z t) (P e)| ≤ ‖z t‖ * ‖P e‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖z t‖ * (A * (α / (4 * A) * ‖z t‖)) :=
          mul_le_mul_of_nonneg_left
            ((hP e).trans (mul_le_mul_of_nonneg_left he hA.le)) (norm_nonneg _)
        _ = α / 4 * ‖z t‖ ^ 2 := by field_simp
    have hlower := (neg_abs_le (inner ℝ (z t) (P e))).trans' (neg_le_neg herr)
    dsimp only [dq]
    rw [hde, map_add, inner_add_right]
    linarith only [hCoerc (z t), hlower]
  have hqbound (t : ℝ) : q t ≤ A * ‖z t‖ ^ 2 := by
    calc
      q t ≤ ‖z t‖ * ‖P (z t)‖ := real_inner_le_norm _ _
      _ ≤ ‖z t‖ * (A * ‖z t‖) := mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _)
      _ = A * ‖z t‖ ^ 2 := by ring
  have hmon (c : ℝ) (hc : ∀ t ≥ 0, c ≤ dq t) :
      MonotoneOn (fun t => q t - c * t) (Ici 0) := by
    have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt (fun s => q s - c * s) (dq t - c) (Ici 0) t := by
      change HasDerivWithinAt (q - fun s => c * s) (dq t - c) (Ici 0) t
      simpa only [id, mul_one] using
        (hqd t ht).sub ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    exact fun t ht => sub_nonneg.mpr (hc t (interior_subset ht))
  have hq₀ (t : ℝ) (ht : 0 ≤ t) : q 0 ≤ q t := by
    have hm := hmon 0 (fun s hs => (by positivity : 0 ≤ α / 2 * ‖z s‖ ^ 2).trans (hdq s hs))
    simpa only [zero_mul, sub_zero] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  let c := α / 2 * (q 0 / A)
  have hc : 0 < c := mul_pos (half_pos hα) (div_pos hpos hA)
  have hc' (t : ℝ) (ht : 0 ≤ t) : c ≤ dq t := by
    have hrat : q 0 / A ≤ ‖z t‖ ^ 2 := (div_le_iff₀' hA).2 ((hq₀ t ht).trans (hqbound t))
    exact (mul_le_mul_of_nonneg_left hrat (half_pos hα).le).trans (hdq t ht)
  let T := A * (2 * δ) ^ 2 / c + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hincrease : q 0 ≤ q T - c * T := by
    simpa only [mul_zero, sub_zero] using
      hmon c hc' (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  have hnorm : ‖z T‖ ≤ 2 * δ := by
    change ‖u₂ T - u₁ T‖ ≤ _
    rw [← dist_eq_norm]
    calc
      dist (u₂ T) (u₁ T) ≤ dist (u₂ T) uStar + dist (uStar) (u₁ T) := dist_triangle _ _ _
      _ ≤ 2 * δ := by
        rw [dist_comm uStar (u₁ T), two_mul]
        exact add_le_add (mem_closedBall.mp (hb₂ T hT)) (mem_closedBall.mp (hb₁ T hT))
  have hupper : q T ≤ A * (2 * δ) ^ 2 := by
    refine (hqbound T).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hT' : c * T = A * (2 * δ) ^ 2 + c := by
    dsimp [T]
    rw [mul_add, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
  change 0 < q 0 at hpos
  linarith only [hpos, hc, hincrease, hupper, hT']

end

/-- A coercive derivative of a quadratic form with a positive direction precludes
convergence of every forward trajectory in a bounded open invariant region. -/
theorem exists_nonconvergent_of_lyapunov_clm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Ω : Set (EuclideanSpace ℝ ι)}
    {uStar : EuclideanSpace ℝ ι}
    {J P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ 1 F)
    (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    (huStar_mem : uStar ∈ Ω)
    (hEq : F uStar = 0)
    (hDeriv : HasFDerivAt F J uStar)
    (hFlow : ∀ u₀ ∈ Ω, ∃ u : ℝ → EuclideanSpace ℝ ι,
      IsEuclideanForwardSolution F u₀ u ∧ ∀ t ≥ 0, u t ∈ Ω)
    (hPsym : ∀ x y : EuclideanSpace ℝ ι, inner ℝ x (P y) = inner ℝ (P x) y)
    (hCoerc : ∃ α : ℝ, 0 < α ∧ ∀ y : EuclideanSpace ℝ ι,
      α * ‖y‖ ^ 2 ≤ 2 * inner ℝ y (P (J y)))
    (hPos : ∃ v : EuclideanSpace ℝ ι, 0 < inner ℝ v (P v)) :
    ∃ u₀ ∈ Ω, ∃ u : ℝ → EuclideanSpace ℝ ι,
      IsEuclideanForwardSolution F u₀ u ∧
      (∀ t ≥ 0, u t ∈ Ω) ∧
      ¬ Filter.Tendsto u Filter.atTop (nhds uStar) := by
  classical
  have _hEquilibrium := hEq
  let E := EuclideanSpace ℝ ι
  obtain ⟨α, hα, hCoerc⟩ := hCoerc
  obtain ⟨v, hv⟩ := hPos
  let ε := α / (4 * (‖P‖ + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let D (x : E) := fderiv ℝ F x - J
  have hD : Continuous D := (hF.continuous_fderiv one_ne_zero).sub continuous_const
  have hD₀ : D uStar = 0 := sub_eq_zero.mpr hDeriv.fderiv
  have hnear : Ω ∩ D ⁻¹' ball 0 ε ∈ 𝓝 uStar :=
    (hΩ_open.inter (isOpen_ball.preimage hD)).mem_nhds
      ⟨huStar_mem, by change D uStar ∈ ball 0 ε; rw [hD₀]; exact mem_ball_self hε⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hδsub : closedBall uStar δ ⊆ Ω ∩ D ⁻¹' ball 0 ε :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hρsub
  have hδΩ : closedBall uStar δ ⊆ Ω := hδsub.trans inter_subset_left
  have hrem (x : E) (hx : x ∈ closedBall uStar δ) (y : E) (hy : y ∈ closedBall uStar δ) :
      ‖(F y - J y) - (F x - J x)‖ ≤ ε * ‖y - x‖ := by
    apply (convex_closedBall uStar δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := D) _ _ hx hy
    · intro p _
      exact (((hF.differentiable one_ne_zero p).hasFDerivAt).sub J.hasFDerivAt).hasFDerivWithinAt
    · intro p hp
      have hpε : D p ∈ ball 0 ε := (hδsub hp).2
      exact (by simpa only [mem_ball, dist_zero_right] using hpε : ‖D p‖ < ε).le
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hΩ_bdd.closure
  let R := max R₀ 1
  let bump : ContDiffBump (0 : E) :=
    ⟨R, R + 1, zero_lt_one.trans_le (le_max_right _ _), by linarith⟩
  let G (z : E) := bump z • F z
  have hGF (z : E) (hz : z ∈ Ω) : G z = F z := by
    have hzR := closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ (subset_closure hz))
    have hb : bump z = 1 := bump.one_of_mem_closedBall hzR
    simp [G, hb]
  have hGc : ContDiff ℝ 1 G := bump.contDiff.smul hF
  have hGcs : HasCompactSupport G := bump.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGcs hGc one_ne_zero
  have hbound := hGcs.exists_bound_of_continuous hGc.continuous

  have hex (a : Ω) : ∃ u : ℝ → E, IsEuclideanForwardSolution F a.val u ∧
      ∀ t ≥ 0, u t ∈ Ω := hFlow a.val a.property
  choose X hX hXΩ using hex
  have hXF (a : Ω) := isEuclideanForwardSolution_iff.mp (hX a)
  have hXG (a : Ω) (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (X a) (G (X a t)) (Ici 0) t := by
    rw [hGF _ (hXΩ a t ht)]
    exact (hXF a).2 t ht
  by_contra h
  have hlim (a : Ω) : Tendsto (X a) atTop (𝓝 uStar) := by
    by_contra ha
    exact h ⟨a.val, a.property, X a, hX a, hXΩ a, ha⟩
  have hcont (t : ℝ) (ht : 0 ≤ t) : Continuous (fun a : Ω => X a t) := by
    let C : ℝ≥0 := ⟨Real.exp (L * t), (Real.exp_pos _).le⟩
    apply (show LipschitzWith C (fun a : Ω => X a t) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hseg (x : Ω) (s : ℝ) (hs : s ∈ Icc 0 t) :=
      (hXG x s hs.1).mono (show Icc 0 t ⊆ Ici 0 from fun _ hst => hst.1)
    change dist (X a t) (X b t) ≤ Real.exp (L * t) * dist a.val b.val
    simpa only [(hXF a).1, (hXF b).1, mul_comm] using segment_dist_le hL ht (hseg a) (hseg b)

  obtain ⟨N, x₀, r, hr, hrΩ, hentry⟩ := uniform_entry_ball hδ hδΩ hcont hlim
  let T : ℝ := N
  have hT : 0 ≤ T := Nat.cast_nonneg N
  let w₀ := X x₀ T
  obtain ⟨η, hη, hreach⟩ := flow_reaches_ball hL hbound (fun a => (hXF a).1) hXG hr hrΩ hT
  have hstay (w : E) (hw : w ∈ ball w₀ η) :
      ∃ u : ℝ → E, u 0 = w ∧
        (∀ t ≥ 0, HasDerivWithinAt u (F (u t)) (Ici 0) t) ∧
        ∀ t ≥ 0, u t ∈ closedBall uStar δ := by
    obtain ⟨a, ha, hwa⟩ := hreach w hw
    refine ⟨fun t => X a (T + t), by simpa using hwa, ?_, ?_⟩
    · intro t ht
      have hadd : MapsTo (fun s : ℝ => T + s) (Ici 0) (Ici 0) := fun s hs => add_nonneg hT hs
      have hd := ((hXF a).2 (T + t) (add_nonneg hT ht)).scomp t
        ((hasDerivAt_id t).const_add T).hasDerivWithinAt hadd
      simpa only [id, Function.comp_def, one_smul] using hd
    · intro t ht
      exact hentry a ha _ (le_add_of_nonneg_right ht)

  let μ := η / (‖v‖ + 1)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hpert : w₀ + μ • v ∈ ball w₀ η := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    calc
      μ * ‖v‖ < μ * (‖v‖ + 1) := by gcongr; linarith
      _ = η := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u₁, hu₁, hd₁, hb₁⟩ := hstay w₀ (mem_ball_self hη)
  obtain ⟨u₂, hu₂, hd₂, hb₂⟩ := hstay (w₀ + μ • v) hpert
  have hpos : 0 < inner ℝ (u₂ 0 - u₁ 0) (P (u₂ 0 - u₁ 0)) := by
    rw [hu₂, hu₁, add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_pos hμ (mul_pos hμ hv)
  exact quadratic_growth_contradiction hα hPsym hCoerc hrem hd₁ hd₂ hb₁ hb₂ hpos

end Conjectures.EnzymeCRNT.LyapunovInstability
