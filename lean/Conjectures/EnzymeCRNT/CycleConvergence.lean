import Chemlib.Kinetics.Network
import Chemlib.Kinetics.MassAction
import Chemlib.Dynamics.Flow
import Conjectures.EnzymeCRNT.CycleNetwork

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.CycleConvergence

open Chemlib.Kinetics Chemlib.Dynamics CycleNetwork
open Set Filter Metric
open scoped BigOperators Topology NNReal

noncomputable section

variable {m r : ℕ} {hm : 0 < m} {σ : Fin m → Option (Fin r)}
  {k : Rates (CycleRxn m)} {x₀ xStar : State m r} {x : ℝ → State m r}

local notation "N" => cycleNetwork m r hm σ

private theorem contDiff_field : ContDiff ℝ 1 ((N).massActionVF k) := by
  change ContDiff ℝ 1 (fun u => (N).massActionVF k u)
  simp_rw [ReactionNetwork.massActionVF_eq_sum]
  unfold monomial
  fun_prop

private theorem closedCompatClass_iff (u : State m r) :
    (N).ClosedCompatClass x₀ u ↔
      (∀ s, 0 ≤ u s) ∧ substrateTotal u = substrateTotal x₀ ∧
        ∀ a, enzymeTotal σ u a = enzymeTotal σ x₀ a := by
  rw [ReactionNetwork.ClosedCompatClass, mem_stoichSubspace_iff]
  simp only [substrateTotal, enzymeTotal, Pi.sub_apply, sub_add_sub_comm, Finset.sum_sub_distrib,
    sub_eq_zero]

/-- The nonnegative class is closed and bounded by the conserved totals. -/
theorem closedCompatClass_compact :
    IsCompact {u : State m r | (N).ClosedCompatClass x₀ u} := by
  classical
  have hclosed : IsClosed {u : State m r | (N).ClosedCompatClass x₀ u} := by
    rw [show {u : State m r | (N).ClosedCompatClass x₀ u} =
      (⋂ s : CycleSpecies m r, {u : State m r | 0 ≤ u s}) ∩
      ({u : State m r | substrateTotal u = substrateTotal x₀} ∩
      ⋂ a : Fin r, {u : State m r | enzymeTotal σ u a = enzymeTotal σ x₀ a}) by
        ext u
        simp only [mem_ofPred_eq, closedCompatClass_iff, mem_inter_iff, mem_iInter]]
    refine (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter ?_
    refine (isClosed_eq (by unfold substrateTotal; fun_prop) continuous_const).inter ?_
    exact isClosed_iInter fun a => isClosed_eq (by unfold enzymeTotal; fun_prop) continuous_const
  let B : CycleSpecies m r → ℝ
    | .sub _ | .cmp _ => substrateTotal x₀
    | .enz a => enzymeTotal σ x₀ a
  refine (isCompact_Icc (α := State m r) (a := 0) (b := B)).of_isClosed_subset hclosed ?_
  intro u hu
  obtain ⟨hn, hS, hT⟩ := (closedCompatClass_iff (hm := hm) (σ := σ) u).1 hu
  refine ⟨hn, fun s => ?_⟩
  have hsum (i : Fin m) : u (.sub i) + u (.cmp i) ≤ substrateTotal u :=
    Finset.single_le_sum (fun j _ => add_nonneg (hn (.sub j)) (hn (.cmp j))) (Finset.mem_univ i)
  cases s with
  | sub i => exact (le_add_of_nonneg_right (hn (.cmp i))).trans ((hsum i).trans_eq hS)
  | cmp i => exact (le_add_of_nonneg_left (hn (.sub i))).trans ((hsum i).trans_eq hS)
  | enz a =>
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn (.cmp i))).trans_eq (hT a)

private theorem solution_continuousOn {W : State m r → State m r}
    (sol : IsGlobalForwardSolution W x₀ x) : ContinuousOn x (Ici 0) :=
  fun t ht => (sol.1.2 t ht).continuousWithinAt

/-- Every global solution from a positive point agrees with the positive solution on forward time. -/
theorem solution_posCompatClass (hk : PosRates k) (h₀ : IsPos x₀)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x) :
    ∀ t ≥ 0, (N).PosCompatClass x₀ (x t) := by
  obtain ⟨y, sy, hy⟩ := exists_global_pos_solution m r hm σ k hk x₀ h₀
  intro t ht
  have hs : Icc 0 t ⊆ Ici 0 := fun _ h => h.1
  have cx := (solution_continuousOn sol).mono hs
  have cy := (solution_continuousOn sy).mono hs
  obtain ⟨B, hB⟩ := (isBounded_iff_subset_closedBall (0 : State m r)).1
    ((isCompact_Icc.image_of_continuousOn cx).union (isCompact_Icc.image_of_continuousOn cy)).isBounded
  obtain ⟨L, hL⟩ := (contDiff_field (hm := hm) (σ := σ) (k := k)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 B) (isCompact_closedBall 0 B)
  have he := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => (N).massActionVF k) (s := fun _ => closedBall 0 B)
    (fun _ _ => hL) cx
    (fun u hu => (sol.1.2 u hu.1).mono (Ici_subset_Ici.2 hu.1))
    (fun u hu => hB (Or.inl ⟨u, Ico_subset_Icc_self hu, rfl⟩)) cy
    (fun u hu => (sy.1.2 u hu.1).mono (Ici_subset_Ici.2 hu.1))
    (fun u hu => hB (Or.inr ⟨u, Ico_subset_Icc_self hu, rfl⟩))
    (sol.1.1.trans sy.1.1.symm)
  rw [he ⟨ht, le_rfl⟩]
  exact hy t ht

theorem solution_closedCompatClass_boundedSpeed (hk : PosRates k) (h₀ : IsPos x₀)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x) :
    (∀ t ≥ 0, (N).ClosedCompatClass x₀ (x t)) ∧
      ∃ L : ℝ≥0, (∀ t ≥ 0, ‖(N).massActionVF k (x t)‖ ≤ L) ∧ LipschitzOnWith L x (Ici 0) := by
  have hmem (t : ℝ) (ht : 0 ≤ t) : (N).ClosedCompatClass x₀ (x t) :=
    let h := solution_posCompatClass hk h₀ sol t ht
    ⟨fun s => (h.1 s).le, h.2⟩
  obtain ⟨B, hB⟩ := (closedCompatClass_compact (hm := hm) (σ := σ) (x₀ := x₀)).bddAbove_image
    (contDiff_field (hm := hm) (σ := σ) (k := k)).continuous.norm.continuousOn
  let L : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖(N).massActionVF k (x t)‖ ≤ L :=
    (hB ⟨x t, hmem t ht, rfl⟩).trans (le_max_left _ _)
  refine ⟨hmem, L, hbound, (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht => sol.1.2 t ht) ?_⟩
  intro t ht
  exact hbound t ht

private theorem hasDerivWithinAt_coord (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (s : CycleSpecies m r) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => x u s) ((N).massActionVF k (x t) s) (Ici 0) t := by
  exact hasDerivWithinAt_pi.1 (sol.1.2 t ht) s

/-- A nonzero derivative at a cluster point would force an increase of fixed size
on a short forward or backward interval near arbitrarily late visits to the point. -/
theorem deriv_eq_zero_at_limsup_cluster {E : Type*} [MetricSpace E]
    {u : ℝ → E} {p : E} {g dg : E → ℝ} {L : ℝ≥0}
    (hspeed : LipschitzOnWith L u (Ici 0)) (hp : MapClusterPt p atTop u)
    (hg : ContinuousAt g p) (hdg : ContinuousAt dg p)
    (hd : ∀ t ≥ 0, HasDerivWithinAt (g ∘ u) (dg (u t)) (Ici 0) t)
    (hlim : ∀ ε > 0, ∀ᶠ t in atTop, g (u t) ≤ g p + ε) : dg p = 0 := by
  by_contra hn
  let a := |dg p| / 2
  have ha : 0 < a := half_pos (abs_pos.2 hn)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 hdg a ha
  let τ := δ / (2 * ((L : ℝ) + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hsmall : (L : ℝ) * τ < δ / 2 := by
    dsimp [τ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))]
    nlinarith
  let ε := a * τ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim ε hε)
  have hgnear : ∀ᶠ v in 𝓝 p, g p - ε < g v :=
    hg (Ioi_mem_nhds (by linarith : g p - ε < g p))
  have hball : ∀ᶠ v in 𝓝 p, v ∈ ball p (δ / 2) := ball_mem_nhds p (half_pos hδ)
  obtain ⟨t, ⟨htp, hgt⟩, ht⟩ := (hp.frequently
    (hball.and hgnear)).and_eventually
    (eventually_ge_atTop (max T 1 + τ)) |>.exists
  have ht₀ : 0 < t - τ := by linarith [le_max_right T 1]
  have htT : T ≤ t - τ := by linarith [le_max_left T 1]
  have hclose (s : ℝ) (hs : s ∈ Icc (t - τ) (t + τ)) : |dg (u s) - dg p| < a := by
    rw [← Real.dist_eq]
    apply hnear
    have hs₀ : 0 ≤ s := ht₀.le.trans hs.1
    have hdist : dist s t ≤ τ := by rw [Real.dist_eq, abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hstep := (hspeed.dist_le_mul s hs₀ t (show 0 ≤ t by linarith)).trans
      (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
    exact (dist_triangle (u s) (u t) p).trans_lt (by
      have htp' : dist (u t) p < δ / 2 := htp
      linarith)
  have hslope {s v : ℝ} (hs : 0 < s) (hsv : s < v) :
      ∃ b ∈ Ioo s v, dg (u b) = (g (u v) - g (u s)) / (v - s) := by
    have hdi (b : ℝ) (hb : b ∈ Icc s v) :=
      hd b (hs.le.trans hb.1)
    exact exists_hasDerivAt_eq_slope (g ∘ u) (dg ∘ u) hsv
      (fun b hb => ((hdi b hb).mono (fun c (hc : c ∈ Icc s v) => hs.le.trans hc.1)).continuousWithinAt)
      (fun b hb => (hd b (hs.le.trans hb.1.le)).hasDerivAt (Ici_mem_nhds (hs.trans hb.1)))
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨b, hb, he⟩ := hslope ht₀ (by linarith : t - τ < t)
    have hc := (abs_lt.1 (hclose b ⟨hb.1.le, by linarith [hb.2]⟩)).2
    have hga := hT (t - τ) htT
    dsimp [a] at hc
    rw [abs_of_neg hneg] at hc
    have he' : dg (u b) * τ = g (u t) - g (u (t - τ)) := by
      apply (eq_div_iff hτ.ne').1
      convert he using 2
      ring
    have hmul := mul_lt_mul_of_pos_right (show dg (u b) < -a by dsimp [a]; rw [abs_of_neg hneg]; linarith) hτ
    dsimp [ε] at hga hgt
    have hsize := mul_pos ha hτ
    linarith [hga, hgt, he', hmul, hsize]
  · obtain ⟨b, hb, he⟩ := hslope (by linarith : 0 < t) (by linarith : t < t + τ)
    have hc := (abs_lt.1 (hclose b ⟨by linarith [hb.1], hb.2.le⟩)).1
    have hga := hT (t + τ) (by linarith)
    dsimp [a] at hc
    rw [abs_of_pos hpos] at hc
    have he' : dg (u b) * τ = g (u (t + τ)) - g (u t) := by
      apply (eq_div_iff hτ.ne').1
      convert he using 2
      ring
    have hmul := mul_lt_mul_of_pos_right (show a < dg (u b) by dsimp [a]; rw [abs_of_pos hpos]; linarith) hτ
    dsimp [ε] at hga hgt
    have hsize := mul_pos ha hτ
    linarith [hga, hgt, he', hmul, hsize]

theorem deriv_eq_zero_at_liminf_cluster {E : Type*} [MetricSpace E]
    {u : ℝ → E} {p : E} {g dg : E → ℝ} {L : ℝ≥0}
    (hspeed : LipschitzOnWith L u (Ici 0)) (hp : MapClusterPt p atTop u)
    (hg : ContinuousAt g p) (hdg : ContinuousAt dg p)
    (hd : ∀ t ≥ 0, HasDerivWithinAt (g ∘ u) (dg (u t)) (Ici 0) t)
    (hlim : ∀ ε > 0, ∀ᶠ t in atTop, g p - ε ≤ g (u t)) : dg p = 0 := by
  have h := deriv_eq_zero_at_limsup_cluster (g := fun v => -g v) (dg := fun v => -dg v)
    hspeed hp hg.neg hdg.neg (fun t ht => (hd t ht).neg) (fun ε hε => (hlim ε hε).mono
      (fun t ht => by linarith))
  exact neg_eq_zero.1 h

private theorem prev_closed_all {P : Fin m → Prop} (i : Fin m) (hi : P i)
    (h : ∀ j, P j → P (prevIdx hm j)) : ∀ j, P j := by
  intro j
  by_cases hm₂ : 2 ≤ m
  · let rot := finRotate m
    have hmove (l : Fin m) : rot l ≠ l := by
      apply Equiv.Perm.mem_support.1
      simp [rot, support_finRotate_of_le hm₂]
    have hcycle := (isCycle_finRotate_of_le hm₂).sameCycle (hmove i) (hmove j)
    obtain ⟨n, hn₀, hnmax, hn⟩ := (Equiv.Perm.sameCycle_inv.2 hcycle).exists_pow_eq rot⁻¹
    rw [← hn]
    clear hn hn₀ hnmax
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h _ ih
  · have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    exact he ▸ hi

private theorem enzymeFactor_pos_of_enz {u : State m r} (h : ∀ a, 0 < u (.enz a))
    (i : Fin m) : 0 < enzymeFactor σ u i := by
  unfold enzymeFactor
  cases σ i with
  | none => exact one_pos
  | some a => exact h a

/-- In a class with positive totals, a boundary point has some zero coordinate
whose mass-action derivative is nonzero. -/
private theorem isPos_of_zero_coordinates_stationary (hk : PosRates k) (h₀ : IsPos x₀)
    {p : State m r} (hpc : (N).ClosedCompatClass x₀ p)
    (hzero : ∀ s, p s = 0 → (N).massActionVF k p s = 0) : IsPos p := by
  classical
  obtain ⟨hn, hS, hT⟩ := (closedCompatClass_iff (hm := hm) (σ := σ) p).1 hpc
  have henz (a : Fin r) : 0 < p (.enz a) := by
    by_contra! ha
    have he := le_antisymm ha (hn (.enz a))
    have hz := hzero (.enz a) he
    rw [massActionVF_enz] at hz
    have hflux : ∀ i ∈ Finset.univ.filter (fun i => σ i = some a),
        complexFlux σ k p i = -((k (.unbind i) + k (.cat i)) * p (.cmp i)) := by
      intro i hi
      simp [complexFlux, bindingFlux, enzymeFactor, (Finset.mem_filter.1 hi).2, he]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i => σ i = some a),
        (k (.unbind i) + k (.cat i)) * p (.cmp i) = 0 := by
      rw [Finset.sum_congr rfl hflux, Finset.sum_neg_distrib, neg_neg] at hz
      exact hz
    have hc : ∀ i ∈ Finset.univ.filter (fun i => σ i = some a), p (.cmp i) = 0 := by
      intro i hi
      have hnonneg : ∀ j ∈ Finset.univ.filter (fun j => σ j = some a),
          0 ≤ (k (.unbind j) + k (.cat j)) * p (.cmp j) :=
        fun j _ => mul_nonneg (add_pos (hk _) (hk _)).le (hn (.cmp j))
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum i hi)).resolve_left
        (add_pos (hk _) (hk _)).ne'
    have htotal : 0 < enzymeTotal σ x₀ a :=
      add_pos_of_pos_of_nonneg (h₀ (.enz a)) (Finset.sum_nonneg fun i _ => (h₀ (.cmp i)).le)
    rw [← hT a, enzymeTotal, he, Finset.sum_eq_zero hc, add_zero] at htotal
    exact (lt_irrefl 0) htotal
  have cmp_to_sub (i : Fin m) (hi : p (.cmp i) = 0) : p (.sub i) = 0 := by
    have hz := hzero (.cmp i) hi
    rw [massActionVF_cmp, complexFlux, hi, mul_zero, sub_zero, bindingFlux] at hz
    exact (mul_eq_zero.1 hz).resolve_left (mul_pos (hk _) (enzymeFactor_pos_of_enz henz i)).ne'
  have sub_to_cmp (i : Fin m) (hi : p (.sub i) = 0) : p (.cmp (prevIdx hm i)) = 0 := by
    have hz := hzero (.sub i) hi
    rw [massActionVF_sub, bindingFlux, hi, mul_zero, neg_zero, zero_add] at hz
    have h1 := mul_nonneg (hk (.unbind i)).le (hn (.cmp i))
    have h2 := mul_nonneg (hk (.cat (prevIdx hm i))).le (hn (.cmp (prevIdx hm i)))
    exact (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left (hk _).ne'
  have no_cmp_zero (i : Fin m) (hi : p (.cmp i) = 0) : False := by
    have hall := prev_closed_all (hm := hm) i hi (fun j hj => sub_to_cmp j (cmp_to_sub j hj))
    have htot : 0 < substrateTotal x₀ :=
      Finset.sum_pos (fun j _ => add_pos (h₀ (.sub j)) (h₀ (.cmp j))) ⟨i, Finset.mem_univ i⟩
    rw [← hS, substrateTotal] at htot
    simp only [hall, fun j => cmp_to_sub j (hall j), add_zero, Finset.sum_const_zero, lt_self_iff_false] at htot
  intro s
  cases s with
  | enz a => exact henz a
  | cmp i => exact lt_of_le_of_ne (hn _) (Ne.symm (no_cmp_zero i))
  | sub i => exact lt_of_le_of_ne (hn _) (Ne.symm fun h => no_cmp_zero _ (sub_to_cmp i h))

/-- Joshi–Nguyen Lemma 5.11. A solution in the closed class of a positive equilibrium
is strictly positive at every positive time, including when its initial state is on the boundary. -/
theorem solution_pos_of_closedCompatClass (hk : PosRates k) (hEq : (N).IsPosEquilibrium k xStar)
    (hclosed : ∀ t ≥ 0, (N).ClosedCompatClass xStar (x t))
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x) :
    ∀ t > 0, IsPos (x t) := by
  intro t ht
  apply isPos_of_zero_coordinates_stationary hk hEq.1 (hclosed t ht.le)
  intro s hs
  have hmin : IsLocalMin (fun u => x u s) t := by
    filter_upwards [Ici_mem_nhds ht] with u hu
    exact hs ▸ (hclosed u hu).1 s
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_pi.1 (sol.2 t ht) s)

/-- At positive times the trajectory therefore belongs to the positive compatibility class. -/
theorem solution_posCompatClass_of_closedCompatClass (hk : PosRates k)
    (hEq : (N).IsPosEquilibrium k xStar)
    (hclosed : ∀ t ≥ 0, (N).ClosedCompatClass xStar (x t))
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x) :
    ∀ t > 0, (N).PosCompatClass xStar (x t) :=
  fun t ht => ⟨solution_pos_of_closedCompatClass hk hEq hclosed sol t ht, (hclosed t ht.le).2⟩

/-- A boundary cluster point would force one enzyme total, or the substrate total, to vanish. -/
theorem cycleNetwork_clusterPoint_isPos (hk : PosRates k) (h₀ : IsPos x₀)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    {p : State m r} (hp : MapClusterPt p atTop x) : IsPos p := by
  obtain ⟨hmem, L, _, hspeed⟩ := solution_closedCompatClass_boundedSpeed hk h₀ sol
  have hpc := (closedCompatClass_compact (hm := hm) (σ := σ) (x₀ := x₀)).isClosed.mem_of_mapClusterPt
    hp ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hmem t ht)
  have hzero (s : CycleSpecies m r) (hs : p s = 0) : (N).massActionVF k p s = 0 := by
    refine deriv_eq_zero_at_liminf_cluster (g := fun u : State m r => u s)
      (dg := fun u => (N).massActionVF k u s) hspeed hp (continuous_apply s).continuousAt
      ((continuous_apply s).comp (contDiff_field (hm := hm) (σ := σ) (k := k)).continuous).continuousAt
      (hasDerivWithinAt_coord sol s) ?_
    intro ε hε
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      simpa [hs] using (neg_nonpos.2 hε.le).trans ((hmem t ht).1 s)
  exact isPos_of_zero_coordinates_stationary hk h₀ hpc hzero

private theorem cluster_posCompatClass (hk : PosRates k) (h₀ : IsPos x₀)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    {p : State m r} (hp : MapClusterPt p atTop x) : (N).PosCompatClass x₀ p := by
  have hmem := (solution_closedCompatClass_boundedSpeed hk h₀ sol).1
  have hpc := (closedCompatClass_compact (hm := hm) (σ := σ) (x₀ := x₀)).isClosed.mem_of_mapClusterPt
    hp ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hmem t ht)
  exact ⟨cycleNetwork_clusterPoint_isPos hk h₀ sol hp, hpc.2⟩

/-- An antitone observable converges to its value at any cluster point where it is continuous. -/
private theorem tendsto_of_antitoneOn_cluster {F : State m r → ℝ} {p : State m r}
    (hp : MapClusterPt p atTop x) (hF : ContinuousAt F p)
    (hmono : AntitoneOn (F ∘ x) (Ici 0)) : Tendsto (F ∘ x) atTop (𝓝 (F p)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · apply (eventually_ge_atTop (0 : ℝ)).mono
    intro t ht
    have hnear : ∀ᶠ u in 𝓝 p, b < F u := hF (Ioi_mem_nhds hb)
    obtain ⟨s, hs, hts⟩ := ((hp.frequently hnear).and_eventually (eventually_ge_atTop t)).exists
    exact hs.trans_le (hmono ht (ht.trans hts) hts)
  · have hnear : ∀ᶠ u in 𝓝 p, F u < b := hF (Iio_mem_nhds hb)
    obtain ⟨t, ht, ht₀⟩ := ((hp.frequently hnear).and_eventually (eventually_ge_atTop (0 : ℝ))).exists
    exact (eventually_ge_atTop t).mono fun s hs => (hmono ht₀ (ht₀.trans hs) hs).trans_lt ht

private theorem tendsto_of_cluster_equilibrium (hk : PosRates k) (h₀ : IsPos x₀)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (hStar : (N).PosCompatClass x₀ xStar) (heq : (N).IsPosEquilibrium k xStar)
    (hcluster : ∀ p, MapClusterPt p atTop x → (N).IsPosEquilibrium k p) :
    Tendsto x atTop (𝓝 xStar) := by
  have hmem := (solution_closedCompatClass_boundedSpeed hk h₀ sol).1
  apply (closedCompatClass_compact (hm := hm) (σ := σ) (x₀ := x₀)).tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hmem t ht)
  intro p _ hp
  exact (cycleNetwork_existsUnique_posEquilibrium m r hm σ k hk x₀ h₀).unique
    ⟨cluster_posCompatClass hk h₀ sol hp, hcluster p hp⟩ ⟨hStar, heq⟩

private def netBinding (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) (i : Fin m) : ℝ :=
  bindingFlux σ k u i - k (.unbind i) * u (.cmp i)

private def catalytic (k : Rates (CycleRxn m)) (u : State m r) (i : Fin m) : ℝ :=
  k (.cat i) * u (.cmp i)

private theorem complexFlux_eq (u : State m r) (i : Fin m) :
    complexFlux σ k u i = netBinding σ k u i - catalytic k u i := by
  unfold complexFlux netBinding catalytic
  ring

private theorem sub_field_eq (u : State m r) (i : Fin m) :
    (N).massActionVF k u (.sub i) = catalytic k u (prevIdx hm i) - netBinding σ k u i := by
  rw [massActionVF_sub]
  unfold catalytic netBinding
  ring

private theorem cmp_field_eq (u : State m r) (i : Fin m) :
    (N).massActionVF k u (.cmp i) = netBinding σ k u i - catalytic k u i := by
  rw [massActionVF_cmp, complexFlux_eq]

private theorem enz_field_eq
    (hone : ∀ a : Fin r, (Finset.univ.filter fun i => σ i = some a).card ≤ 1)
    (u : State m r) (i : Fin m) (a : Fin r) (ha : σ i = some a) :
    (N).massActionVF k u (.enz a) = -(netBinding σ k u i - catalytic k u i) := by
  have hi : i ∈ Finset.univ.filter (fun j => σ j = some a) := by simp [ha]
  have hs : Finset.univ.filter (fun j => σ j = some a) = {i} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => (Finset.card_le_one.1 (hone a)) j hj i hi, fun h => h ▸ hi⟩
  rw [massActionVF_enz, hs, Finset.sum_singleton, complexFlux_eq]

private theorem enzymeFactor_continuous (i : Fin m) :
    Continuous (fun u : State m r => enzymeFactor σ u i) := by
  unfold enzymeFactor
  cases σ i <;> simp only [Option.elim_none, Option.elim_some] <;> fun_prop

private def fluxVal (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) : Fin m ⊕ Fin m → ℝ
  | .inl i => netBinding σ k u i
  | .inr i => catalytic k u i

private def bindingCoefficient (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) (i : Fin m) : ℝ :=
  k (.unbind i) + (σ i).elim 0 (fun _ => k (.bind i) * u (.sub i))

private def fluxDeriv (hm : 0 < m) (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) : Fin m ⊕ Fin m → ℝ
  | .inl i =>
    k (.bind i) * enzymeFactor σ u i * (catalytic k u (prevIdx hm i) - netBinding σ k u i) +
      bindingCoefficient σ k u i * (catalytic k u i - netBinding σ k u i)
  | .inr i => k (.cat i) * (netBinding σ k u i - catalytic k u i)

private theorem fluxVal_continuous (j : Fin m ⊕ Fin m) :
    Continuous fun u : State m r => fluxVal σ k u j := by
  cases j with
  | inl i =>
    simp only [fluxVal, netBinding, bindingFlux]
    exact ((continuous_const.mul (enzymeFactor_continuous i)).mul (continuous_apply _)).sub
      (continuous_const.mul (continuous_apply _))
  | inr i => simp only [fluxVal, catalytic]; fun_prop

private theorem fluxDeriv_continuous (j : Fin m ⊕ Fin m) :
    Continuous fun u : State m r => fluxDeriv hm σ k u j := by
  have hb (i : Fin m) : Continuous (fun u : State m r => bindingCoefficient σ k u i) := by
    unfold bindingCoefficient
    cases σ i <;> simp only [Option.elim_none, Option.elim_some] <;> fun_prop
  have hn (i : Fin m) : Continuous (fun u : State m r => netBinding σ k u i) :=
    fluxVal_continuous (.inl i)
  have hc (i : Fin m) : Continuous (fun u : State m r => catalytic k u i) :=
    fluxVal_continuous (σ := σ) (.inr i)
  cases j with
  | inl i =>
    exact ((continuous_const.mul (enzymeFactor_continuous i)).mul
      ((hc (prevIdx hm i)).sub (hn i))).add ((hb i).mul ((hc i).sub (hn i)))
  | inr i => exact continuous_const.mul ((hn i).sub (hc i))

private theorem hasDerivWithinAt_fluxVal
    (hone : ∀ a : Fin r, (Finset.univ.filter fun i => σ i = some a).card ≤ 1)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (j : Fin m ⊕ Fin m) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun v => fluxVal σ k (x v) j) (fluxDeriv hm σ k (x t) j) (Ici 0) t := by
  cases j with
  | inr i =>
    have hc := hasDerivWithinAt_coord sol (.cmp i) t ht
    rw [cmp_field_eq] at hc
    exact hc.const_mul _
  | inl i =>
    have hs := hasDerivWithinAt_coord sol (.sub i) t ht
    have hc := hasDerivWithinAt_coord sol (.cmp i) t ht
    rw [sub_field_eq] at hs
    rw [cmp_field_eq] at hc
    cases ha : σ i with
    | none =>
      have hd := (hs.const_mul (k (.bind i))).sub (hc.const_mul (k (.unbind i)))
      simp only [fluxVal, fluxDeriv, netBinding, bindingFlux, enzymeFactor, ha, Option.elim_none,
        bindingCoefficient, mul_one, add_zero] at hd ⊢
      convert hd using 1
      ring
    | some a =>
      have he := hasDerivWithinAt_coord sol (.enz a) t ht
      rw [enz_field_eq hone _ i a ha] at he
      have hd := ((he.const_mul (k (.bind i))).mul hs).sub (hc.const_mul (k (.unbind i)))
      simp only [fluxVal, fluxDeriv, netBinding, bindingFlux, enzymeFactor, ha, Option.elim_some,
        bindingCoefficient] at hd ⊢
      convert hd using 1
      ring

private theorem bindingCoefficient_pos (hk : PosRates k) {u : State m r} (hu : IsPos u)
    (i : Fin m) : 0 < bindingCoefficient σ k u i := by
  apply add_pos_of_pos_of_nonneg (hk (.unbind i))
  cases σ i <;> simp only [Option.elim_none, Option.elim_some]
  · exact le_rfl
  · exact mul_nonneg (hk _).le (hu _).le

private def maxFlux (hm : 0 < m) (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (u : State m r) : ℝ :=
  Finset.univ.sup' ⟨Sum.inl (firstIdx hm), Finset.mem_univ _⟩ (fluxVal σ k u)

private theorem le_maxFlux (u : State m r) (j : Fin m ⊕ Fin m) :
    fluxVal σ k u j ≤ maxFlux hm σ k u :=
  Finset.le_sup' _ (Finset.mem_univ j)

private theorem exists_eq_maxFlux (u : State m r) :
    ∃ j, fluxVal σ k u j = maxFlux hm σ k u := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨Sum.inl (firstIdx hm), Finset.mem_univ _⟩ (fluxVal σ k u)
  exact ⟨j, hj.symm⟩

private theorem maxFlux_continuous : Continuous (maxFlux hm σ k) :=
  Continuous.finset_sup'_apply _ fun j _ => fluxVal_continuous j

private theorem fluxDeriv_nonpos_at_max (hk : PosRates k) {u : State m r} (hu : IsPos u)
    {j : Fin m ⊕ Fin m} (hj : fluxVal σ k u j = maxFlux hm σ k u) :
    fluxDeriv hm σ k u j ≤ 0 := by
  cases j with
  | inl i =>
    have h₁ := (le_maxFlux (hm := hm) (σ := σ) (k := k) u (.inr (prevIdx hm i))).trans_eq hj.symm
    have h₂ := (le_maxFlux (hm := hm) (σ := σ) (k := k) u (.inr i)).trans_eq hj.symm
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk _) (enzymeFactor_pos_of_enz (σ := σ) (fun a => hu (.enz a)) i)).le
        (sub_nonpos.2 h₁))
      (mul_nonpos_of_nonneg_of_nonpos (bindingCoefficient_pos hk hu i).le (sub_nonpos.2 h₂))
  | inr i =>
    have h₁ := (le_maxFlux (hm := hm) (σ := σ) (k := k) u (.inl i)).trans_eq hj.symm
    exact mul_nonpos_of_nonneg_of_nonpos (hk _).le (sub_nonpos.2 h₁)

private theorem antitoneOn_maxFlux (hk : PosRates k)
    (hone : ∀ a : Fin r, (Finset.univ.filter fun i => σ i = some a).card ≤ 1)
    (h₀ : IsPos x₀) (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x) :
    AntitoneOn (maxFlux hm σ k ∘ x) (Ici 0) := by
  intro s hs t ht hst
  by_contra! h
  change maxFlux hm σ k (x s) < maxFlux hm σ k (x t) at h
  have hst' : s < t := lt_of_le_of_ne hst (fun he => by rw [he] at h; exact (lt_irrefl _) h)
  let ε := (maxFlux hm σ k (x t) - maxFlux hm σ k (x s)) / (2 * (t - s))
  have hε : 0 < ε := div_pos (sub_pos.2 h) (mul_pos two_pos (sub_pos.2 hst'))
  let F (u : ℝ) := maxFlux hm σ k (x u) - ε * (u - s)
  have hF : ContinuousOn F (Icc s t) :=
    ((maxFlux_continuous.comp_continuousOn (solution_continuousOn sol)).sub
      (by fun_prop : ContinuousOn (fun u : ℝ => ε * (u - s)) (Ici 0))).mono
        (fun _ hu => hs.trans hu.1)
  have hinc : F s < F t := by
    have hmul : ε * (t - s) = (maxFlux hm σ k (x t) - maxFlux hm σ k (x s)) / 2 := by
      dsimp [ε]
      field_simp [sub_ne_zero.2 hst'.ne.symm]
    dsimp [F]
    rw [sub_self, mul_zero, sub_zero, hmul]
    linarith
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, hst, le_rfl⟩ hF
  have hsτ : s < τ := lt_of_le_of_ne hτ.1 fun he =>
    (not_lt_of_ge (hmax ⟨hst, le_rfl⟩)) (he ▸ hinc)
  obtain ⟨j, hj⟩ := exists_eq_maxFlux (hm := hm) (σ := σ) (k := k) (x τ)
  let G (u : ℝ) := fluxVal σ k (x u) j - ε * (u - s)
  have hG : IsMaxOn G (Icc s t) τ := by
    intro u hu
    dsimp [G]
    rw [hj]
    exact (sub_le_sub_right (le_maxFlux (x u) j) _).trans (hmax hu)
  have hτ₀ : 0 < τ := hs.trans_lt hsτ
  have hd₀ := hasDerivWithinAt_fluxVal hone sol j τ hτ₀.le
  have hd : HasDerivWithinAt G (fluxDeriv hm σ k (x τ) j - ε) (Icc s t) τ := by
    have hpen := ((hasDerivAt_id τ).sub_const s).const_mul ε
    simpa only [G, mul_one, id_eq] using
      (hd₀.mono (fun u (hu : u ∈ Icc s t) => hs.trans hu.1)).fun_sub hpen.hasDerivWithinAt
  have hseg : segment ℝ τ s ⊆ Icc s t := by
    rw [segment_symm, segment_eq_Icc hsτ.le]
    exact Icc_subset_Icc_right hτ.2
  have hleft := hG.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change (s - τ) * (fluxDeriv hm σ k (x τ) j - ε) ≤ 0 at hleft
  have hj' := fluxDeriv_nonpos_at_max hk (solution_posCompatClass hk h₀ sol τ hτ₀.le).1 hj
  exact (not_lt_of_ge hleft) (mul_pos_of_neg_of_neg (sub_neg.2 hsτ) (by linarith))

private theorem fluxVal_eq_max_of_zero (hk : PosRates k) {u : State m r} (hu : IsPos u)
    (hzero : ∀ j, fluxVal σ k u j = maxFlux hm σ k u → fluxDeriv hm σ k u j = 0) :
    ∀ j, fluxVal σ k u j = maxFlux hm σ k u := by
  let M := maxFlux hm σ k u
  have hinl (i : Fin m) (hi : netBinding σ k u i = M) :
      catalytic k u (prevIdx hm i) = M ∧ catalytic k u i = M := by
    have h₁ : catalytic k u (prevIdx hm i) ≤ M := le_maxFlux u (.inr (prevIdx hm i))
    have h₂ : catalytic k u i ≤ M := le_maxFlux u (.inr i)
    have hp := mul_pos (hk (.bind i)) (enzymeFactor_pos_of_enz (σ := σ) (fun a => hu (.enz a)) i)
    have hq := bindingCoefficient_pos (σ := σ) hk hu i
    have hz := hzero (.inl i) hi
    change k (.bind i) * enzymeFactor σ u i *
      (catalytic k u (prevIdx hm i) - netBinding σ k u i) +
        bindingCoefficient σ k u i * (catalytic k u i - netBinding σ k u i) = 0 at hz
    rw [hi] at hz
    have hn₁ := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.2 h₁)
    have hn₂ := mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.2 h₂)
    exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_left hp.ne'),
      sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_left hq.ne')⟩
  have hinr (i : Fin m) (hi : catalytic k u i = M) : netBinding σ k u i = M := by
    have hz := hzero (.inr i) hi
    change k (.cat i) * (netBinding σ k u i - catalytic k u i) = 0 at hz
    rw [hi] at hz
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (hk _).ne')
  obtain ⟨j, hj⟩ := exists_eq_maxFlux (hm := hm) (σ := σ) (k := k) u
  have hseed : ∃ i, netBinding σ k u i = M := by
    cases j with
    | inl i => exact ⟨i, hj⟩
    | inr i => exact ⟨i, hinr i hj⟩
  obtain ⟨i, hi⟩ := hseed
  have hall := prev_closed_all (hm := hm) i hi (fun l hl => hinr _ (hinl l hl).1)
  intro j
  cases j with
  | inl l => exact hall l
  | inr l => exact (hinl l (hall l)).2

/-- With no enzyme used twice, a maximum flux at a cluster point propagates around the cycle. -/
theorem global_convergence_of_at_most_one_per_enzyme (hk : PosRates k)
    (hone : ∀ a : Fin r, (Finset.univ.filter fun i => σ i = some a).card ≤ 1)
    (h₀ : IsPos x₀) (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (hStar : (N).PosCompatClass x₀ xStar) (heq : (N).IsPosEquilibrium k xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨_, L, _, hspeed⟩ := solution_closedCompatClass_boundedSpeed hk h₀ sol
  have hmono := antitoneOn_maxFlux hk hone h₀ sol
  apply tendsto_of_cluster_equilibrium hk h₀ sol hStar heq
  intro p hp
  have hpos := cycleNetwork_clusterPoint_isPos hk h₀ sol hp
  have hz (j : Fin m ⊕ Fin m) (hj : fluxVal σ k p j = maxFlux hm σ k p) :
      fluxDeriv hm σ k p j = 0 := by
    refine deriv_eq_zero_at_limsup_cluster (g := fun u => fluxVal σ k u j) hspeed hp
      (fluxVal_continuous j).continuousAt (fluxDeriv_continuous j).continuousAt
      (hasDerivWithinAt_fluxVal hone sol j) ?_
    intro ε hε
    rw [hj]
    have hlim := tendsto_of_antitoneOn_cluster hp maxFlux_continuous.continuousAt hmono
    exact (hlim.eventually_le_const (lt_add_of_pos_right _ hε)).mono
      fun t ht => (le_maxFlux (x t) j).trans ht
  have hall := fluxVal_eq_max_of_zero hk hpos hz
  refine isPosEquilibrium_of_flux hm σ k p hpos (maxFlux hm σ k p) (fun i => hall (.inr i)) ?_
  intro i
  rw [complexFlux_eq]
  exact sub_eq_zero.2 ((hall (.inl i)).trans (hall (.inr i)).symm)

private def energySlope (hm : 0 < m) (σ : Fin m → Option (Fin r)) (k : Rates (CycleRxn m))
    (xStar u : State m r) : ℝ :=
  ∑ s, (cycleNetwork m r hm σ).massActionVF k u s * Real.log (u s / xStar s)

private theorem energySlope_continuousAt {u : State m r} (hStar : IsPos xStar) (hu : IsPos u) :
    ContinuousAt (energySlope hm σ k xStar) u := by
  unfold energySlope
  apply tendsto_finsetSum
  intro s _
  have hr : ContinuousAt (fun v : State m r => v s / xStar s) u :=
    (continuous_apply s).continuousAt.div_const _
  have hl : ContinuousAt (fun v : State m r => Real.log (v s / xStar s)) u :=
    hr.log (div_pos (hu s) (hStar s)).ne'
  exact ((continuous_apply s).comp (contDiff_field (hm := hm) (σ := σ) (k := k)).continuous).continuousAt.mul hl

private theorem hasDerivWithinAt_energy (hStar : IsPos xStar)
    (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (t : ℝ) (ht : 0 ≤ t) (hx : IsPos (x t)) :
    HasDerivWithinAt (hornJacksonEnergy xStar ∘ x) (energySlope hm σ k xStar (x t)) (Ici 0) t := by
  show HasDerivWithinAt (fun v => ∑ s, (x v s * (Real.log (x v s / xStar s) - 1) + xStar s))
    (∑ s, (N).massActionVF k (x t) s * Real.log (x t s / xStar s)) (Ici 0) t
  apply HasDerivWithinAt.fun_sum
  intro s _
  have h := hasDerivWithinAt_coord sol s t ht
  have hd := (h.div_const (xStar s)).log (div_pos (hx s) (hStar s)).ne'
  convert (h.mul (hd.sub_const 1)).add_const (xStar s) using 1
  field_simp [(hx s).ne', (hStar s).ne']
  ring

private theorem sum_species (f : CycleSpecies m r → ℝ) :
    ∑ s, f s = (∑ i, f (.sub i)) + (∑ i, f (.cmp i)) + ∑ a, f (.enz a) := by
  let e : (Fin m ⊕ Fin m) ⊕ Fin r ≃ CycleSpecies m r :=
    { toFun := fun s => match s with
      | .inl (.inl i) => .sub i
      | .inl (.inr i) => .cmp i
      | .inr a => .enz a
      invFun := fun s => match s with
      | .sub i => .inl (.inl i)
      | .cmp i => .inl (.inr i)
      | .enz a => .inr a
      left_inv := by rintro ((i | i) | a) <;> rfl
      right_inv := by rintro (i | a | i) <;> rfl }
  rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

private theorem sum_next (f : Fin m → ℝ) : (∑ i, f (nextIdx hm i)) = ∑ i, f i := by
  simp_rw [nextIdx_eq_finRotate]
  exact Equiv.sum_comp (finRotate m) f

private def substrateRatio (a : Fin r) (xStar u : State m r) (i : Fin m) : ℝ :=
  (u (.sub i) / xStar (.sub i)) * (u (.enz a) / xStar (.enz a))

private def complexRatio (xStar u : State m r) (i : Fin m) : ℝ :=
  u (.cmp i) / xStar (.cmp i)

private theorem energySlope_eq_sum {a : Fin r} (ha : ∀ i, σ i = some a)
    {u : State m r} (hStar : IsPos xStar) (hu : IsPos u) :
    energySlope hm σ k xStar u =
      ∑ i, (netBinding σ k u i *
          (Real.log (complexRatio xStar u i) - Real.log (substrateRatio a xStar u i)) +
        catalytic k u i *
          (Real.log (substrateRatio a xStar u (nextIdx hm i)) - Real.log (complexRatio xStar u i))) := by
  classical
  let L (s : CycleSpecies m r) := Real.log (u s / xStar s)
  have hlog (i : Fin m) : Real.log (substrateRatio a xStar u i) = L (.sub i) + L (.enz a) :=
    Real.log_mul (div_pos (hu _) (hStar _)).ne' (div_pos (hu _) (hStar _)).ne'
  have henz :
      ∑ b, (N).massActionVF k u (.enz b) * L (.enz b) =
        ∑ i, -(netBinding σ k u i - catalytic k u i) * L (.enz a) := by
    calc
      _ = (N).massActionVF k u (.enz a) * L (.enz a) := by
        apply Finset.sum_eq_single a
        · intro b _ hb
          simp [massActionVF_enz, ha, Ne.symm hb]
        · simp
      _ = _ := by
        simp only [massActionVF_enz, ha, Finset.filter_true, complexFlux_eq,
          ← Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hsub :
      ∑ i, (N).massActionVF k u (.sub i) * L (.sub i) =
        ∑ i, (catalytic k u i * L (.sub (nextIdx hm i)) - netBinding σ k u i * L (.sub i)) := by
    simp_rw [sub_field_eq, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [← sum_next (hm := hm) (fun i => catalytic k u (prevIdx hm i) * L (.sub i))]
    simp only [prevIdx_nextIdx]
  change (∑ s, (N).massActionVF k u s * L s) = _
  rw [sum_species, hsub, henz]
  simp_rw [cmp_field_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hlog, hlog]
  change _ = netBinding σ k u i * (L (.cmp i) - (L (.sub i) + L (.enz a))) +
    catalytic k u i * (L (.sub (nextIdx hm i)) + L (.enz a) - L (.cmp i))
  ring

private def relativeEntropy (a b : ℝ) : ℝ := a * (Real.log a - Real.log b) - a + b

private theorem relativeEntropy_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < relativeEntropy a b := by
  have hne : b / a ≠ 1 := by
    intro he
    exact hab (by simpa using ((div_eq_iff ha.ne').1 he).symm)
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb ha) hne) ha
  simp only [Real.log_div hb.ne' ha.ne', mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
  unfold relativeEntropy
  linarith

private theorem relativeEntropy_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ relativeEntropy a b := by
  rcases eq_or_ne a b with rfl | h
  · simp [relativeEntropy]
  · exact (relativeEntropy_pos ha hb h).le

private theorem eq_of_relativeEntropy_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : relativeEntropy a b = 0) : a = b := by
  by_contra hn
  exact (relativeEntropy_pos ha hb hn).ne' h

/-- Complex balance at the joined substrate complexes cancels the linear terms in the entropy sum. -/
private theorem energySlope_nonpos_and_eq_zero (hk : PosRates k)
    (hStar : (N).IsPosEquilibrium k xStar) {a : Fin r} (ha : ∀ i, σ i = some a)
    {u : State m r} (hu : IsPos u) :
    energySlope hm σ k xStar u ≤ 0 ∧
      (energySlope hm σ k xStar u = 0 → (N).IsPosEquilibrium k u) := by
  let A := substrateRatio a xStar u
  let B := complexRatio xStar u
  have hA (i : Fin m) : 0 < A i := mul_pos (div_pos (hu _) (hStar.1 _)) (div_pos (hu _) (hStar.1 _))
  have hB (i : Fin m) : 0 < B i := div_pos (hu _) (hStar.1 _)
  let Q (i : Fin m) := bindingFlux σ k xStar i
  let U (i : Fin m) := k (.unbind i) * xStar (.cmp i)
  let throughput := catalytic k xStar (firstIdx hm)
  have hThroughput : 0 < throughput := mul_pos (hk _) (hStar.1 _)
  have hcmp (i : Fin m) : netBinding σ k xStar i = catalytic k xStar i := by
    have h : (N).massActionVF k xStar (.cmp i) = 0 := congrFun hStar.2 (.cmp i)
    rw [cmp_field_eq] at h
    exact sub_eq_zero.1 h
  have hprev (i : Fin m) : catalytic k xStar (prevIdx hm i) = catalytic k xStar i := by
    have h : (N).massActionVF k xStar (.sub i) = 0 := congrFun hStar.2 (.sub i)
    rw [sub_field_eq, hcmp] at h
    exact sub_eq_zero.1 h
  have hcatStar (i : Fin m) : catalytic k xStar i = throughput :=
    prev_closed_all (hm := hm) (P := fun j => catalytic k xStar j = throughput)
      (firstIdx hm) rfl (fun j hj => (hprev j).trans hj) i
  have hbalance (i : Fin m) : Q i = U i + throughput := by
    have h := (hcmp i).trans (hcatStar i)
    change Q i - U i = throughput at h
    linarith
  have hU (i : Fin m) : 0 < U i := mul_pos (hk _) (hStar.1 _)
  have hQ (i : Fin m) : 0 < Q i := by rw [hbalance]; exact add_pos (hU i) hThroughput
  have hbind (i : Fin m) : bindingFlux σ k u i = Q i * A i := by
    simp only [Q, A, bindingFlux, enzymeFactor, ha, Option.elim_some, substrateRatio]
    field_simp [(hStar.1 (.enz a)).ne', (hStar.1 (.sub i)).ne']
  have hunbind (i : Fin m) : k (.unbind i) * u (.cmp i) = U i * B i := by
    simp only [U, B, complexRatio]
    field_simp [(hStar.1 (.cmp i)).ne']
  have hcat (i : Fin m) : catalytic k u i = throughput * B i := by
    rw [← hcatStar i]
    simp only [catalytic, B, complexRatio]
    field_simp [(hStar.1 (.cmp i)).ne']
  have hnet (i : Fin m) : netBinding σ k u i = Q i * A i - U i * B i := by
    simp only [netBinding, hbind, hunbind]
  let D (i : Fin m) := Q i * relativeEntropy (A i) (B i) +
    U i * relativeEntropy (B i) (A i) + throughput * relativeEntropy (B i) (A (nextIdx hm i))
  have hD (i : Fin m) : 0 ≤ D i := by
    exact add_nonneg (add_nonneg
      (mul_nonneg (hQ i).le (relativeEntropy_nonneg (hA i) (hB i)))
      (mul_nonneg (hU i).le (relativeEntropy_nonneg (hB i) (hA i))))
      (mul_nonneg hThroughput.le (relativeEntropy_nonneg (hB i) (hA (nextIdx hm i))))
  have hslope : energySlope hm σ k xStar u = -∑ i, D i := by
    rw [energySlope_eq_sum ha hStar.1 hu]
    calc
      _ = ∑ i, (-D i + throughput * (A (nextIdx hm i) - A i)) := by
        apply Finset.sum_congr rfl
        intro i _
        change netBinding σ k u i * (Real.log (B i) - Real.log (A i)) +
          catalytic k u i * (Real.log (A (nextIdx hm i)) - Real.log (B i)) = _
        rw [hnet, hcat]
        dsimp [D, relativeEntropy]
        rw [hbalance i]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, sum_next, sub_self, mul_zero, add_zero]
  refine ⟨hslope.trans_le (neg_nonpos.2 (Finset.sum_nonneg fun i _ => hD i)), fun hz => ?_⟩
  have hall : ∀ i, D i = 0 := by
    have hsum : ∑ i, D i = 0 := neg_eq_zero.1 (hslope.symm.trans hz)
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hD j)).1 hsum i (Finset.mem_univ i)
  have hequal (i : Fin m) : A i = B i ∧ B i = A (nextIdx hm i) := by
    have he := hall i
    dsimp [D] at he
    have h₁ := mul_nonneg (hQ i).le (relativeEntropy_nonneg (hA i) (hB i))
    have h₂ := mul_nonneg (hU i).le (relativeEntropy_nonneg (hB i) (hA i))
    have h₃ := mul_nonneg hThroughput.le (relativeEntropy_nonneg (hB i) (hA (nextIdx hm i)))
    exact ⟨eq_of_relativeEntropy_eq_zero (hA i) (hB i)
        ((mul_eq_zero.1 (by linarith)).resolve_left (hQ i).ne'),
      eq_of_relativeEntropy_eq_zero (hB i) (hA (nextIdx hm i))
        ((mul_eq_zero.1 (by linarith)).resolve_left hThroughput.ne')⟩
  have hcat_prev (i : Fin m) : catalytic k u (prevIdx hm i) = catalytic k u i := by
    rw [hcat, hcat]
    congr 1
    rw [(hequal (prevIdx hm i)).2, nextIdx_prevIdx, (hequal i).1]
  refine isPosEquilibrium_of_flux hm σ k u hu (catalytic k u (firstIdx hm))
    (prev_closed_all (hm := hm) (P := fun i => catalytic k u i = catalytic k u (firstIdx hm))
      (firstIdx hm) rfl fun i hi => (hcat_prev i).trans hi) ?_
  intro i
  rw [complexFlux_eq, hnet, hcat, hbalance, (hequal i).1]
  ring

/-- When a single enzyme catalyzes the entire cycle, the Horn–Jackson energy forces convergence. -/
theorem global_convergence_of_all_same_enzyme (hk : PosRates k)
    (hsame : ∃ a : Fin r, ∀ i, σ i = some a)
    (h₀ : IsPos x₀) (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (hStar : (N).PosCompatClass x₀ xStar) (heq : (N).IsPosEquilibrium k xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨a, ha⟩ := hsame
  obtain ⟨_, L, _, hspeed⟩ := solution_closedCompatClass_boundedSpeed hk h₀ sol
  have hpos (t : ℝ) (ht : 0 ≤ t) := (solution_posCompatClass hk h₀ sol t ht).1
  have hd (t : ℝ) (ht : 0 ≤ t) := hasDerivWithinAt_energy heq.1 sol t ht (hpos t ht)
  have hmono : AntitoneOn (hornJacksonEnergy xStar ∘ x) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => ((hd t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hd t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact (energySlope_nonpos_and_eq_zero hk heq ha (hpos t ht.le)).1
  apply tendsto_of_cluster_equilibrium hk h₀ sol hStar heq
  intro p hp
  have hp' := cycleNetwork_clusterPoint_isPos hk h₀ sol hp
  have hcont : ContinuousAt (hornJacksonEnergy xStar) p := by
    unfold hornJacksonEnergy
    apply tendsto_finsetSum
    intro s _
    have hr : ContinuousAt (fun v : State m r => v s / xStar s) p :=
      (continuous_apply s).continuousAt.div_const _
    have hlog : ContinuousAt (fun v : State m r => Real.log (v s / xStar s)) p :=
      hr.log (div_pos (hp' s) (heq.1 s)).ne'
    exact ((continuous_apply s).continuousAt.mul (hlog.sub continuousAt_const)).add continuousAt_const
  apply (energySlope_nonpos_and_eq_zero hk heq ha hp').2
  exact deriv_eq_zero_at_limsup_cluster hspeed hp hcont (energySlope_continuousAt heq.1 hp') hd
    (fun ε hε => (tendsto_of_antitoneOn_cluster hp hcont hmono).eventually_le_const
      (lt_add_of_pos_right _ hε))

/-- If no enzyme catalyzes a proper subset of at least two steps, every positive trajectory
converges to the positive equilibrium in its class. -/
theorem cycleNetwork_global_convergence_of_not_shared (hk : PosRates k)
    (hnot : ¬ ∃ a : Fin r, 2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m)
    (h₀ : IsPos x₀) (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (hStar : (N).PosCompatClass x₀ xStar) (heq : (N).IsPosEquilibrium k xStar) :
    Tendsto x atTop (𝓝 xStar) := by
  classical
  by_cases hone : ∀ a : Fin r, (Finset.univ.filter fun i => σ i = some a).card ≤ 1
  · exact global_convergence_of_at_most_one_per_enzyme hk hone h₀ sol hStar heq
  · push Not at hone
    obtain ⟨a, ha⟩ := hone
    let s := Finset.univ.filter (fun i => σ i = some a)
    have hge : m ≤ s.card := le_of_not_gt (fun h => hnot ⟨a, ha, h⟩)
    have hle : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
    have huniv : s = Finset.univ := s.eq_univ_of_card ((le_antisymm hle hge).trans (Fintype.card_fin m).symm)
    refine global_convergence_of_all_same_enzyme hk ⟨a, fun i => ?_⟩ h₀ sol hStar heq
    have hi : i ∈ s := huniv ▸ Finset.mem_univ i
    exact (Finset.mem_filter.1 hi).2

/-- In the absence of a partially shared enzyme, every global solution in the closed class
of a positive equilibrium converges to that equilibrium. -/
theorem cycleNetwork_global_convergence_of_not_shared_closed (hk : PosRates k)
    (hnot : ¬ ∃ a : Fin r, 2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m)
    (hEq : (N).IsPosEquilibrium k xStar) (sol : IsGlobalForwardSolution ((N).massActionVF k) x₀ x)
    (hclosed : ∀ t ≥ 0, (N).ClosedCompatClass xStar (x t)) : Tendsto x atTop (𝓝 xStar) := by
  let y (t : ℝ) := x (t + 1)
  have sy : IsGlobalForwardSolution ((N).massActionVF k) (x 1) y := by
    apply (isGlobalForwardSolution_iff_ici _ _ _).2
    refine ⟨by simp [y], fun t ht => ?_⟩
    exact (HasDerivAt.comp_add_const t 1 (sol.2 (t + 1) (add_pos_of_nonneg_of_pos ht one_pos))).hasDerivWithinAt
  have h₁ := solution_posCompatClass_of_closedCompatClass hk hEq hclosed sol 1 one_pos
  have hStar : (N).PosCompatClass (x 1) xStar :=
    ⟨hEq.1, by simpa only [neg_sub] using (N).stoichSubspace.neg_mem h₁.2⟩
  have hy := cycleNetwork_global_convergence_of_not_shared hk hnot h₁.1 sy hStar hEq
  rw [← map_add_atTop_eq (1 : ℝ), tendsto_map'_iff]
  exact hy

end

end Conjectures.EnzymeCRNT.CycleConvergence
