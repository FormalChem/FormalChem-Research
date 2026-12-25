module

public import FormalChemResearch.EnzymeCRNT.Cycle

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Set Filter Topology Chemlib.Dynamics Chemlib.Kinetics

theorem compact_descent {E : Type} [MetricSpace E] {K : Set E} {u : ℝ → E}
    {T : ℝ} {b : E} {V D : E → ℝ} (hc : IsCompact K)
    (hu : ∀ t ≥ T, u t ∈ K) (hv : ContinuousOn V K) (hd : ContinuousOn D K)
    (hn : ∀ y ∈ K, 0 ≤ V y) (hz : ∀ y ∈ K, V y = 0 ↔ y = b)
    (hs : ∀ y ∈ K, D y ≤ 0 ∧ (D y = 0 → y = b))
    (hder : ∀ t ≥ T, HasDerivAt (V ∘ u) (D (u t)) t) :
    Tendsto u atTop (𝓝 b) := by
  let A := closure (u '' Ici T)
  have ha : A ⊆ K := closure_minimal (image_subset_iff.mpr fun t ht => hu t ht) hc.isClosed
  have ac := hc.of_isClosed_subset isClosed_closure ha
  have mem (t) (ht : T ≤ t) : u t ∈ A := subset_closure (mem_image_of_mem u ht)
  obtain ⟨z,hzA,hmax⟩ := ac.exists_isMaxOn ⟨_,mem T le_rfl⟩ (hd.mono ha)
  have cont : ContinuousOn (V ∘ u) (Ici T) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have bound {c : ℝ} (h : ∀ t ≥ T, D (u t) ≤ c) {s t : ℝ} (h₁ : T ≤ s) (h₂ : s ≤ t) :
      V (u t) - V (u s) ≤ c * (t-s) := by
    apply (convex_Ici T).image_sub_le_mul_sub_of_deriv_le cont _ _ s h₁ t (h₁.trans h₂) h₂
    · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hder x (interior_subset hx)).deriv]
      exact h x (interior_subset hx)
  have hzb : z = b := by
    apply (hs z (ha hzA)).2
    by_contra hne
    have hneg := lt_of_le_of_ne (hs z (ha hzA)).1 hne
    let t := T + (V (u T) + 1) / (-D z)
    have ht : T ≤ t := le_add_of_nonneg_right (div_nonneg
      (by linarith [hn _ (hu T le_rfl)]) (by linarith))
    have e := bound (c := D z) (fun s h => hmax (mem s h)) le_rfl ht
    have eq : D z * (t - T) = -(V (u T) + 1) := by
      dsimp [t]
      field_simp
      ring
    rw [eq] at e
    linarith [hn _ (hu t ht)]
  subst z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := K ∩ {y | ε ≤ dist y b}
  by_cases hB : B.Nonempty
  · have bc : IsCompact B := hc.inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))
    obtain ⟨y,hy,hmin⟩ := bc.exists_isMinOn hB (hv.mono inter_subset_left)
    have hypos : 0 < V y := lt_of_le_of_ne (hn y hy.1) fun e => by
      have hh : ε ≤ dist y b := hy.2
      rw [(hz y hy.1).mp e.symm, dist_self] at hh
      exact hε.not_ge hh
    have hlow : ∃ t ≥ T, V (u t) < V y := by
      by_contra! h
      have ev : ∀ᶠ x in 𝓝[u '' Ici T] b, V y ≤ V x :=
        eventually_mem_nhdsWithin.mono (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)
      have : NeBot (𝓝[u '' Ici T] b) := mem_closure_iff_nhdsWithin_neBot.mp hzA
      have hvb := (hv b (ha hzA)).mono (show u '' Ici T ⊆ K from subset_closure.trans ha)
      have he := ge_of_tendsto hvb ev
      rw [(hz b (ha hzA)).mpr rfl] at he
      exact hypos.not_ge he
    obtain ⟨s,hsT,hsy⟩ := hlow
    filter_upwards [eventually_ge_atTop s] with t ht
    by_contra! he
    have hh := hmin (show u t ∈ B from ⟨hu _ (hsT.trans ht),he⟩)
    have e := bound (c := 0) (fun a h => (hs _ (hu a h)).1) hsT ht
    change V y ≤ V (u t) at hh
    linarith
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact lt_of_not_ge fun h => hB ⟨_,hu t ht,h⟩

theorem balanced_convergence {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {b a : S → ℝ} {k : Rates R} {u : ℝ → S → ℝ} (hk : PosRates k)
    (hb : N.IsComplexBalanced k b) (sol : IsGlobalForwardSolution (N.massActionVF k) a u)
    {K : Set (S → ℝ)} (hc : IsCompact K) (hK : ∀ y ∈ K, N.PosCompatClass b y)
    {T : ℝ} (ht : 0 < T) (hu : ∀ t ≥ T, u t ∈ K) :
    Tendsto u atTop (𝓝 b) := by
  apply compact_descent (V := hornJacksonEnergy b) (D := N.energySlope k b) hc hu
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold hornJacksonEnergy
    apply tendsto_finsetSum
    intro i _
    change ContinuousAt (fun y : S → ℝ => y i * (Real.log (y i / b i) - 1) + b i) x
    have ci : ContinuousAt (fun y : S → ℝ => y i) x := (continuous_apply i).continuousAt
    have cl := (ci.div_const (b i)).log (div_pos ((hK x hx).1 i) (hb.1 i)).ne'
    exact (ci.mul (cl.sub continuousAt_const)).add continuousAt_const
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun y => N.energySlope k b y) x
    simp only [ReactionNetwork.energySlope, dotProduct, Pi.sub_apply, Function.comp_apply,
      ReactionNetwork.massActionVF_apply, monomial]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.mul
    · change ContinuousAt (fun y : S → ℝ => Real.log (y i) - Real.log (b i)) x
      have ci : ContinuousAt (fun y : S → ℝ => y i) x := (continuous_apply i).continuousAt
      exact (ci.log ((hK x hx).1 i).ne').sub continuousAt_const
    · apply Continuous.continuousAt
      fun_prop
  · exact fun y hy => hornJacksonEnergy_nonneg hb.1 (fun i => ((hK y hy).1 i).le)
  · exact fun y hy => ReactionNetwork.energy_zero_iff hb.1 (hK y hy).1
  · intro y hy
    have h := hK y hy
    refine ⟨(N.slope_criterion hk hb h.1).1, fun e => N.class_unique hk hb ?_ h⟩
    exact ReactionNetwork.IsComplexBalanced.isPosEquilibrium N ((N.slope_zero_iff hk hb h.1).mp e)
  · intro t h
    exact N.energy_hasDerivAt hb.1 (hK _ (hu t h)).1 (sol.2 t (ht.trans_le h))

open FormalChem.Dynamics.GlobalAttractor.Persistence

theorem persistent_convergence {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {b a : S → ℝ} {k : Rates R} {u : ℝ → S → ℝ} (hk : PosRates k)
    (hb : N.IsComplexBalanced k b) (ha : N.PosCompatClass b a)
    (sol : IsGlobalForwardSolution (N.massActionVF k) a u)
    (bounded : Bornology.IsBounded (u '' Ici 0)) (hp : persistent u) :
    Tendsto u atTop (𝓝 b) := by
  choose ε hε T hT using hp
  have ev : ∀ᶠ t in atTop, ∀ i, T i ≤ t :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨t,h,ht⟩ := (ev.and (eventually_gt_atTop 0)).exists
  let K := closure (u '' Ici t)
  have hc : IsCompact K := (bounded.subset (image_mono (Ici_subset_Ici.mpr ht.le))).isCompact_closure
  refine balanced_convergence hk hb sol hc ?_ ht (fun s hs => subset_closure (mem_image_of_mem u hs))
  intro y hy
  constructor
  · intro i
    apply (hε i).trans_le
    have hsub : K ⊆ {z | ε i ≤ z i} := by
      apply closure_minimal _ (isClosed_le continuous_const (continuous_apply i))
      rintro _ ⟨s,hs,rfl⟩
      exact hT i s ((h i).trans hs)
    exact hsub hy
  · have hsub : K ⊆ {z | z - b ∈ N.stoichSubspace} := by
      apply closure_minimal _ (N.stoichSubspace.isClosed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const))
      rintro _ ⟨s,hs,rfl⟩
      change u s - b ∈ N.stoichSubspace
      rw [← sub_add_sub_cancel (u s) a b]
      exact Submodule.add_mem _ (trajectory_mem_stoich sol s (ht.le.trans hs)) ha.2
    exact hsub hy

theorem conservative_convergence {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {b a c : S → ℝ} {k : Rates R} {u : ℝ → S → ℝ} (hk : PosRates k)
    (hb : N.IsComplexBalanced k b) (ha : N.PosCompatClass b a)
    (sol : IsGlobalForwardSolution (N.massActionVF k) a u)
    (hc : IsConservationLaw N c) (hp : IsPos c) (hn : NoCriticalSiphons N) :
    Tendsto u atTop (𝓝 b) :=
  persistent_convergence hk hb ha sol (bounded_of_positive_conservation hc hp hk ha.1 sol)
    (persistent_of_conservative hn hc hp hk ha.1 sol)
