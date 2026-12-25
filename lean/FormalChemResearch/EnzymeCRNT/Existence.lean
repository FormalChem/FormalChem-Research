module

public import FormalChemResearch.EnzymeCRNT.Flow
public import FormalChemResearch.EnzymeCRNT.Convergence

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Set Filter Topology Chemlib.Kinetics Chemlib.Dynamics
open FormalChem.Dynamics.GlobalAttractor.Persistence

variable {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
  {x c : S → ℝ} {k : Rates R}

theorem class_bounded (hc : IsConservationLaw N c) (hp : IsPos c) (x : S → ℝ) :
    Bornology.IsBounded {y | N.ClosedCompatClass x y} := by
  let bound := fun i => (∑ j, c j * x j) / c i
  apply (isCompact_Icc (a := (0 : S → ℝ)) (b := bound)).isBounded.subset
  intro y hy
  refine ⟨hy.1,fun i => (le_div_iff₀ (hp i)).mpr ?_⟩
  rw [mul_comm,← conservation_on_class hc hy.2]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hy.1 j))
    (Finset.mem_univ i)

theorem cutoff_stoich {β : (S → ℝ) → ℝ} {u : ℝ → S → ℝ}
    (hu : ∀ t, HasDerivAt u (β (u t) • N.massActionVF k (u t)) t)
    (t : ℝ) : u t - u 0 ∈ N.stoichSubspace := by
  have : IsClosed (N.stoichSubspace : Set (S → ℝ)) :=
    N.stoichSubspace.isClosed_of_finiteDimensional
  let q := N.stoichSubspace.mkQL
  have hd (s : ℝ) : HasDerivAt (q ∘ u) 0 s := by
    have hz : q (β (u s) • N.massActionVF k (u s)) = 0 := by
      apply (Submodule.Quotient.mk_eq_zero N.stoichSubspace).mpr
      apply Submodule.smul_mem
      rw [ReactionNetwork.massActionVF_eq_sum]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j,rfl⟩)
    exact hz ▸ q.hasFDerivAt.comp_hasDerivAt s (hu s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  exact (Submodule.Quotient.eq N.stoichSubspace).mp he

theorem conservative_solution (hk : PosRates k) (hx : IsPos x)
    (hc : IsConservationLaw N c) (hp : IsPos c) (hn : NoCriticalSiphons N) :
    ∃ u, IsGlobalForwardSolution (N.massActionVF k) x u ∧ ∀ t ≥ 0, N.PosCompatClass x (u t) := by
  obtain ⟨r,hr,hb⟩ := (class_bounded hc hp x).subset_ball_lt 0 x
  let β : ContDiffBump x := ⟨r,r+1,hr,lt_add_one _⟩
  have smooth : ContDiff ℝ 1 (N.massActionVF k) := by
    apply contDiff_pi.mpr
    intro i
    simp only [ReactionNetwork.massActionVF_apply,monomial]
    fun_prop
  obtain ⟨M⟩ := compact_support_flow (β.contDiff.smul smooth) β.hasCompactSupport.smul_right
  let u := fun t => M.flow t x
  have hu (t) : HasDerivAt u (β (u t) • N.massActionVF k (u t)) t := M.solves x t
  have hz : u 0 = x := M.flow.map_zero_apply x
  have hs (t) : u t - x ∈ N.stoichSubspace := hz ▸ cutoff_stoich hu t
  have he (t) (hy : ∀ i, 0 ≤ u t i) : HasDerivAt u (N.massActionVF k (u t)) t := by
    have ha := hu t
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall (hb ⟨hy,hs t⟩)),one_smul] at ha
    exact ha
  have pos (T : ℝ) (ht : 0 ≤ T) : IsPos (u T) := by
    by_contra hT
    have ho : IsOpen {t | IsPos (u t)} := by
      have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
      simp only [IsPos,ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp cu)
    obtain ⟨t,⟨⟨ht₀,htT⟩,hnp⟩,hmin⟩ :=
      (isCompact_Icc.inter_right ho.isClosed_compl).exists_isLeast
        ⟨T,⟨ht,le_rfl⟩,hT⟩
    have hpos : 0 < t := lt_of_le_of_ne ht₀ (by rintro rfl; exact hnp (show IsPos (u 0) by rw [hz]; exact hx))
    have prev : ∀ᶠ s in 𝓝[<] t, IsPos (u s) := by
      filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hpos)]
        with s hst hs₀
      by_contra h
      exact (show s < t from hst).not_ge (hmin ⟨⟨hs₀,le_trans (le_of_lt hst) htT⟩,h⟩)
    have hy (i) : 0 ≤ u t i := ge_of_tendsto
      (hasDerivAt_pi.mp (hu t) i).continuousAt.continuousWithinAt
      (prev.mono fun s h => (h i).le)
    apply hnp
    apply (no_outward_face hk hx hn ⟨hy,hs t⟩ _).1
    intro i hi
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hasDerivAt_pi.mp (he t hy) i)).1
    filter_upwards [prev,eventually_mem_nhdsWithin] with s h hst
    rw [slope_def_field,hi,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h i).le (sub_nonpos.mpr (le_of_lt hst))
  refine ⟨u,(isGlobalForwardSolution_iff_ici _ _ _).mpr ⟨hz,fun t h =>
    (he t (fun i => (pos t h i).le)).hasDerivWithinAt⟩,fun t h => ⟨pos t h,hs t⟩⟩

theorem cycle_solution {m r : ℕ} [NeZero m] (σ : Assignment m r)
    {k : Rates (Fin (m*3))} {x : Species m r → ℝ} (hk : PosRates k) (hx : IsPos x) :
    ∃ u, IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u ∧
      ∀ t ≥ 0, (cycleNetwork σ).PosCompatClass x (u t) :=
  conservative_solution hk hx (weight_conserved σ _ _) (weight_positive σ) (cycle_noCriticalSiphons σ)
