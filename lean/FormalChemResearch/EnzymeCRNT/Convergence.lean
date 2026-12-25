module

public import FormalChemResearch.EnzymeCRNT.Independent

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Set Filter Topology
open FormalChem.Dynamics.GlobalAttractor.Persistence

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {k : Rates (Fin (m*3))}
  {u : ℝ → Species m r → ℝ} {x y b : Species m r → ℝ}

theorem signed_cluster_bound (h : Independent σ) (hk : PosRates k)
    (hb : (cycleNetwork σ).IsPosEquilibrium k b) (hx : (cycleNetwork σ).PosCompatClass b x)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (hy : MapClusterPt y atTop u) {s : ℝ} (hs : s ≠ 0) (i : Fin m) :
    s * binding σ k y i ≤ s * catalytic k b 0 ∧
    s * catalytic k y i ≤ s * catalytic k b 0 := by
  let K := closure (u '' Ici 0)
  have hc : IsCompact K := (bounded_of_positive_conservation (weight_conserved σ _ _)
    (weight_positive σ) hk hx.1 sol).isCompact_closure
  have hu (t) (ht : 0 ≤ t) : u t ∈ K := subset_closure (mem_image_of_mem u ht)
  have uc : UniformContinuousOn u (Ici 0) := by
    have cf : Continuous ((cycleNetwork σ).massActionVF k) := by
      apply continuous_pi
      intro j
      simp only [ReactionNetwork.massActionVF_apply,monomial]
      fun_prop
    obtain ⟨M,hM⟩ := hc.bddAbove_image cf.nnNorm.continuousOn
    apply LipschitzOnWith.uniformContinuousOn (K := M)
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le sol.1.2
    exact fun t ht => hM (mem_image_of_mem _ (hu t ht))
  let L := {z | MapClusterPt z atTop u}
  have hl : IsCompact L := hc.of_isClosed_subset isClosed_setOfPred_clusterPt (by
    intro z hz
    exact hc.isClosed.mem_of_mapClusterPt (show MapClusterPt z atTop u from hz)
      (eventually_atTop.2 ⟨0,hu⟩))
  have ce (j) : Continuous (fun z => enzyme σ z j) := by
    unfold enzyme
    cases σ j
    · exact continuous_const
    · exact continuous_apply _
  have cb (j) : Continuous (fun z => binding σ k z j) := by
    unfold binding
    exact (continuous_const.mul ((continuous_apply _).mul (ce j))).sub
      (continuous_const.mul (continuous_apply _))
  have cc (j) : Continuous (fun z : Species m r → ℝ => catalytic k z j) := by
    unfold catalytic
    fun_prop
  let f := fun j (z : Species m r → ℝ) => max (s * binding σ k z j) (s * catalytic k z j)
  have cf (j) : Continuous (f j) :=
    (continuous_const.mul (cb j)).max (continuous_const.mul (cc j))
  choose z hz hm using fun j => hl.exists_isMaxOn ⟨y,hy⟩ (cf j).continuousOn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun l => f l (z l)) Finset.univ_nonempty
  let M := f j (z j)
  have hmax (l) (w) (hw : MapClusterPt w atTop u) : f l w ≤ M :=
    (hm l hw).trans (hj l (Finset.mem_univ l))
  have hp := cluster_positive hk hx.1 sol (show MapClusterPt (z j) atTop u from hz j)
  have hsteady : (cycleNetwork σ).massActionVF k (z j) = 0 := by
    refine propagate_max (M := M) hk hp.1 hs
      (fun l => (le_max_left _ _).trans (hmax l _ (hz j)))
      (fun l => (le_max_right _ _).trans (hmax l _ (hz j))) ?_ ?_ ?_
    · intro l e
      have cd : Continuous (bindingSlope σ k l) := by
        unfold bindingSlope
        exact ((continuous_const.mul (ce l)).mul ((cc _).sub (cb _))).add
          ((continuous_const.add (continuous_const.mul (continuous_apply _))).mul
            ((cc _).sub (cb _)))
      exact cluster_max_derivative hc hu uc (continuous_const.mul (cb l)) (continuous_const.mul cd)
        (fun t ht => (binding_derivative h sol l ht).const_mul s) (hz j)
        (fun w hw => ((le_max_left _ _).trans (hmax l w hw)).trans e.ge)
    · intro l e
      have cd : Continuous (catalyticSlope σ k l) := continuous_const.mul ((cb _).sub (cc _))
      exact cluster_max_derivative hc hu uc (continuous_const.mul (cc l)) (continuous_const.mul cd)
        (fun t ht => (catalytic_derivative sol l ht).const_mul s) (hz j)
        (fun w hw => ((le_max_right _ _).trans (hmax l w hw)).trans e.ge)
    · exact ⟨j,(max_choice _ _).imp Eq.symm Eq.symm⟩
  have he : b = z j := by
    refine cycle_equilibrium_unique hk hb ⟨hp.1,hsteady⟩ ⟨hp.1,?_⟩
    rw [← sub_add_sub_cancel (z j) x b]
    exact Submodule.add_mem _ hp.2 hx.2
  have heq : M = s * catalytic k b 0 := by
    unfold M f
    rw [← he,(common_throughput hb.2 j).1,(common_throughput hb.2 j).2,max_self]
  exact max_le_iff.mp ((hmax i y hy).trans heq.le)

theorem global_convergence_of_at_most_one_per_enzyme (h : Independent σ) (hk : PosRates k)
    (hb : (cycleNetwork σ).IsPosEquilibrium k b) (hx : (cycleNetwork σ).PosCompatClass b x)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u) :
    Tendsto u atTop (𝓝 b) := by
  have hc := (bounded_of_positive_conservation (weight_conserved σ _ _)
    (weight_positive σ) hk hx.1 sol).isCompact_closure
  apply hc.le_nhds_of_unique_clusterPt
  · exact eventually_atTop.2 ⟨0,fun t ht => subset_closure (mem_image_of_mem u ht)⟩
  intro y _ hy
  have hp := cluster_positive hk hx.1 sol hy
  have he : (cycleNetwork σ).massActionVF k y = 0 := by
    apply steady_of_common_throughput (t := catalytic k b 0) hk
    intro i
    have h₁ := signed_cluster_bound h hk hb hx sol hy one_ne_zero i
    have h₂ := signed_cluster_bound h hk hb hx sol hy (neg_ne_zero.mpr one_ne_zero) i
    simp only [one_mul,neg_mul,neg_le_neg_iff] at h₁ h₂
    exact ⟨le_antisymm h₁.1 h₂.1,le_antisymm h₁.2 h₂.2⟩
  symm
  refine cycle_equilibrium_unique hk hb ⟨hp.1,he⟩ ⟨hp.1,?_⟩
  rw [← sub_add_sub_cancel y x b]
  exact Submodule.add_mem _ hp.2 hx.2

theorem cycleNetwork_global_convergence_of_not_shared (h : ¬ Shared σ) (hk : PosRates k)
    (hb : (cycleNetwork σ).IsPosEquilibrium k b) (hx : (cycleNetwork σ).PosCompatClass b x)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u) :
    Tendsto u atTop (𝓝 b) := by
  rcases not_shared_iff.mp h with hi | ⟨a,ha⟩
  · exact global_convergence_of_at_most_one_per_enzyme hi hk hb hx sol
  · exact global_convergence_of_uniform ha hk hb hx sol

theorem cycleNetwork_global_convergence_of_not_shared_closed (h : ¬ Shared σ) (hk : PosRates k)
    (hb : (cycleNetwork σ).IsPosEquilibrium k b)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (hc : ∀ t ≥ 0, (cycleNetwork σ).ClosedCompatClass b (u t)) : Tendsto u atTop (𝓝 b) := by
  have hp := boundary_positive hk hb.1 (cycle_noCriticalSiphons σ) sol hc zero_lt_one
  have shifted : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) (u 1)
      (fun t => u (t+1)) := by
    apply (isGlobalForwardSolution_iff_ici _ _ _).mpr
    refine ⟨by simp, fun t ht => ?_⟩
    exact ((sol.2 _ (add_pos_of_nonneg_of_pos ht zero_lt_one)).comp_add_const t 1).hasDerivWithinAt
  have lim := cycleNetwork_global_convergence_of_not_shared h hk hb hp shifted
  simpa [Function.comp_def] using lim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)

def HasNonconvergentTrajectory (σ : Assignment m r) : Prop :=
  ∃ k b x u, PosRates k ∧ (cycleNetwork σ).IsPosEquilibrium k b ∧
    (∀ y, (cycleNetwork σ).PosCompatClass b y → (cycleNetwork σ).IsPosEquilibrium k y → y = b) ∧
    (cycleNetwork σ).ClosedCompatClass b x ∧
    IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u ∧
    (∀ t ≥ 0, (cycleNetwork σ).ClosedCompatClass b (u t)) ∧ ¬ Tendsto u atTop (𝓝 b)

theorem joshi_nguyen_conjecture_9_1_necessity (h : HasNonconvergentTrajectory σ) : Shared σ := by
  obtain ⟨_,_,_,_,hk,hb,_,_,sol,hc,hlim⟩ := h
  by_contra hn
  exact hlim (cycleNetwork_global_convergence_of_not_shared_closed hn hk hb sol hc)
