module

public import FormalChemResearch.EnzymeCRNT.Uniform

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Filter Topology Set
open FormalChem.Dynamics.GlobalAttractor.Persistence

theorem no_outward_face {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {b y : S → ℝ} {k : Rates R} (hk : PosRates k) (hb : IsPos b)
    (hn : NoCriticalSiphons N) (hc : N.ClosedCompatClass b y)
    (hout : ∀ i, y i = 0 → N.massActionVF k y i ≤ 0) : N.PosCompatClass b y := by
  classical
  have hy := hc.1
  let Z := Finset.univ.filter fun i => y i = 0
  have hz (i) : i ∈ Z ↔ y i = 0 := by simp [Z]
  have hs : N.IsSiphon Z := by
    intro j hj
    obtain ⟨i,hi,htarget⟩ := hj
    have hu := (hz i).mp hi
    have hv := hout i hu
    rw [ReactionNetwork.massActionVF_apply] at hv
    by_contra! h
    have hm : 0 < monomial (N.complexVec (N.source j)) y := by
      apply Finset.prod_pos
      intro l _
      rcases (hy l).eq_or_lt with e | e
      · rw [Nat.eq_zero_of_le_zero (h l ((hz l).mpr e.symm)), pow_zero]
        exact zero_lt_one
      · exact pow_pos e _
    have vanish (r : R) (hr : N.complexVec (N.source r) i ≠ 0) :
        monomial (N.complexVec (N.source r)) y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hu, zero_pow hr])
    apply hv.not_gt
    apply Finset.sum_pos'
    · intro r _
      by_cases e : N.complexVec (N.source r) i = 0
      · simp only [ReactionNetwork.rxnVec,e,Nat.cast_zero,sub_zero]
        exact mul_nonneg (mul_nonneg (hk r).le
          (Finset.prod_nonneg fun l _ => pow_nonneg (hy l) _)) (Nat.cast_nonneg _)
      · simp [vanish r e]
    · refine ⟨j,Finset.mem_univ _,mul_pos (mul_pos (hk j) hm) ?_⟩
      simpa [ReactionNetwork.rxnVec, Nat.eq_zero_of_le_zero (h i hi)] using htarget
  refine ⟨fun i => lt_of_le_of_ne (hy i) fun e => ?_, hc.2⟩
  exact siphon_exclusion hn hb ⟨i,(hz i).mpr e.symm⟩ hs hc fun j => (hz j).mp

theorem boundary_positive {S C R : Type} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] {N : ReactionNetwork S C R}
    {b a : S → ℝ} {k : Rates R} {u : ℝ → S → ℝ} (hk : PosRates k)
    (hb : IsPos b) (hn : NoCriticalSiphons N) (sol : IsGlobalForwardSolution (N.massActionVF k) a u)
    (hc : ∀ t ≥ 0, N.ClosedCompatClass b (u t)) {t : ℝ} (ht : 0 < t) :
    N.PosCompatClass b (u t) := by
  apply no_outward_face hk hb hn (hc t ht.le)
  intro i hu
  have hmin : IsLocalMin (fun s => u s i) t := by
    filter_upwards [Ici_mem_nhds ht] with s h
    exact hu.trans_le ((hc s h).1 i)
  exact (hmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp (sol.2 t ht) i)).le

theorem global_convergence_of_uniform_closed {m r : ℕ} [NeZero m] {σ : Assignment m r}
    {a : Option (Fin r)} (h : ∀ i, σ i = a)
    {k : Rates (Fin (m * 3))} {b x : Species m r → ℝ} {u : ℝ → Species m r → ℝ}
    (hk : PosRates k) (hb : (cycleNetwork σ).IsPosEquilibrium k b)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (hc : ∀ t ≥ 0, (cycleNetwork σ).ClosedCompatClass b (u t)) : Tendsto u atTop (𝓝 b) := by
  have hp := boundary_positive hk hb.1 (cycle_noCriticalSiphons σ) sol hc zero_lt_one
  have shifted : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) (u 1)
      (fun t => u (t+1)) := by
    apply (isGlobalForwardSolution_iff_ici _ _ _).mpr
    refine ⟨by simp, fun t ht => ?_⟩
    have ht' : 0 < t+1 := add_pos_of_nonneg_of_pos ht zero_lt_one
    exact ((sol.2 _ ht').comp_add_const t 1).hasDerivWithinAt
  have lim := global_convergence_of_uniform h hk hb hp shifted
  simpa [Function.comp_def] using lim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
