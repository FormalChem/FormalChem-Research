module

public import FormalChemResearch.LowerEndotacticPersistence.Persistence
public import Chemlib.Kinetics.DeficiencyZeroTheorem

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Chemlib.Kinetics Chemlib.Dynamics FormalChem.Dynamics.GlobalAttractor.Persistence
open Set Filter MeasureTheory LowerEndotacticPersistence.Affine

theorem finite_box {I : Type*} [Fintype I] (v : I → ℝ) (hp : ∀ i, 0 < v i) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ i, v i ∈ Icc a b := by
  classical
  let A := insert 1 (Finset.univ.image v)
  have ne : A.Nonempty := Finset.insert_nonempty ..
  have mem (i) : v i ∈ A := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨A.min' ne,A.max' ne,?_,A.min'_le_max' ne,fun i =>
    ⟨A.min'_le _ (mem i),A.le_max' _ (mem i)⟩⟩
  rcases Finset.mem_insert.mp (A.min'_mem ne) with eq | h
  · exact eq.symm ▸ zero_lt_one
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
  exact eq ▸ hp i

variable {n : ℕ} {R C : Type*} [Fintype R] {x : ℝ → Vec n}

theorem trajectory_bound {N : Network (Fin n) R} (hN : N.IsLowerEndotactic)
    {a b M : ℝ} (ha : 0 < a) {k : ℝ → R → ℝ} (hk : RateBox a b k)
    (hx : N.Solution k x) (hu : ∀ t ≥ 0, ∀ i, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ≥ 0, ∀ i, ε ≤ x t i := by
  obtain ⟨δ,_,hd,_,hi⟩ := finite_box _ (hx.pos 0 le_rfl)
  obtain ⟨ε,hε,h⟩ := uniform_persistence_of_lowerEndotactic_caratheodory N hN
    (b := b) ha (show 0 < max 1 M from lt_max_of_lt_left zero_lt_one) hd
  exact ⟨ε,hε,h k x hk hx (fun i => (hi i).1) fun t ht i => le_max_of_le_right (hu t ht i)⟩

theorem liminf_pos_of_lowerEndotactic_caratheodory {N : Network (Fin n) R}
    (hN : N.IsLowerEndotactic) {a b M : ℝ} (ha : 0 < a) {k : ℝ → R → ℝ}
    (hk : RateBox a b k) (hx : N.Solution k x) (hu : ∀ t ≥ 0, ∀ i, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ liminf (fun t => x t i) atTop := by
  obtain ⟨ε,hε,h⟩ := trajectory_bound hN ha hk hx hu
  refine ⟨ε,hε,fun i => le_liminf_of_le ?_ ((eventually_ge_atTop 0).mono fun t ht => h t ht i)⟩
  exact (show atTop.IsBoundedUnder (· ≤ ·) (fun t => x t i) from
    ⟨M,(eventually_ge_atTop 0).mono fun t ht => hu t ht i⟩).isCoboundedUnder_ge

theorem ac_of_forward {f : Vec n → Vec n} {x₀ : Vec n}
    (hf : Continuous f) (hx : IsGlobalForwardSolution f x₀ x) (T : ℝ) (hT : 0 ≤ T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => x t i) 0 T := by
  have hc : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx.1.2 t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hci := (continuous_apply i).comp_continuousOn hc
  have hv := ((continuous_apply i).comp hf).comp_continuousOn hc
  have hint : IntervalIntegrable (fun t => f (x t) i) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact hv)
  have ac := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  apply (ac.add (show AbsolutelyContinuousOnInterval (fun _ : ℝ => x 0 i) 0 T from
    contDiffOn_const.absolutelyContinuousOnInterval)).congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun s => f (x s) i)
    ht.1 (hci.mono sub) (fun s hs => hasDerivAt_pi.mp (hx.2 s hs.1) i)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hv.mono sub))
  exact (eq_add_of_sub_eq eq.symm).symm

variable [Fintype C] [DecidableEq C] [DecidableEq R]
  {G : ReactionNetwork (Fin n) C R} {k : Rates R} {x₀ : Vec n}

theorem toCaratheodory (hk : PosRates k) (hp : IsPos x₀)
    (hx : IsGlobalForwardSolution (G.massActionVF k) x₀ x) :
    (ofNatNetwork G).Solution (fun _ => k) x := by
  refine ⟨massAction_pos hk hp hx,ac_of_forward ?_ hx,?_⟩
  · apply continuous_pi
    intro i
    simp only [ReactionNetwork.massActionVF_apply,Chemlib.Kinetics.monomial]
    fun_prop
  · filter_upwards with t ht
    rw [realMassAction_ofNatNetwork]
    exact hx.2 t ht

theorem bounded_persistent_of_lowerEndotactic (hG : (ofNatNetwork G).IsLowerEndotactic)
    (hk : PosRates k) (hp : IsPos x₀) (hx : IsGlobalForwardSolution (G.massActionVF k) x₀ x)
    {M : ℝ} (hu : ∀ t ≥ 0, ∀ i, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ≥ 0, ∀ i, ε ≤ x t i := by
  obtain ⟨a,b,ha,_,hb⟩ := finite_box k hk
  exact trajectory_bound (k := fun _ => k) (x := x) hG ha (b := b) ⟨fun _ => aemeasurable_const,
    Eventually.of_forall fun _ _ => hb⟩ (toCaratheodory hk hp hx) hu

open Chemlib.Kinetics.ReactionNetworkSystem in
theorem system_persistent {B : Type*} [ReactionNetworkSystem B (Fin n)] (s : B)
    (hs : (ofNatNetwork (toNetwork s)).IsLowerEndotactic)
    (hp : IsPos x₀) (hx : IsGlobalForwardSolution (netFlux s) x₀ x)
    {M : ℝ} (hu : ∀ t ≥ 0, ∀ i, x t i ≤ M) : persistent x := by
  obtain ⟨ε,he,h⟩ := bounded_persistent_of_lowerEndotactic hs (positiveRates s) hp
    ((solution_iff s x₀ x).mp hx) hu
  exact fun i => ⟨ε,he,0,fun t ht => h t ht i⟩

end LowerEndotacticPersistence
