import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Flow
import Conjectures.FancherHorowitz.FixedWDAndSI1.Exposure
import Conjectures.FancherHorowitz.FixedWDAndSI1.AllNSI1
import Conjectures.FancherHorowitz.BipartiteCutAllN

/-! A common maximizing family on a prescribed cycle. -/

open Relation Finset

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- Incidence flow of the directed cycle, with mass equal to its length. -/
def cycleCirculation (C : SimpleDirectedCycle G) (a b : Fin N) : ℝ :=
  ∑ x : ↥C.vertices, if x.val = a ∧ (C.next x).val = b then 1 else 0

theorem cycleCirculation_sum (C : SimpleDirectedCycle G) (c : Fin N → Fin N → ℝ) :
    (∑ a, ∑ b, cycleCirculation C a b * c a b) = ∑ x : ↥C.vertices, c x (C.next x) := by
  simp only [cycleCirculation, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp [ite_mul, ite_and]

theorem cycleCirculation_mem (C : SimpleDirectedCycle G) : Circulation G (cycleCirculation C) := by
  refine ⟨fun a b => sum_nonneg fun _ _ => by split <;> norm_num, fun a b he => ?_, fun a => ?_⟩
  · refine sum_eq_zero fun x _ => ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact he (C.edge x)
  · unfold cycleCirculation
    rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun b x =>
      if x.val = b ∧ (C.next x).val = a then (1 : ℝ) else 0)]
    conv_rhs => rw [← C.next.symm.sum_comp]
    exact sum_congr rfl fun x _ => by
      simp only [Equiv.apply_symm_apply]
      by_cases hx : x.val = a <;> simp [hx]

theorem cycleCirculation_mass (C : SimpleDirectedCycle G) :
    (∑ a, ∑ b, cycleCirculation C a b) = C.vertices.card := by
  simpa using cycleCirculation_sum C (fun _ _ => 1)

variable (G) [DecidableRel G]

/-- Among all maximizers of any common arc score one can select a unique family.
The squared norm breaks ties against every nonunique multiset by the swap midpoint. -/
theorem exists_unique_maximizer (hConn : ∀ a b, ReflTransGen G a b)
    (w : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      ∀ r (T : RootedTree G r), treeScore w T ≤ treeScore w (α r) := by
  classical
  let s (σ : TreeFamily G) := score w (edgeMultiset σ)
  let norm (σ : TreeFamily G) : ℝ := ∑ e, (edgeMultiset σ e : ℝ) ^ 2
  have hne : (univ : Finset (TreeFamily G)).Nonempty :=
    ⟨fun r => (trees_of_strongly_connected hConn r).some, mem_univ _⟩
  obtain ⟨β, _, hb⟩ := univ.exists_max_image s hne
  let face := univ.filter (fun σ => s σ = s β)
  obtain ⟨α, ha, hm⟩ := face.exists_max_image norm ⟨β, by simp [face]⟩
  have hα := (mem_filter.mp ha).2
  have hmax (σ) : s σ ≤ s α := (hb σ (mem_univ _)).trans_eq hα.symm
  refine ⟨α, ?_, ?_⟩
  · intro τ he
    by_contra hne'
    obtain ⟨γ, δ, hg, _, hmid⟩ := exists_swap_midpoint G (edgeMultiset α)
      (one_lt_card.mpr ⟨τ, (mem_classOf G).mpr he, α, (mem_classOf G).mpr rfl, hne'⟩)
    have hmid' (e) : (edgeMultiset γ e : ℝ) + edgeMultiset δ e =
        (edgeMultiset α e : ℝ) + edgeMultiset α e := by exact_mod_cast hmid e
    have heq : s γ + s δ = s α + s α := by
      simp only [s, score, ← sum_add_distrib, ← mul_add, hmid']
    have hγ := hmax γ
    have hδ := hmax δ
    have hg' := hm γ (mem_filter.mpr ⟨mem_univ _, by linarith only [hγ, hδ, heq, hα]⟩)
    have hd' := hm δ (mem_filter.mpr ⟨mem_univ _, by linarith only [hγ, hδ, heq, hα]⟩)
    have hlt : norm α + norm α < norm γ + norm δ := by
      unfold norm
      rw [← sum_add_distrib, ← sum_add_distrib]
      obtain ⟨e, he⟩ := not_forall.mp (mt funext hg)
      refine sum_lt_sum (fun i _ => ?_) ⟨e, mem_univ _, ?_⟩
      · have hi := hmid' i
        nlinarith only [sq_nonneg ((edgeMultiset γ i : ℝ) - edgeMultiset α i),
          congrArg (fun z : ℝ => z ^ 2) (show (edgeMultiset δ i : ℝ) =
            2 * edgeMultiset α i - edgeMultiset γ i by linarith)]
      · have hi := hmid' e
        have hne : (edgeMultiset γ e : ℝ) ≠ edgeMultiset α e := by exact_mod_cast he
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
          congrArg (fun z : ℝ => z ^ 2) (show (edgeMultiset δ e : ℝ) =
            2 * edgeMultiset α e - edgeMultiset γ e by linarith)]
    exact hlt.not_ge (add_le_add hg' hd')
  · intro r T
    have h := hmax (Function.update α r T)
    simp only [s, score_eq_sum_treeScore] at h
    rw [← add_sum_erase _ _ (mem_univ r), ← add_sum_erase _
      (fun k => treeScore w (α k)) (mem_univ r), Function.update_self] at h
    have heq : (∑ k ∈ univ.erase r, treeScore w (Function.update α r T k)) =
        ∑ k ∈ univ.erase r, treeScore w (α k) :=
      sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [heq] at h
    exact le_of_add_le_add_right h

theorem uniqueFamilies_finite_nonempty (hConn : ∀ a b, ReflTransGen G a b) :
    {α | IsUniquelyConstructable G α}.Finite ∧
      {α | IsUniquelyConstructable G α}.Nonempty := by
  obtain ⟨α, hu, _⟩ := exists_unique_maximizer G hConn 0
  exact ⟨Set.toFinite _, α, hu⟩

/-- One family works for the entire ray of a simple cycle and all potentials and
edge data at once. The completed tree on each cycle root is the same digraph. -/
theorem exists_zero_energy_on_cycle (hConn : ∀ a b, ReflTransGen G a b)
    (C : SimpleDirectedCycle G) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ IsDominant G α ∧
      ∀ (t : ℝ) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ),
        circulationEnergy (t • cycleCirculation C) v d α = 0 := by
  obtain ⟨h, hedge, hC, hfall⟩ := exists_functional_digraph_unique_cycle hConn C
  let w (e : Fin N × Fin N) : ℝ := if h e.1 = e.2 then 0 else -1
  obtain ⟨α, hu, hmax⟩ := exists_unique_maximizer G hConn w
  refine ⟨α, hu, (all_N_si1 G α).mp hu, fun t v d => ?_⟩
  let total := ∑ x, d (x, h x)
  have hc (x : ↥C.vertices) : G_factor d α x.val + d (x.val, (C.next x).val) = total := by
    obtain ⟨T, ht, hs⟩ := cycle_remove_arc_rootedTree h C x.val x.property hedge hC hfall d
    have ht' (y) (hy : y ≠ x.val) : T.parent y = h y := by simp [ht, removeArcParent, hy]
    have hw : treeScore w T = 0 :=
      sum_eq_zero fun y hy => by simp [w, ht' y (mem_erase.mp hy).1]
    have hn (y) : w (y, (α x.val).parent y) ≤ 0 := by unfold w; split <;> norm_num
    have hzero : treeScore w (α x.val) = 0 := le_antisymm
      (sum_nonpos fun y _ => hn y) (hw ▸ hmax x.val T)
    have heq : α x.val = T := by
      apply RootedTree.ext
      funext y
      by_cases hy : y = x.val
      · rw [hy, T.root_fixed, (α x.val).root_fixed]
      have he := (sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp hzero y
        (mem_erase.mpr ⟨hy, mem_univ _⟩)
      rw [ht' y hy]
      by_contra hne
      simp [w, Ne.symm hne] at he
    rw [G_factor_eq_cutTreeScore, heq, hs, hC x.val x.property]
    exact sub_add_cancel _ _
  rw [circulationEnergy_smul, circulationEnergy, cycleCirculation_sum]
  simp only [hc, ← sum_mul, sum_sub_distrib,
    Equiv.sum_comp C.next (fun x => v x.val), sub_self, zero_mul, mul_zero]

end

end FancherHorowitz.FixedWDAndSI1
