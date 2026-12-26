module

public import FormalChemResearch.CatalysisHopfERK.Ghost

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial Filter

theorem negative_root {P : ℝ[X]} (hp : 0 < P.eval 0) (hl : 0 < P.leadingCoeff)
    (ho : Odd P.natDegree) : ∃ x < 0, P.eval x = 0 := by
  have hne : P ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨x,hx,hr⟩ := ((eventually_lt_atBot (0 : ℝ)).and
    ((P.tendsTo_atBot_div_nhds_one hne).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have hs : P.eval x < 0 := by
    have hn := mul_neg_of_pos_of_neg hl (ho.pow_neg hx)
    exact (div_pos_iff.mp hr).resolve_left (fun h => hn.not_gt h.2) |>.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hx.le P.continuous.continuousOn ⟨hs,hp⟩
  exact ⟨t,ht.2,he⟩

/-- Remove one copy of each extraneous root before counting physical ratios.
The second root may coincide with a physical ratio only at a double root. -/
theorem count_physical {P : ℝ[X]} (hne : P ≠ 0) {l g : ℝ}
    (hl : l < 0) (hg : 0 < g) (pl : P.eval l = 0) (pg : P.eval g = 0)
    (T : Finset ℝ) (ht : ∀ x ∈ T, 0 < x ∧ P.eval x = 0)
    (hd : g ∈ T → (X - C g)^2 ∣ P) : T.card + 2 ≤ P.natDegree := by
  classical
  have gl : g ≠ l := (hl.trans hg).ne'
  have ml := (mem_roots hne).mpr (show P.IsRoot l from pl)
  have mg := (mem_roots hne).mpr (show P.IsRoot g from pg)
  have mg' := (Multiset.mem_erase_of_ne gl.symm).mpr ml
  have sub : T ⊆ (P.roots.erase g |>.erase l).toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Multiset.mem_erase_of_ne (hl.trans (ht x hx).1).ne']
    by_cases h : x = g
    · subst x
      have two := roots.le_of_dvd hne (hd hx)
      have hc := Multiset.count_le_of_le g two
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      simp [roots_pow] at hc ⊢
      omega
    rw [Multiset.mem_erase_of_ne h]
    exact (mem_roots hne).mpr (ht x hx).2
  have bound := (Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)
  have cut := Multiset.card_erase_lt_of_mem mg
  have cut' := Multiset.card_erase_lt_of_mem mg'
  have deg := card_roots' P
  omega

end CatalysisHopfERK.ERK
