module

public import FormalChemResearch.CatalysisHopfERK.Counting

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

/-- Select an intervening level point in each consecutive gap. -/
theorem interlace (P : ℝ → Prop) (S : Finset ℝ) (h : ∀ a ∈ S, P a)
    (gap : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ t ∈ Set.Ioo a b, P t) :
    ∃ T : Finset ℝ, 2*S.card ≤ T.card+1 ∧ ∀ t ∈ T, P t ∧ ∃ a ∈ S, t ≤ a := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a S ha ih =>
    have hn : a ∉ S := fun e => (ha a e).false
    have pa := h a (Finset.mem_insert_self _ _)
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨{a},by simp,by simpa using pa⟩
    have sub : S ⊆ insert a S := Finset.subset_insert _ _
    obtain ⟨T,ct,ht⟩ := ih (fun x hx => h x (sub hx))
      (fun x hx y hy => gap x (sub hx) y (sub hy))
    obtain ⟨t,⟨lt,gt⟩,pt⟩ := gap _ (sub (S.max'_mem ne)) a (Finset.mem_insert_self _ _)
      (ha _ (S.max'_mem ne))
    have small (v : ℝ) (hv : v ∈ T) : v < t := by
      obtain ⟨b,hb,le⟩ := (ht v hv).2
      exact le.trans_lt ((S.le_max' b hb).trans_lt lt)
    have nt : t ∉ T := fun e => (small _ e).false
    have na : a ∉ insert t T := by
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨gt.ne', fun e => (small _ e).not_ge gt.le⟩
    refine ⟨insert a (insert t T),?_,?_⟩
    · rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nt,
        Finset.card_insert_of_notMem hn]
      omega
    intro v hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact ⟨pa,_,Finset.mem_insert_self _ _,le_rfl⟩
    · exact ⟨pt,_,Finset.mem_insert_self _ _,gt.le⟩
    · exact ⟨(ht v hv).1,_,Finset.mem_insert_self _ _,(small v hv).le.trans gt.le⟩

end CatalysisHopfERK.ERK
