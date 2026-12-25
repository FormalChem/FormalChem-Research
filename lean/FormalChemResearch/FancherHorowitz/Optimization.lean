module

public import FormalChemResearch.FancherHorowitz.Trees

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree

variable {V E : Type} (G : Graph V E)

def cost (w : E → ℝ) (T : Finset E) := ∑ e ∈ T, w e

def Optimal (w : E → ℝ) (r : V) (T : Finset E) : Prop :=
  Tree G r T ∧ ∀ U, Tree G r U → cost w T ≤ cost w U

open scoped Classical in
def exitCost (C : Set V) (e : E) : ℝ :=
  if G.tail e ∈ C ∧ G.head e ∉ C then 1 else 0

open scoped Classical in
def floorCost (C : Set V) (r : V) : ℝ := if r ∈ C then 0 else 1

theorem exit_lower {r : V} {T : Finset E} (ht : Tree G r T) {C : Set V}
    (hc : C.Nonempty) : floorCost C r ≤ cost (exitCost G C) T := by
  classical
  have hn (e : E) : 0 ≤ exitCost G C e := by unfold exitCost; split <;> norm_num
  unfold floorCost
  split
  · exact sum_nonneg fun e _ => hn e
  · rename_i hr
    obtain ⟨e, he, ht', hh⟩ := ht.1 C hc hr
    have h := single_le_sum (f := exitCost G C) (fun i _ => hn i) he
    simpa [exitCost, ht', hh, cost] using h

variable [Fintype E]

theorem optimum (hs : Strong G) (w : E → ℝ) (r : V) : ∃ T, Optimal G w r T := by
  classical
  obtain ⟨T, _, ht⟩ := prune G (drains_univ G hs r)
  obtain ⟨U, hu, hm⟩ := exists_min_image (univ.filter (Tree G r)) (cost w)
    ⟨T, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun W h => hm W (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

theorem penalty (hs : Strong G) {r : V} {T Z : Finset E} {C : Set V} {w : E → ℝ}
    (hc : C.Nonempty) (hi : Inside G C Z) (hw : ∀ e, 0 ≤ w e) (hz : ∀ e ∈ Z, w e = 0)
    (ht : Optimal G (w + exitCost G C) r T) :
    Optimal G w r T ∧ cost (exitCost G C) T = floorCost C r := by
  classical
  obtain ⟨P, hp⟩ := optimum G hs w r
  obtain ⟨U, hu, hsub, hout, hone⟩ := repair G hp.1.1 hi
  have hw' : cost w U ≤ cost w P := by
    have sub : U ⊆ P ∪ Z := fun e he => mem_union.mpr (hsub e he)
    calc
      _ ≤ cost w (P ∪ Z) := sum_le_sum_of_subset_of_nonneg sub fun e _ _ => hw e
      _ = cost w P := (sum_subset subset_union_left (fun e he hn =>
        hz e ((mem_union.mp he).resolve_left hn))).symm
  have he : cost (exitCost G C) U = floorCost C r := by
    unfold floorCost cost
    split
    · rename_i hr
      apply sum_eq_zero
      intro e he
      exact ite_eq_right (fun h => hout e he h.1 h.2 hr)
    · rename_i hr
      obtain ⟨e, he, ht', hh⟩ := hu.1 C hc hr
      rw [sum_eq_single_of_mem e he]
      · exact ite_eq_left ⟨ht', hh⟩
      · exact fun b hb hn => ite_eq_right fun h => hn (hone b hb h.1 h.2 e he ht' hh)
  have hadd (S : Finset E) :
      cost (w + exitCost G C) S = cost w S + cost (exitCost G C) S := sum_add_distrib
  have h := ht.2 U hu
  rw [hadd, hadd, he] at h
  have hl := exit_lower G ht.1 hc
  have hm := hp.2 T ht.1
  exact ⟨⟨ht.1, fun W hW => le_trans (by linarith : cost w T ≤ cost w P)
    (hp.2 W hW)⟩, by linarith⟩

variable [Fintype V]

def UniqueFamily (F : V → Finset E) : Prop :=
  (∀ r, Tree G r (F r)) ∧ ∀ H : V → Finset E, (∀ r, Tree G r (H r)) →
    (∀ w : E → ℝ, ∑ r, cost w (H r) = ∑ r, cost w (F r)) → H = F

abbrev Family := {F : V → Finset E // UniqueFamily G F}

/-- Lexicographically discard an arc at each root whenever feasible.
Equality of the aggregate counts forces all competing rows through each restriction. -/
private theorem refine_rows (P : V → Finset E → Prop) (hp : ∀ r, ∃ T, P r T)
    (S : Finset E) :
    ∃ F : V → Finset E, (∀ r, P r (F r)) ∧
      ∀ H : V → Finset E, (∀ r, P r (H r)) →
        (∀ w : E → ℝ, ∑ r, cost w (H r) = ∑ r, cost w (F r)) →
        ∀ r e, e ∈ S → (e ∈ H r ↔ e ∈ F r) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    choose F hF using hp
    exact ⟨F, hF, by simp⟩
  | @insert e S _ ih =>
    let w (i : E) : ℝ := if i = e then 1 else 0
    let R (r : V) (T : Finset E) := P r T ∧ ∀ U, P r U → cost w T ≤ cost w U
    have hr (r : V) : ∃ T, R r T := by
      obtain ⟨T, ht⟩ := hp r
      obtain ⟨U, hu, hm⟩ := exists_min_image (univ.filter (P r)) (cost w)
        ⟨T, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
      exact ⟨U, (mem_filter.mp hu).2, fun W h => hm W (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    obtain ⟨F, hf, hrec⟩ := ih R hr
    refine ⟨F, fun r => (hf r).1, ?_⟩
    intro H hh he
    have eq (r : V) : cost w (F r) = cost w (H r) :=
      (sum_eq_sum_iff_of_le (fun i _ => (hf i).2 _ (hh i))).mp (he w).symm r (mem_univ _)
    intro r i hi
    rcases mem_insert.mp hi with rfl | h
    · have h := eq r
      simp [cost, w] at h
      split_ifs at h <;> simp_all
    exact hrec H (fun a => ⟨hh a, fun T ht => (eq a).symm.le.trans ((hf a).2 T ht)⟩) he r i h

theorem unique_optimum (hs : Strong G) (w : E → ℝ) :
    ∃ F : Family G, ∀ r, Optimal G w r (F.val r) := by
  classical
  obtain ⟨F, hf, hu⟩ := refine_rows (Optimal G w) (optimum G hs w) univ
  refine ⟨⟨F, fun r => (hf r).1, ?_⟩, hf⟩
  intro H hh he
  have eq (r : V) : cost w (F r) = cost w (H r) :=
    (sum_eq_sum_iff_of_le (fun i _ => (hf i).2 _ (hh i))).mp (he w).symm r (mem_univ _)
  exact funext fun r => Finset.ext fun e => hu H
    (fun a => ⟨hh a, fun T ht => (eq a).symm.le.trans ((hf a).2 T ht)⟩) he r e (mem_univ _)

end FormalChemResearch.FancherHorowitz
