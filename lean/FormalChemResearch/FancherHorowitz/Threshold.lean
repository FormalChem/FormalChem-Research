module

public import FormalChemResearch.FancherHorowitz.MinorThreshold
public import FormalChemResearch.FancherHorowitz.FourMixture
public import FormalChemResearch.FancherHorowitz.FiveSeparator

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Relation

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]

theorem minor_order {V : Type} [Fintype V] {R : V → V → Prop}
    (h : HasK4Minor R) : 4 ≤ Fintype.card V := by
  obtain ⟨s,hn,hd,_⟩ := h
  choose f hf using hn
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    exact Finset.disjoint_left.mp (hd hne) (hf i) (he.symm ▸ hf j)
  simpa using Fintype.card_le_of_injective f hi

theorem small_state_hulls (hn : N ≤ 4) (hl : ∀ i, ¬ G i i)
    (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin N → Fin N → ℝ) (hp : ∀ i j, G i j → 0 < W i j) :
    StrictHull G W ∧ Hull G W ∧ CenteredHull G W := by
  have ha : Hull G W := by
    by_cases he : N = 4
    · subst N
      exact conjectureA_of_spanning_supergraph (H := G) (G := K4)
        (fun i j hij e => hl i (e.symm ▸ hij)) (trees_of_strongly_connected hc)
        conjectureA_K4 W hp
    have hm : NoK4Minor (underlyingUndir G) := by
      intro h
      have hN := minor_order h
      rw [Fintype.card_fin] at hN
      omega
    exact (conjectureADom_noK4Minor hl hc hm W hp).toConjectureA
  refine ⟨?_,ha,(conjectureA_iff_conjectureB (treeSum_pos_of_connected hc hp)).mp ha⟩
  obtain ⟨p,⟨hnn,hs,ht⟩,hm⟩ := ha
  exact ⟨p,hnn,fun A h => hs A (fun hu => h ((profile_si1 A).mp hu)),ht,hm⟩

theorem sharp_state_threshold (n : ℕ) :
    (∀ (H : Fin n → Fin n → Prop) [DecidableRel H], (∀ i, ¬ H i i) →
      (∀ i j, ReflTransGen H i j) → ∀ w, (∀ i j, H i j → 0 < w i j) →
      Hull H w ∧ CenteredHull H w) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨w,hp,_,ha,_⟩ := Five.not_conjectureB_completeGraph_all_ge_five n hgt
    apply ha
    refine (h (completeDigraph n) (fun _ h => h rfl) ?_ w hp).1
    intro i j
    by_cases he : i = j
    · subst j
      exact .refl
    exact .single he
  intro hn _ _ hl hc w hp
  exact (small_state_hulls hn hl hc w hp).2

end FormalChemResearch.FancherHorowitz.FiniteGraph
