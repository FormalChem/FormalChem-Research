module

public import FormalChemResearch.ZZUnimodality.Geometry

@[expose] public section
namespace FormalChemResearch.ZZ
open SimpleGraph Finset
open scoped Classical

theorem tree_of_leaf {V : Type} [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    {v : V} (h : ∃! w, G.Adj v w) (ht : (G.induce {v}ᶜ).IsTree) : G.IsTree := by
  apply isTree_of_minimal_connected
  refine ⟨hc, ?_⟩
  intro D hd hle
  obtain ⟨w,hw,hu⟩ := h
  obtain ⟨z,hz⟩ := (hd.preconnected v w).nonempty_neighborSet_left hw.ne
  have hsame : ∀ y, G.Adj v y → D.Adj v y := by
    intro y hy
    rw [hu y hy, ← hu z (hle hz)]
    exact hz
  have hdeg : D.degree v = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨w,hsame _ hw,fun y hy => hu y (hle hy)⟩
  have sub : D.induce {v}ᶜ ≤ G.induce {v}ᶜ := fun _ _ h => hle h
  have hback := (isTree_iff_minimal_connected.mp ht).2
    (hd.induce_compl_singleton_of_degree_eq_one hdeg) sub
  intro a b hab
  by_cases ha : a = v
  · subst a; exact hsame _ hab
  by_cases hb : b = v
  · subst b; exact (hsame _ hab.symm).symm
  exact hback (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) hab

def eraseIso (H : System) (v : H) :
    (dualGraph H).induce {v}ᶜ ≃g dualGraph (H.erase v.val) where
  toFun x := ⟨x.val.val,mem_erase.mpr ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩
  invFun x := ⟨⟨x.val,(mem_erase.mp x.property).2⟩, fun e =>
    (mem_erase.mp x.property).1 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem dual_tree {H : System} (h : Catacondensed H) : (dualGraph H).IsTree := by
  induction h with
  | start a => exact IsTree.of_subsingleton
  | @attach H a hh fresh h ih =>
    let v : ↥(insert a H) := ⟨a,mem_insert_self ..⟩
    apply tree_of_leaf (connected (.attach hh fresh h)) (v := v)
    · obtain ⟨b,⟨hb,ha⟩,hu⟩ := h
      refine ⟨⟨b,mem_insert_of_mem hb⟩,ha,?_⟩
      intro c hc
      have he : c.val ≠ a := fun e => hc.ne (Subtype.ext e.symm)
      exact Subtype.ext (hu c.val ⟨(mem_insert.mp c.property).resolve_left he,hc⟩)
    · apply (eraseIso _ v).isTree_iff.mpr
      change (dualGraph ((insert a H).erase a)).IsTree
      rwa [erase_insert fresh]

theorem of_dual_tree (H : System) (h : (dualGraph H).IsTree) : Catacondensed H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    rcases subsingleton_or_nontrivial ↥H with hsub|hn
    · obtain ⟨v⟩ := h.connected.nonempty
      have eq : H = {v.val} := by
        ext a
        rw [mem_singleton]
        exact ⟨fun ha => congrArg Subtype.val (hsub.elim ⟨a,ha⟩ v),
          fun e => e.symm ▸ v.property⟩
      rw [eq]
      exact .start _
    obtain ⟨v,hv⟩ := h.exists_vert_degree_one_of_nontrivial
    have he := (eraseIso H v).isTree_iff.mp
      ⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce _⟩
    have hc := ih _ (erase_ssubset v.property) he
    obtain ⟨w,hw,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    have hm : w.val ∈ H.erase v.val :=
      mem_erase.mpr ⟨fun e => hw.ne (Subtype.ext e.symm),w.property⟩
    have hu' : ∃! b, b ∈ H.erase v.val ∧ Adj v.val b :=
      ⟨w.val,⟨hm,hw⟩,fun b hb => congrArg Subtype.val
        (hu ⟨b,(mem_erase.mp hb.1).2⟩ hb.2)⟩
    simpa [insert_erase v.property] using Catacondensed.attach hc (notMem_erase _ _) hu'

theorem catacondensed_iff_tree (H : System) : Catacondensed H ↔ (dualGraph H).IsTree :=
  ⟨dual_tree,of_dual_tree H⟩

end FormalChemResearch.ZZ
