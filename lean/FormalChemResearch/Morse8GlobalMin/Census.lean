module

public import FormalChemResearch.Morse8GlobalMin.Quadratic

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open scoped BigOperators

/-! ### Coverage of the weak-graph census by single-edge extensions -/

abbrev Layer := List (ℕ × ℕ)

variable {N : ℕ}

section Vertex

variable [NeZero N]

def vertex (w : ℕ) (i : Fin N) : Fin N := Fin.ofNat N ((w >>> (3 * i.val)) % 8)

def validMove (g : Finset (EdgePair N)) (dest : Layer) (e : EdgePair N) (w : ℕ) : Bool :=
  let p := vertex (N := N) w
  let q := vertex (N := N) (w >>> 24)
  decide (∀ i, q (p i) = i) &&
    match dest[w >>> 48]? with
    | none => false
    | some row => decide ((insert e g).image (rename (vertex (N := N) w)) = indexedGraph N row.1)

def layerCheck (N : ℕ) [NeZero N] (src dest : Layer) : Bool :=
  src.all fun row =>
    decide (∀ e ∈ unorderedPairs N, e ∉ indexedGraph N row.1 →
      validMove (indexedGraph N row.1) dest e ((row.2 >>> (56 * edgeIndex e)) % 2 ^ 56) = true)

def CoversGraphs (N n : ℕ) (ls : Layer) : Prop :=
  ∀ g : Finset (EdgePair N), g ⊆ unorderedPairs N → g.card = n →
    ∃ (p : Equiv.Perm (Fin N)) (row : ℕ × ℕ), row ∈ ls ∧
      g.image (rename p) = indexedGraph N row.1

theorem start_graphs (N : ℕ) (ls : Layer) (h : (ls.head?).map Prod.fst = some 0) :
    CoversGraphs N 0 ls := by
  intro g _ hg
  rw [Finset.card_eq_zero.mp hg]
  cases ls with
  | nil => simp at h
  | cons row rest =>
    simp at h
    exact ⟨Equiv.refl _, row, List.mem_cons_self, by simp [h, indexedGraph]⟩

private theorem move_sound (g : Finset (EdgePair N)) (dest : Layer) (e : EdgePair N) (w : ℕ)
    (h : validMove g dest e w = true) :
    ∃ (p : Equiv.Perm (Fin N)) (row : ℕ × ℕ), row ∈ dest ∧
      (insert e g).image (rename p) = indexedGraph N row.1 := by
  unfold validMove at h
  obtain ⟨hp, hm⟩ := Bool.and_eq_true_iff.mp h
  have hq := of_decide_eq_true hp
  have hi : Function.LeftInverse (vertex (N := N) (w >>> 24)) (vertex (N := N) w) := hq
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi.injective)
  split at hm
  · contradiction
  · rename_i row hrow
    exact ⟨p, row, List.mem_of_getElem? hrow, of_decide_eq_true hm⟩

theorem extend_graphs {n : ℕ} {src : Layer} (dest : Layer)
    (hs : CoversGraphs N n src) (h : layerCheck N src dest = true) :
    CoversGraphs N (n + 1) dest := by
  intro g hg hc
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < g.card by omega)
  obtain ⟨p, row, hr, heq⟩ := hs (g.erase e) ((Finset.erase_subset _ _).trans hg)
    (by rw [Finset.card_erase_of_mem he, hc, Nat.add_sub_cancel])
  have hne : rename p e ∉ indexedGraph N row.1 := by
    rw [← heq]
    intro ha
    obtain ⟨f, hf, he'⟩ := Finset.mem_image.mp ha
    have hb := congrArg (rename p.symm) he'
    rw [restore p (hg (Finset.mem_erase.mp hf).2), restore p (hg he)] at hb
    exact (Finset.mem_erase.mp hf).1 hb
  have hv := of_decide_eq_true (List.all_eq_true.mp h row hr)
  obtain ⟨q, next, hn, hq⟩ := move_sound _ _ _ _ (hv _ (rename_mem p (hg he)) hne)
  refine ⟨p.trans q, next, hn, ?_⟩
  rw [← heq, ← Finset.image_insert, Finset.insert_erase he, Finset.image_image] at hq
  simpa only [Function.comp_def, rename_comp, Equiv.coe_trans] using hq

abbrev Covered := CoversGraphs 8
abbrev validLayer := layerCheck 8

theorem start_layer (ls : Layer) (h : (ls.head?).map Prod.fst = some 0) : Covered 0 ls :=
  start_graphs 8 ls h

theorem extend_layer {n : ℕ} {src : Layer} (dest : Layer)
    (hs : Covered n src) (h : validLayer src dest = true) : Covered (n + 1) dest :=
  extend_graphs dest hs h

end Vertex

end FormalChemResearch.Morse8GlobalMin
