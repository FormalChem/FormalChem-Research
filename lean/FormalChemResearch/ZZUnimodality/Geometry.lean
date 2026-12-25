module

public import FormalChemResearch.ZZUnimodality.HexagonalSystem

@[expose] public section
namespace FormalChemResearch.ZZ
open Finset

def shift (a x : Cell) : Vertex := (x.1+(a.1-a.2), x.2+(a.1+2*a.2))

theorem shift_inj (a : Cell) : Function.Injective (shift a) := by
  intro x y
  simp [shift, Prod.ext_iff]

theorem edge_inj (a : Cell) : Function.Injective (Sym2.map (shift a)) := by
  intro x y
  induction x using Sym2.ind with
  | _ u v =>
    induction y using Sym2.ind with
    | _ w z => simp [(shift_inj a).eq_iff]

theorem shift_corner (a b : Cell) (i : Fin 6) :
    corner (a+b) i = shift a (corner b i) := by
  simp [corner, shift]
  omega

theorem v_shift (a b : Cell) :
    vertices {a+b} = (vertices {b}).image (shift a) := by
  simp [vertices, image_image, Function.comp_def]
  exact congrArg (fun f => univ.image f) (funext (shift_corner a b))

theorem e_shift (a b : Cell) :
    edges {a+b} = (edges {b}).image (Sym2.map (shift a)) := by
  simp [edges, image_image, Function.comp_def, side]
  apply congrArg (fun f : Fin 6 → Edge => univ.image f)
  funext i
  simp [side, shift_corner]

theorem six_edges (a : Cell) : (edges {a}).card = 6 := by
  have h := e_shift a 0
  rw [add_zero] at h
  rw [h, card_image_of_injective _ (edge_inj a)]
  decide +kernel

theorem common {a b : Cell} (h : Adj a b) :
    (vertices {a} ∩ vertices {b}).card = 2 ∧
    (edges {a} ∩ edges {b}).card = 1 := by
  obtain ⟨i,rfl⟩ := h
  have hv := v_shift a 0
  have he := e_shift a 0
  rw [add_zero] at hv he
  rw [hv, he, v_shift, e_shift, ← image_inter _ _ (shift_inj a),
    ← image_inter _ _ (edge_inj a), card_image_of_injective _ (shift_inj a),
    card_image_of_injective _ (edge_inj a)]
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1000000 in
theorem contact {a b : Cell} (hn : a ≠ b) {v : Vertex}
    (ha : v ∈ vertices {a}) (hb : v ∈ vertices {b}) : Adj a b := by
  simp only [vertices, singleton_biUnion, mem_image] at ha hb
  obtain ⟨i,_,rfl⟩ := ha
  obtain ⟨j,_,he⟩ := hb
  rw [adj_iff_bounds]
  refine ⟨hn, ?_⟩
  simp only [ne_eq, Prod.ext_iff] at hn
  fin_cases i <;> fin_cases j <;> simp [corner, dir] at he <;> omega

theorem edge_contact {a b : Cell} (hn : a ≠ b) {e : Edge}
    (ha : e ∈ edges {a}) (hb : e ∈ edges {b}) : Adj a b := by
  simp only [edges, singleton_biUnion, mem_image] at ha hb
  obtain ⟨i,_,rfl⟩ := ha
  obtain ⟨j,_,he⟩ := hb
  apply contact (v := corner a i) hn
  · simp [vertices]
  · simp only [vertices, singleton_biUnion, mem_image]
    rcases Sym2.eq_iff.mp he with h|h
    · exact ⟨j,mem_univ _,h.1⟩
    · exact ⟨j+1,mem_univ _,h.2⟩

theorem attach_count {α : Type} [DecidableEq α] (f : Cell → Finset α)
    (hc : ∀ {a b}, a ≠ b → ∀ {x}, x ∈ f a → x ∈ f b → Adj a b)
    {a : Cell} {H : System} (fresh : a ∉ H)
    {b : Cell} (hb : b ∈ H ∧ Adj a b) (hu : ∀ c, c ∈ H ∧ Adj a c → c = b) :
    ((insert a H).biUnion f).card + (f a ∩ f b).card =
    (f a).card + (H.biUnion f).card := by
  have h : f a ∩ H.biUnion f = f a ∩ f b := by
    ext x
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨hx,c,hc',hy⟩
      have eq := hu c ⟨hc',hc (by rintro rfl; contradiction) hx hy⟩
      exact ⟨hx,eq ▸ hy⟩
    · exact fun ⟨hx,hy⟩ => ⟨hx,b,hb.1,hy⟩
  rw [biUnion_insert, ← h, card_union_add_card_inter]

theorem counts {H : System} (h : Catacondensed H) :
    (vertices H).card = 4*H.card+2 ∧ (edges H).card = 5*H.card+1 := by
  induction h with
  | start a => rw [six_vertices, six_edges, card_singleton]; decide
  | @attach H a _ fresh h ih =>
    obtain ⟨b,hb,hu⟩ := h
    have hv := attach_count (fun c => univ.image (corner c))
      (by simpa only [vertices, singleton_biUnion] using @contact) fresh hb hu
    have he := attach_count (fun c => univ.image (side c))
      (by simpa only [edges, singleton_biUnion] using @edge_contact) fresh hb hu
    have cn := common hb.2
    have va := six_vertices a
    have ea := six_edges a
    rw [card_insert_of_notMem fresh]
    simp only [vertices, edges, singleton_biUnion] at ih cn va ea ⊢
    omega

theorem connected {H : System} (h : Catacondensed H) : (dualGraph H).Connected := by
  induction h with
  | start a => exact SimpleGraph.Connected.of_subsingleton
  | @attach H a _ _ h ih =>
    obtain ⟨b,⟨hb,ha⟩,_⟩ := h
    let ι : dualGraph H →g dualGraph (insert a H) :=
      ⟨fun v => ⟨v.val, mem_insert_of_mem v.property⟩, fun {_ _} e => e⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨ι ⟨b,hb⟩, ?_⟩
    rintro ⟨c,hc⟩
    rcases mem_insert.mp hc with rfl|hc'
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.Adj.symm
      exact ha
    · exact (ih.preconnected ⟨b,hb⟩ ⟨c,hc'⟩).map ι

theorem benzenoid {H : System} (h : Catacondensed H) : IsBenzenoid H := by
  have hc := connected h
  obtain ⟨v⟩ := hc.nonempty
  have := counts h
  exact ⟨⟨v,v.property⟩,hc,by omega⟩

end FormalChemResearch.ZZ
