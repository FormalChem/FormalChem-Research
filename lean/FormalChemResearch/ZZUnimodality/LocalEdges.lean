module

public import FormalChemResearch.ZZUnimodality.Kekule

@[expose] public section
namespace FormalChemResearch.ZZ
open Finset

def TwoClasses (H : System) := ∀ a ∈ H, residue a ≤ 1
def RingEdge (a : Cell) (v w : Vertex) := s(v,w) ∈ edges {a}
def Other (a : Cell) (v w : Vertex) := RingEdge a v w ∧ partner v ≠ w

variable {H : System} {a b : Cell} {v w x : Vertex}

theorem vertex_mem : v ∈ vertices H ↔ ∃ a ∈ H, v ∈ vertices {a} := by
  simp only [vertices,mem_biUnion,singleton_biUnion]

theorem edge_mem : s(v,w) ∈ edges H ↔ ∃ a ∈ H, RingEdge a v w := by
  simp only [edges,mem_biUnion,RingEdge,singleton_biUnion]

theorem RingEdge.symm (h : RingEdge a v w) : RingEdge a w v := by
  unfold RingEdge
  rwa [Sym2.eq_swap]

theorem RingEdge.ends (h : RingEdge a v w) : v ∈ vertices {a} ∧ v ≠ w := by
  simp only [RingEdge,edges,singleton_biUnion,mem_image,side,Sym2.eq_iff] at h
  obtain ⟨i,_,hi⟩ := h
  have he : corner a i ≠ corner a (i+1) := fun e =>
    (show i ≠ i+1 by fin_cases i <;> decide) (corner_injective a e)
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by simp [vertices],he⟩
  · exact ⟨by simp [vertices],he.symm⟩

theorem edge_index (i : Fin 6) :
    RingEdge a (corner a i) w ↔ ∃ j : Fin 6, (j = i+1 ∨ i = j+1) ∧ corner a j = w := by
  simp only [RingEdge,edges,singleton_biUnion,mem_image,side,Sym2.eq_iff,
    (corner_injective a).eq_iff,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨rfl,h⟩|⟨h,rfl⟩⟩
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  · rintro ⟨j,h,rfl⟩
    rcases h with rfl|rfl
    · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨rfl,rfl⟩⟩

theorem base_edge (ha : residue a ≤ 1) (hv : v ∈ vertices {a}) :
    RingEdge a v (partner v) ∧ partner (partner v) = v := by
  simp [vertices] at hv
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,hj,he,hf⟩ := local_partner ha i
  rw [he]
  exact ⟨(edge_index i).mpr ⟨j,hj,rfl⟩,hf⟩

theorem other_unique (ha : residue a ≤ 1) (hv : v ∈ vertices {a}) :
    ∃! w, Other a v w := by
  simp [vertices] at hv
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,hj,he,_⟩ := local_partner ha i
  have hk : ∀ i j : Fin 6, (j = i+1 ∨ i = j+1) →
      ∃! k : Fin 6, (k = i+1 ∨ i = k+1) ∧ j ≠ k := by unfold ExistsUnique; decide +kernel
  obtain ⟨k,⟨hc,hn⟩,hu⟩ := hk i j hj
  refine ⟨corner a k,⟨(edge_index i).mpr ⟨k,hc,rfl⟩,he.symm ▸
    (corner_injective a).ne hn⟩,?_⟩
  rintro y ⟨hy,hn'⟩
  obtain ⟨l,hl,rfl⟩ := (edge_index i).mp hy
  exact congrArg _ (hu l ⟨hl,fun e => hn' (he.trans (congrArg _ e))⟩)

theorem Other.symm (h : Other a v w) (ha : residue a ≤ 1) : Other a w v := by
  refine ⟨h.1.symm,fun he => h.2 ?_⟩
  exact (congrArg partner he.symm).trans (base_edge ha h.1.symm.ends.1).2

theorem common_partner (ha : residue a ≤ 1) (hb : residue b ≤ 1) (hne : a ≠ b)
    (hv : v ∈ vertices {a}) (hv' : v ∈ vertices {b}) :
    vertices {a} ∩ vertices {b} = {v, partner v} := by
  have e := (base_edge ha hv).1
  have f := (base_edge hb hv').1
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_inter.mpr ⟨hv,hv'⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨e.symm.ends.1,f.symm.ends.1⟩))
  · rw [(common (contact hne hv hv')).1,card_pair e.ends.2]

theorem Other.private_cell (h : Other a v w) (ha : residue a ≤ 1) (hb : residue b ≤ 1)
    (h' : RingEdge b v w) : a = b := by
  by_contra hn
  have hw : w ∈ vertices {a} ∩ vertices {b} := mem_inter.mpr
    ⟨h.1.symm.ends.1,h'.symm.ends.1⟩
  rw [common_partner ha hb hn h.1.ends.1 h'.ends.1,mem_insert,mem_singleton] at hw
  exact hw.elim h.1.ends.2.symm h.2.symm

end FormalChemResearch.ZZ
