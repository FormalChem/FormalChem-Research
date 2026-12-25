module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace FormalChemResearch.ZZ

abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ
abbrev Edge := Sym2 Vertex
abbrev System := Finset Cell

def dir : Fin 6 → Cell
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,1)
  | 3 => (-1,0)
  | 4 => (0,-1)
  | 5 => (1,-1)

def corner (c : Cell) (i : Fin 6) : Vertex :=
  (c.1 - c.2 + (dir i).1, c.1 + 2*c.2 + (dir i).2)

def side (c : Cell) (i : Fin 6) : Edge := s(corner c i, corner c (i+1))

def vertices (H : System) := H.biUnion fun c => Finset.univ.image (corner c)
def edges (H : System) := H.biUnion fun c => Finset.univ.image (side c)

def Adj (a b : Cell) : Prop := ∃ i, b = a + dir i

theorem adj_iff_bounds (a b : Cell) : Adj a b ↔
    a ≠ b ∧ -1 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 1 ∧ -1 ≤ b.2-a.2 ∧ b.2-a.2 ≤ 1 ∧
    -1 ≤ b.1+b.2-(a.1+a.2) ∧ b.1+b.2-(a.1+a.2) ≤ 1 := by
  simp [Adj, Fin.exists_fin_succ, Prod.ext_iff, dir]
  omega

def dualGraph (H : System) : SimpleGraph H where
  Adj a b := Adj a.val b.val
  symm := by
    constructor
    intro a b
    rw [adj_iff_bounds, adj_iff_bounds]
    rintro ⟨ne, h⟩
    exact ⟨Ne.symm ne, by omega⟩
  loopless := ⟨fun a h => ((adj_iff_bounds _ _).mp h).1 rfl⟩

def IsBenzenoid (H : System) : Prop :=
  H.Nonempty ∧ (dualGraph H).Connected ∧
    (vertices H).card + H.card = (edges H).card + 1

inductive Catacondensed : System → Prop where
  | start (a : Cell) : Catacondensed {a}
  | attach {H : System} {a : Cell} : Catacondensed H → a ∉ H →
      (∃! b, b ∈ H ∧ Adj a b) → Catacondensed (insert a H)

theorem corner_injective (a : Cell) : Function.Injective (corner a) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [corner, dir] at h ⊢

theorem six_vertices (a : Cell) : (vertices {a}).card = 6 := by
  simp [vertices, Finset.card_image_of_injective _ (corner_injective a)]

end FormalChemResearch.ZZ
