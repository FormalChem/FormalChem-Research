module

public import FormalChemResearch.FancherHorowitz.Gibbs
public import FormalChemResearch.FancherHorowitz.FiveSeparator

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Five
open OrderFive
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
abbrev Edge := Vertex × Vertex
def uniqueIndex : Fin 12 → FamilyIndex := ![(0, 0, 0, 0), (0, 0, 0, 2), (0, 4, 0, 2), (0, 4, 0, 5), (1, 1, 0, 1), (1, 1, 0, 2), (1, 4, 0, 2), (2, 2, 1, 3), (2, 4, 1, 5), (3, 3, 1, 4), (3, 3, 1, 6), (3, 4, 1, 6)]
def chord : Fin 3 → Edge := ![(0,1),(1,2),(3,4)]
def cycleEdge : Fin 3 → Edge := ![(0,2),(1,3),(3,0)]
abbrev Signature := ℕ × ℕ × ℕ
def signature (x : FamilyIndex) : Signature :=
  let z := fun j => edgeMultiset (indexedFamily x) (chord j)
  (z 0,z 1,z 2)
def shiftRows (k : Fin 8) (i : Vertex) :=
  let a := i == 4
  let b := i == 2
  ![a,b,b,a,a,b,b || a,b || a] k
def shiftScalar {R : Type} [Ring R] (k : Fin 8) (x y z : R) :=
  ![x,-y,z,x+y,x+z,-(x+y),-y,x+y+z] k
def differenceEntry (k : Fin 3) := fun e =>
  (if e = chord k then (1 : ℤ) else 0) - (if e = cycleEdge k then 1 else 0)
def shiftEntry (k : Fin 8) (i : Vertex) (a : Edge) :=
  if shiftRows k i then shiftScalar k (differenceEntry 0 a) (differenceEntry 1 a) (differenceEntry 2 a) else 0
abbrev ClassIndex := Fin 50
def keys : List Signature := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (4, 1, 1), (4, 1, 2), (4, 1, 3), (4, 2, 0), (4, 2, 1), (4, 2, 2), (4, 2, 3)]
def classSignature (i : ClassIndex) := keys[i.val]?.getD (0,0,0)
def classOf (i : FamilyIndex) := Fin.ofNat 50 (keys.idxOf (signature i))

set_option maxRecDepth 4096 in
private theorem classOf_signature : ∀ i, classSignature (classOf i) = signature i := by
  decide +kernel

def blocks : List (List FamilyIndex) := [
[(2, 4, 1, 5)],
[(2, 4, 1, 6), (3, 4, 1, 5)],
[(3, 4, 1, 6)],
[(2, 2, 1, 5), (2, 4, 1, 3)],
[(2, 2, 1, 6), (2, 3, 1, 5), (2, 4, 1, 4), (3, 2, 1, 5), (3, 4, 1, 3)],
[(2, 3, 1, 6), (3, 2, 1, 6), (3, 3, 1, 5), (3, 4, 1, 4)],
[(3, 3, 1, 6)],
[(2, 2, 1, 3)],
[(2, 2, 1, 4), (2, 3, 1, 3), (3, 2, 1, 3)],
[(2, 3, 1, 4), (3, 2, 1, 4), (3, 3, 1, 3)],
[(3, 3, 1, 4)],
[(0, 4, 1, 5), (2, 4, 0, 5)],
[(0, 4, 1, 6), (1, 4, 1, 5), (2, 4, 0, 6), (2, 4, 1, 2), (3, 4, 0, 5)],
[(1, 4, 1, 6), (3, 4, 0, 6), (3, 4, 1, 2)],
[(0, 2, 1, 5), (0, 4, 1, 3), (2, 0, 1, 5), (2, 2, 0, 5), (2, 4, 0, 3), (2, 4, 1, 0)],
[(0, 2, 1, 6), (0, 3, 1, 5), (0, 4, 1, 4), (1, 2, 1, 5), (1, 4, 1, 3), (2, 0, 1, 6), (2, 1, 1, 5), (2, 2, 0, 6), (2, 2, 1, 2), (2, 3, 0, 5), (2, 4, 0, 4), (2, 4, 1, 1), (3, 0, 1, 5), (3, 2, 0, 5), (3, 4, 0, 3), (3, 4, 1, 0)],
[(0, 3, 1, 6), (1, 2, 1, 6), (1, 3, 1, 5), (1, 4, 1, 4), (2, 1, 1, 6), (2, 3, 0, 6), (2, 3, 1, 2), (3, 0, 1, 6), (3, 1, 1, 5), (3, 2, 0, 6), (3, 2, 1, 2), (3, 3, 0, 5), (3, 4, 0, 4), (3, 4, 1, 1)],
[(1, 3, 1, 6), (3, 1, 1, 6), (3, 3, 0, 6), (3, 3, 1, 2)],
[(0, 2, 1, 3), (2, 0, 1, 3), (2, 2, 0, 3), (2, 2, 1, 0)],
[(0, 2, 1, 4), (0, 3, 1, 3), (1, 2, 1, 3), (2, 0, 1, 4), (2, 1, 1, 3), (2, 2, 0, 4), (2, 2, 1, 1), (2, 3, 0, 3), (2, 3, 1, 0), (3, 0, 1, 3), (3, 2, 0, 3), (3, 2, 1, 0)],
[(0, 3, 1, 4), (1, 2, 1, 4), (1, 3, 1, 3), (2, 1, 1, 4), (2, 3, 0, 4), (2, 3, 1, 1), (3, 0, 1, 4), (3, 1, 1, 3), (3, 2, 0, 4), (3, 2, 1, 1), (3, 3, 0, 3), (3, 3, 1, 0)],
[(1, 3, 1, 4), (3, 1, 1, 4), (3, 3, 0, 4), (3, 3, 1, 1)],
[(0, 4, 0, 5)],
[(0, 4, 0, 6), (0, 4, 1, 2), (1, 4, 0, 5), (2, 4, 0, 2)],
[(1, 4, 0, 6), (1, 4, 1, 2), (3, 4, 0, 2)],
[(0, 0, 1, 5), (0, 2, 0, 5), (0, 4, 0, 3), (0, 4, 1, 0), (2, 0, 0, 5), (2, 4, 0, 0)],
[(0, 0, 1, 6), (0, 1, 1, 5), (0, 2, 0, 6), (0, 2, 1, 2), (0, 3, 0, 5), (0, 4, 0, 4), (0, 4, 1, 1), (1, 0, 1, 5), (1, 2, 0, 5), (1, 4, 0, 3), (1, 4, 1, 0), (2, 0, 0, 6), (2, 0, 1, 2), (2, 1, 0, 5), (2, 2, 0, 2), (2, 4, 0, 1), (3, 0, 0, 5), (3, 4, 0, 0)],
[(0, 1, 1, 6), (0, 3, 0, 6), (0, 3, 1, 2), (1, 0, 1, 6), (1, 1, 1, 5), (1, 2, 0, 6), (1, 2, 1, 2), (1, 3, 0, 5), (1, 4, 0, 4), (1, 4, 1, 1), (2, 1, 0, 6), (2, 1, 1, 2), (2, 3, 0, 2), (3, 0, 0, 6), (3, 0, 1, 2), (3, 1, 0, 5), (3, 2, 0, 2), (3, 4, 0, 1)],
[(1, 1, 1, 6), (1, 3, 0, 6), (1, 3, 1, 2), (3, 1, 0, 6), (3, 1, 1, 2), (3, 3, 0, 2)],
[(0, 0, 1, 3), (0, 2, 0, 3), (0, 2, 1, 0), (2, 0, 0, 3), (2, 0, 1, 0), (2, 2, 0, 0)],
[(0, 0, 1, 4), (0, 1, 1, 3), (0, 2, 0, 4), (0, 2, 1, 1), (0, 3, 0, 3), (0, 3, 1, 0), (1, 0, 1, 3), (1, 2, 0, 3), (1, 2, 1, 0), (2, 0, 0, 4), (2, 0, 1, 1), (2, 1, 0, 3), (2, 1, 1, 0), (2, 2, 0, 1), (2, 3, 0, 0), (3, 0, 0, 3), (3, 0, 1, 0), (3, 2, 0, 0)],
[(0, 1, 1, 4), (0, 3, 0, 4), (0, 3, 1, 1), (1, 0, 1, 4), (1, 1, 1, 3), (1, 2, 0, 4), (1, 2, 1, 1), (1, 3, 0, 3), (1, 3, 1, 0), (2, 1, 0, 4), (2, 1, 1, 1), (2, 3, 0, 1), (3, 0, 0, 4), (3, 0, 1, 1), (3, 1, 0, 3), (3, 1, 1, 0), (3, 2, 0, 1), (3, 3, 0, 0)],
[(1, 1, 1, 4), (1, 3, 0, 4), (1, 3, 1, 1), (3, 1, 0, 4), (3, 1, 1, 1), (3, 3, 0, 1)],
[(0, 4, 0, 2)],
[(1, 4, 0, 2)],
[(0, 0, 0, 5), (0, 4, 0, 0)],
[(0, 0, 0, 6), (0, 0, 1, 2), (0, 1, 0, 5), (0, 2, 0, 2), (0, 4, 0, 1), (1, 0, 0, 5), (1, 4, 0, 0), (2, 0, 0, 2)],
[(0, 1, 0, 6), (0, 1, 1, 2), (0, 3, 0, 2), (1, 0, 0, 6), (1, 0, 1, 2), (1, 1, 0, 5), (1, 2, 0, 2), (1, 4, 0, 1), (2, 1, 0, 2), (3, 0, 0, 2)],
[(1, 1, 0, 6), (1, 1, 1, 2), (1, 3, 0, 2), (3, 1, 0, 2)],
[(0, 0, 0, 3), (0, 0, 1, 0), (0, 2, 0, 0), (2, 0, 0, 0)],
[(0, 0, 0, 4), (0, 0, 1, 1), (0, 1, 0, 3), (0, 1, 1, 0), (0, 2, 0, 1), (0, 3, 0, 0), (1, 0, 0, 3), (1, 0, 1, 0), (1, 2, 0, 0), (2, 0, 0, 1), (2, 1, 0, 0), (3, 0, 0, 0)],
[(0, 1, 0, 4), (0, 1, 1, 1), (0, 3, 0, 1), (1, 0, 0, 4), (1, 0, 1, 1), (1, 1, 0, 3), (1, 1, 1, 0), (1, 2, 0, 1), (1, 3, 0, 0), (2, 1, 0, 1), (3, 0, 0, 1), (3, 1, 0, 0)],
[(1, 1, 0, 4), (1, 1, 1, 1), (1, 3, 0, 1), (3, 1, 0, 1)],
[(0, 0, 0, 2)],
[(0, 1, 0, 2), (1, 0, 0, 2)],
[(1, 1, 0, 2)],
[(0, 0, 0, 0)],
[(0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 0)],
[(0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0)],
[(1, 1, 0, 1)]]
def classMemberList (i : ClassIndex) := blocks[i.val]?.getD []
def classMembers := fun i => List.toFinset (classMemberList i)

set_option maxRecDepth 4096 in
private theorem classSignatures_injective : ∀ c k, classSignature c = classSignature k → c = k := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem classMembers_sound : ∀ c,
    (classMemberList c).all (fun i => signature i == classSignature c) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem classMembers_complete : ∀ i, i ∈ classMemberList (classOf i) := by
  decide +kernel

private theorem mem_classMembers (c : ClassIndex) (i : FamilyIndex) :
    i ∈ classMembers c ↔ classOf i = c := by
  rw [classMembers, List.mem_toFinset]
  constructor
  · intro hi
    apply classSignatures_injective
    rw [classOf_signature]
    exact beq_iff_eq.mp (List.all_eq_true.mp (classMembers_sound c) i hi)
  · intro hi
    rw [← hi]
    exact classMembers_complete i

private theorem uniqueClasses_checked : ∀ j,
    classMembers (classOf (uniqueIndex j)) = {uniqueIndex j} := by decide +kernel

private theorem uniqueFamily (j : Fin 12) : Identifiable wheel (indexedFamily (uniqueIndex j)) := by
  intro σ hσ
  obtain ⟨i, rfl⟩ := indexedFamily_bijective.2 σ
  have hi : classOf i = classOf (uniqueIndex j) := by
    apply classSignatures_injective
    simp only [classOf_signature, signature, hσ]
  have hm := (mem_classMembers _ _).mpr hi
  rw [uniqueClasses_checked, Finset.mem_singleton] at hm
  exact congrArg indexedFamily hm

def classSize := fun c => Finset.card (classMembers c)
def classTotal (c : ClassIndex) (r : Vertex) (a : Edge) :=
  (classMembers c).sum fun i => if (indexedFamily i r).usesEdge a then (1 : ℕ) else 0
def classExcess (c : ClassIndex) : ℕ :=
  if classSignature c = (2,1,2) then 2 else
    if classSignature c ∈ [(1,1,2),(2,1,1),(3,1,1),(3,1,2)] then 1 else 0
structure Certificate where
  denominator : ℕ
  numerators : List ℕ
  deriving DecidableEq
def Certificate.coeff (t : Certificate) := fun j : Fin 12 => t.numerators[j.val]?.getD 0
def table : List (List Certificate) := [
[⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩],
  [⟨2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]⟩],
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩],
  [⟨2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]⟩],
  [⟨5, [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1]⟩],
  [⟨4, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1]⟩],
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩],
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩],
  [⟨3, [0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0]⟩],
  [⟨3, [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0]⟩],
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]⟩],
  [⟨2, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]⟩],
  [⟨5, [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2]⟩],
  [⟨3, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2]⟩],
  [⟨6, [1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 0]⟩],
  [⟨16, [0, 1, 0, 2, 0, 2, 0, 6, 1, 0, 1, 3]⟩],
  [
    ⟨14, [0, 1, 0, 0, 0, 2, 1, 3, 0, 0, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 4, 3]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 0, 0, 2, 1, 3, 0, 1, 4, 2]⟩,
    ⟨14, [0, 2, 0, 0, 0, 1, 1, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 3]⟩,
    ⟨7, [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 2, 1]⟩
  ],
  [⟨4, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0]⟩],
  [⟨4, [1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]⟩],
  [⟨12, [0, 0, 0, 0, 3, 0, 0, 8, 0, 1, 0, 0]⟩],
  [⟨12, [0, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, 0]⟩],
  [⟨4, [0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0]⟩],
  [⟨1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨4, [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩],
  [⟨3, [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1]⟩],
  [⟨6, [2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0]⟩],
  [
    ⟨18, [1, 3, 0, 3, 0, 3, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 4, 1, 2, 0, 4, 0, 0, 0, 3]⟩,
    ⟨18, [0, 3, 0, 4, 1, 3, 0, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 3, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [0, 4, 0, 3, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [0, 3, 0, 4, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 3]⟩,
    ⟨18, [0, 4, 0, 3, 2, 2, 0, 5, 0, 0, 0, 2]⟩
  ],
  [
    ⟨18, [0, 3, 0, 0, 0, 5, 2, 3, 0, 0, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 2, 2, 3]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 0, 0, 5, 2, 3, 0, 2, 2, 1]⟩,
    ⟨18, [0, 5, 0, 0, 0, 3, 2, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 3, 2, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 0, 4, 3]⟩,
    ⟨18, [0, 5, 0, 0, 0, 5, 0, 1, 0, 4, 2, 1]⟩
  ],
  [⟨2, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩],
  [⟨2, [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩],
  [⟨6, [1, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0]⟩],
  [⟨6, [0, 0, 0, 0, 3, 0, 0, 2, 0, 1, 0, 0]⟩],
  [⟨2, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]⟩],
  [⟨1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩],
  [⟨2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  [
    ⟨8, [1, 3, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1]⟩,
    ⟨8, [0, 3, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [0, 4, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [0, 3, 0, 2, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1]⟩,
    ⟨8, [0, 4, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0]⟩
  ],
  [
    ⟨10, [0, 3, 0, 0, 0, 4, 1, 1, 0, 0, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 1, 0, 1]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 0, 0, 4, 1, 1, 0, 1, 0, 0]⟩,
    ⟨10, [0, 4, 0, 0, 0, 3, 1, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 0, 1, 1]⟩,
    ⟨5, [0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0]⟩
  ],
  [⟨4, [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0]⟩],
  [⟨4, [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩],
  [⟨12, [5, 0, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0]⟩],
  [⟨12, [1, 0, 0, 0, 8, 0, 0, 3, 0, 0, 0, 0]⟩],
  [⟨4, [0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0]⟩],
  [⟨1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨2, [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩],
  [⟨1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩],
  [⟨1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨3, [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨3, [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]⟩],
  [⟨1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩]]
def certificate (i : ClassIndex) (k : Fin 8) :=
  let row := table[i.val]?.getD []
  row[k.val]?.getD (row.headD ⟨0,[]⟩)

private theorem classSize_pos : ∀ c, 0 < classSize c := by decide +kernel

def numeratorSum (i : ClassIndex) (k : Fin 8) (r : Vertex) (a : Edge) :=
  ∑ j, if (indexedFamily (uniqueIndex j) r).usesEdge a then (certificate i k).coeff j else 0
def checkCertificate (i : ClassIndex) (k : Fin 8) :=
  let z := certificate i k
  decide (0 < z.denominator) && ((∑ j, z.coeff j) == z.denominator) &&
    (List.finRange 5).all fun r => (List.finRange 5).all fun a =>
      (List.finRange 5).all fun b => if wheel a b then
        (classTotal i r (a,b) + (classExcess i : ℤ) * shiftEntry k r (a,b)) * z.denominator ==
          (classSize i : ℤ) * numeratorSum i k r (a,b) else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificates_checked : ∀ c,
    if classExcess c = 0 then checkCertificate c 0 = true
    else (List.finRange 8).all (checkCertificate c) = true := by
  decide +kernel

private theorem zeroExcess_certificate : ∀ c k, classExcess c = 0 →
    certificate c k = certificate c 0 := by decide +kernel

private theorem checkCertificate_true (c : ClassIndex) (k : Fin 8) :
    checkCertificate c k = true := by
  have h := certificates_checked c
  by_cases he : classExcess c = 0
  · rw [ite_eq_left he] at h
    simpa only [checkCertificate, zeroExcess_certificate c k he, he, Nat.cast_zero, zero_mul,
      add_zero, numeratorSum] using h
  · rw [ite_eq_right he] at h
    exact List.all_eq_true.mp h k (List.mem_finRange k)

private theorem usesEdge_false {r : Vertex} (T : Row wheel r)
    (e : Edge) (he : ¬ wheel e.1 e.2) : T.usesEdge e = false := by
  have h : ¬ (e.1 ≠ r ∧ T.parent e.1 = e.2) :=
    fun ⟨hr, hp⟩ => he (hp ▸ T.valid_edge e.1 hr)
  simp [Row.usesEdge, h]

private theorem shiftEntry_nonedge (k : Fin 8) (r : Vertex) (e : Edge)
    (he : ¬ wheel e.1 e.2) : shiftEntry k r e = 0 := by
  have hchord : ∀ j, wheel (chord j).1 (chord j).2 := by decide +kernel
  have hcycle : ∀ j, wheel (cycleEdge j).1 (cycleEdge j).2 := by decide +kernel
  have hdiff (j : Fin 3) : differenceEntry j e = 0 := by
    have hc : e ≠ chord j := fun h => he (h.symm ▸ hchord j)
    have hb : e ≠ cycleEdge j := fun h => he (h.symm ▸ hcycle j)
    simp [differenceEntry, hc, hb]
  have hzero : ∀ j : Fin 8, shiftScalar j (0 : ℤ) 0 0 = 0 := by decide +kernel
  simp [shiftEntry, hdiff, hzero]

private theorem certificate_valid (c : ClassIndex) (k : Fin 8) :
    let q := certificate c k
    0 < q.denominator ∧ (∑ j, q.coeff j) = q.denominator ∧
      ∀ (r : Vertex) (e : Edge),
        ((classTotal c r e : ℤ) + (classExcess c : ℤ) * shiftEntry k r e) * q.denominator =
          (classSize c : ℤ) * numeratorSum c k r e := by
  have h := checkCertificate_true c k
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  refine ⟨h.1.1, h.1.2, fun r e => ?_⟩
  by_cases he : wheel e.1 e.2
  · simpa only [ite_eq_left he, beq_iff_eq] using h.2 r e.1 e.2
  · simp [classTotal, numeratorSum, usesEdge_false _ e he, shiftEntry_nonedge k r e he]

noncomputable section

def ConvexWeights {I : Type} [Fintype I] (f : I → ℝ) :=
  (∀ a, 0 ≤ f a) ∧ (∑ i, f i) = 1
def mix {I J : Type} [Fintype I] (p : I → ℝ) (q : I → J → ℝ) :=
  fun j => ∑ a, p a * q a j

private theorem mix_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (f : κ → ℝ) :
    (∑ j, mix p q j * f j) = ∑ i, p i * (∑ j, q i j * f j) := by
  simp only [mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem mix_convex {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : ι → κ → ℝ} (hp : ConvexWeights p) (hq : ∀ i, ConvexWeights (q i)) :
    ConvexWeights (mix p q) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hq i).1 j), ?_⟩
  simp only [mix, Finset.sum_comm (s := (Finset.univ : Finset κ)), ← Finset.mul_sum,
    fun i => (hq i).2, mul_one, hp.2]

def shiftAction (k : Fin 8) (x y z : ℝ) :=
  fun i => if shiftRows k i then shiftScalar k x y z else 0

private theorem cancel_on_line (v : Fin 8 → Vertex → ℝ) (i j : Fin 8) (a b : ℝ)
    (ha : a ≤ 0) (hb : 0 ≤ b) (l : Vertex → ℝ)
    (hi : ∀ r, v i r = a * l r) (hj : ∀ r, v j r = b * l r) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * v k r = 0 := by
  by_cases hz : a = 0
  · refine ⟨fun k => if k = i then 1 else 0, ⟨?_, by simp⟩, fun r => ?_⟩
    · intro k
      change 0 ≤ (if k = i then (1 : ℝ) else 0)
      split <;> norm_num
    · simp [ite_mul, hi, hz]
  · have hden : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne ha hz |>.trans_le hb)
    let x := b / (b - a)
    let y := -a / (b - a)
    have hx : 0 ≤ x := div_nonneg hb hden.le
    have hy : 0 ≤ y := div_nonneg (neg_nonneg.mpr ha) hden.le
    have hxy : x + y = 1 := by
      change b / (b - a) + -a / (b - a) = 1
      rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
    have hzero : x * a + y * b = 0 := by
      change b / (b - a) * a + -a / (b - a) * b = 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      ring
    refine ⟨fun k => (if k = i then x else 0) + (if k = j then y else 0), ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    · simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hxy
    · intro r
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hi, hj, ← mul_assoc]
      rw [← add_mul, hzero, zero_mul]

def rowOneShifts : Fin 3 → Fin 8 := ![1,2,5]
def rowOneScalars (x y z : ℝ) : Fin 3 → ℝ := ![-y,z,-(x+y)]

private theorem shift_rowOne (a b c : ℝ) (i : Fin 3) (r : Vertex) :
    shiftAction (rowOneShifts i) a b c r =
      rowOneScalars a b c i * (if r == 2 then 1 else 0) := by
  fin_cases i <;> simp [rowOneShifts, rowOneScalars, shiftAction, shiftRows, shiftScalar, mul_ite]

private theorem cancelShifts_positive (a b c : ℝ) (hb : 0 < -b) (hab : 0 < -(a + b)) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * shiftAction k a b c r = 0 := by
  have hrow : a + b ≤ 0 := by linarith
  have hshift₄ (r : Vertex) : shiftAction 3 a b c r = (a + b) * (if r == 4 then 1 else 0) := by
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  by_cases ha : 0 ≤ a
  · apply cancel_on_line _ 3 0 (a + b) a hrow ha (fun r => if r == 4 then 1 else 0) hshift₄
    intro r
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  by_cases hac : 0 ≤ a + c
  · apply cancel_on_line _ 3 4 (a + b) (a + c) hrow hac
      (fun r => if r == 4 then 1 else 0) hshift₄
    intro r
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  · have hsum : a + b + c ≤ 0 := by linarith
    apply cancel_on_line _ 7 6 (a + b + c) (-b) hsum hb.le
      (fun r => if r == 2 || r == 4 then 1 else 0)
    all_goals intro r; simp [shiftAction, shiftRows, shiftScalar, mul_ite]

private theorem shiftAction_neg (k : Fin 8) (a b c : ℝ) (r : Vertex) :
    shiftAction k (-a) (-b) (-c) r = -shiftAction k a b c r := by
  unfold shiftAction
  split
  · fin_cases k <;> simp [shiftScalar] <;> ring
  · exact neg_zero.symm

private theorem cancelShifts (a b c : ℝ) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * shiftAction k a b c r = 0 := by
  by_cases hlo : ∃ i, rowOneScalars a b c i ≤ 0
  · by_cases hhi : ∃ j, 0 ≤ rowOneScalars a b c j
    · obtain ⟨i, hi⟩ := hlo
      obtain ⟨j, hj⟩ := hhi
      exact cancel_on_line _ (rowOneShifts i) (rowOneShifts j) _ _ hi hj
        (fun r => if r == 2 then 1 else 0) (shift_rowOne a b c i) (shift_rowOne a b c j)
    · push Not at hhi
      have hb : -b < 0 := hhi 0
      have hab : -(a + b) < 0 := hhi 2
      obtain ⟨p, hp, hz⟩ := cancelShifts_positive (-a) (-b) (-c) (by linarith) (by linarith)
      refine ⟨p, hp, fun r => ?_⟩
      simpa only [shiftAction_neg, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hz r
  · push Not at hlo
    exact cancelShifts_positive a b c (hlo 0) (hlo 2)

def certWeights (i : ClassIndex) (k : Fin 8) :=
  fun j => ((certificate i k).coeff j : ℝ) / (certificate i k).denominator
def classAverage (i : ClassIndex) (r : Vertex) := fun a => (classTotal i r a : ℝ) / classSize i
def shiftScale := fun c => (classExcess c : ℝ) / classSize c
def uniqueFactor (d : Edge → ℝ) (j : Fin 12) := totalData d (indexedFamily (uniqueIndex j))

private theorem certWeights_convex (c : ClassIndex) (k : Fin 8) :
    ConvexWeights (certWeights c k) := by
  have h := certificate_valid c k
  have hden : 0 < ((certificate c k).denominator : ℝ) := by exact_mod_cast h.1
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) hden.le, ?_⟩
  simp only [certWeights, ← Finset.sum_div, ← Nat.cast_sum, h.2.1, div_self hden.ne']

private theorem cert_matrix (c : ClassIndex) (k : Fin 8) (r : Vertex) (e : Edge) :
    (∑ j, certWeights c k j * entry (indexedFamily (uniqueIndex j)) r e) =
      classAverage c r e + shiftScale c * shiftEntry k r e := by
  have h := certificate_valid c k
  have hden : ((certificate c k).denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hsize : (classSize c : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos c).ne'
  have hsum :
      (∑ j, ((certificate c k).coeff j : ℝ) * entry (indexedFamily (uniqueIndex j)) r e) =
        (numeratorSum c k r e : ℝ) := by
    simp only [entry, numeratorSum, mul_ite, mul_one, mul_zero, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero]
  simp only [certWeights, div_mul_eq_mul_div, ← Finset.sum_div, hsum, classAverage, shiftScale,
    ← add_div]
  rw [div_eq_div_iff hden hsize, mul_comm (numeratorSum c k r e : ℝ)]
  exact_mod_cast (h.2.2 r e).symm

def chordDifference (d : Edge → ℝ) := fun i => d (chord i) - d (cycleEdge i)

private theorem differenceEntry_apply (d : Edge → ℝ) (j : Fin 3) :
    (∑ e, (differenceEntry j e : ℝ) * d e) = chordDifference d j := by
  simp [differenceEntry, chordDifference, Int.cast_sub, Int.cast_ite, sub_mul, ite_mul,
    Finset.sum_sub_distrib]

private theorem shiftEntry_apply (d : Edge → ℝ) (k : Fin 8) (r : Vertex) :
    (∑ e, (shiftEntry k r e : ℝ) * d e) =
      shiftAction k (chordDifference d 0) (chordDifference d 1) (chordDifference d 2) r := by
  fin_cases k <;> simp [shiftEntry, shiftAction, shiftScalar, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, differenceEntry_apply]

def classAction (c : ClassIndex) (d : Edge → ℝ) := fun i => ∑ a, classAverage c i a * d a

private theorem cert_action (c : ClassIndex) (k : Fin 8) (d : Edge → ℝ) (r : Vertex) :
    (∑ j, certWeights c k j * uniqueFactor d j r) =
      classAction c d r + shiftScale c *
        shiftAction k (chordDifference d 0) (chordDifference d 1) (chordDifference d 2) r := by
  calc
    (∑ j, certWeights c k j * uniqueFactor d j r) =
        ∑ e, (∑ j, certWeights c k j * entry (indexedFamily (uniqueIndex j)) r e) * d e := by
      simp only [uniqueFactor, totalData, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp only [cert_matrix, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        classAction, shiftEntry_apply]

private theorem class_combination (c : ClassIndex) (d : Edge → ℝ) :
    ∃ q : Fin 12 → ℝ, ConvexWeights q ∧
      ∀ r, classAction c d r = ∑ j, q j * uniqueFactor d j r := by
  obtain ⟨p, hp, hz⟩ :=
    cancelShifts (chordDifference d 0) (chordDifference d 1) (chordDifference d 2)
  refine ⟨mix p (certWeights c), mix_convex hp (certWeights_convex c), fun r => ?_⟩
  rw [mix_apply]
  simp only [cert_action, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm _ (shiftScale c), ← Finset.mul_sum, hz r, hp.2, one_mul, mul_zero, add_zero]

private theorem incidence_count (σ : Profile wheel) (e : Edge) :
    edgeMultiset σ e = ∑ r, if (σ r).usesEdge e then 1 else 0 := by
  unfold edgeMultiset Exchange.frequencies; rw [Finset.card_filter]; rfl

private theorem absent_edge (σ : Profile wheel) (e : Edge) (he : ¬ wheel e.1 e.2) :
    edgeMultiset σ e = 0 := by
  simp [incidence_count, usesEdge_false _ e he]

private theorem outgoing_count (σ : Profile wheel) (u v w : Vertex) (hd : v ≠ w)
    (hout : ∀ x, wheel u x → x = v ∨ x = w) :
    edgeMultiset σ (u, v) + edgeMultiset σ (u, w) = 4 := by
  rw [incidence_count, incidence_count, ← Finset.sum_add_distrib]
  have hfour : ∀ s : Vertex, (∑ r : Vertex, if s = r then 0 else 1 : ℕ) = 4 := by
    decide +kernel
  rw [← hfour u]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hu : u = r
  · simp [Row.usesEdge, hu]
  · rcases hout _ ((σ r).valid_edge u hu) with hv | hw
    · simp [Row.usesEdge, hu, hv, hd]
    · simp [Row.usesEdge, hu, hw, Ne.symm hd]

private theorem fixed_count (σ : Profile wheel) (u v : Vertex)
    (hout : ∀ x, wheel u x → x = v) : edgeMultiset σ (u, v) = 4 := by
  rw [incidence_count]
  have hfour : ∀ s : Vertex, (∑ r : Vertex, if s = r then 0 else 1 : ℕ) = 4 := by
    decide +kernel
  rw [← hfour u]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hu : u = r
  · simp [Row.usesEdge, hu]
  · simp [Row.usesEdge, hu, hout _ ((σ r).valid_edge u hu)]

private theorem chord_cycle_count (σ : Profile wheel) (k : Fin 3) :
    edgeMultiset σ (chord k) + edgeMultiset σ (cycleEdge k) = 4 := by
  fin_cases k <;> exact outgoing_count σ _ _ _ (by decide) (by decide)

private theorem signature_multiset (i j : FamilyIndex) (h : signature i = signature j) :
    edgeMultiset (indexedFamily i) = edgeMultiset (indexedFamily j) := by
  have hchord (k : Fin 3) :
      edgeMultiset (indexedFamily i) (chord k) = edgeMultiset (indexedFamily j) (chord k) := by
    fin_cases k
    · exact congrArg Prod.fst h
    · exact congrArg (fun s => s.2.1) h
    · exact congrArg (fun s => s.2.2) h
  have hedges : ∀ e : Edge, wheel e.1 e.2 →
      (∃ k, e = chord k) ∨ (∃ k, e = cycleEdge k) ∨ e = (2, 4) ∨ e = (4, 1) := by
    decide +kernel
  funext e
  by_cases he : wheel e.1 e.2
  · rcases hedges e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
    · exact hchord k
    · have hi := chord_cycle_count (indexedFamily i) k
      have hj := chord_cycle_count (indexedFamily j) k
      rw [hchord k] at hi
      omega
    · rw [fixed_count (indexedFamily i) 2 4 (by decide), fixed_count (indexedFamily j) 2 4 (by decide)]
    · rw [fixed_count (indexedFamily i) 4 1 (by decide), fixed_count (indexedFamily j) 4 1 (by decide)]
  · rw [absent_edge _ e he, absent_edge _ e he]

def classRepresentative := fun c => (classMemberList c).headD (0,0,0,0)
abbrev familyProb := Gibbs.familyProb wheel
theorem probNorm (W : Vertex → Vertex → ℝ) (hW : ∀ u v, wheel u v → 0 < W u v) : (∑ A, familyProb W A) = 1 :=
  Gibbs.sum_familyProb wheel W (Gibbs.treeSum_pos wheel W hW ⟨indexedFamily (uniqueIndex 0)⟩)

private theorem classRepresentative_mem : ∀ c, classRepresentative c ∈ classMembers c := by
  decide +kernel

private theorem familyProb_constant (W : Vertex → Vertex → ℝ) (c : ClassIndex)
    (i : FamilyIndex) (hi : i ∈ classMembers c) :
    familyProb W (indexedFamily i) = familyProb W (indexedFamily (classRepresentative c)) := by
  have h : classOf i = classOf (classRepresentative c) :=
    ((mem_classMembers c i).mp hi).trans ((mem_classMembers c _).mp (classRepresentative_mem c)).symm
  have hs := congrArg classSignature h
  rw [classOf_signature, classOf_signature] at hs
  exact Gibbs.familyProb_eq_of_edgeMultiset_eq wheel W (signature_multiset _ _ hs)

private theorem sum_classMembers (f : FamilyIndex → ℝ) :
    (∑ c, ∑ i ∈ classMembers c, f i) = ∑ i, f i := by
  have heq (c : ClassIndex) : classMembers c = Finset.univ.filter (fun i => classOf i = c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classMembers]
  simpa only [heq] using Finset.sum_fiberwise Finset.univ classOf f

def classProb (w : Vertex → Vertex → ℝ) :=
  fun c => (classSize c : ℝ) * familyProb w (indexedFamily (classRepresentative c))

private theorem classProb_convex (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, wheel u v → 0 < W u v) : ConvexWeights (classProb W) := by
  refine ⟨fun c => mul_nonneg (Nat.cast_nonneg _) (Gibbs.familyProb_nonneg wheel W hW _), ?_⟩
  have hclass (c : ClassIndex) :
      classProb W c = ∑ i ∈ classMembers c, familyProb W (indexedFamily i) := by
    calc
      _ = ∑ _ ∈ classMembers c, familyProb W (indexedFamily (classRepresentative c)) := by
        simp [classProb, classSize]
      _ = _ := Finset.sum_congr rfl fun i hi => (familyProb_constant W c i hi).symm
  rw [Finset.sum_congr rfl (fun c _ => hclass c), sum_classMembers,
    Fintype.sum_bijective indexedFamily indexedFamily_bijective _ _ (fun _ => rfl), probNorm W hW]

private theorem classAction_sum (c : ClassIndex) (d : Edge → ℝ) (r : Vertex) :
    (classSize c : ℝ) * classAction c d r = ∑ i ∈ classMembers c, totalData d (indexedFamily i) r := by
  have hsize : (classSize c : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos c).ne'
  simp only [classAction, Finset.mul_sum, ← mul_assoc, classAverage, mul_div_cancel₀ _ hsize,
    classTotal, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, totalData, entry]
  exact Finset.sum_comm

private theorem F_vec_classes (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, wheel u v → 0 < W u v) (d : Edge → ℝ) (r : Vertex) :
    Gibbs.mean wheel W d r = ∑ c, classProb W c * classAction c d r := by
  rw [Gibbs.F_vec_eq_sum_familyProb wheel W (Gibbs.treeSum_pos wheel W hW ⟨indexedFamily (uniqueIndex 0)⟩), ← Fintype.sum_bijective indexedFamily indexedFamily_bijective _ _ (fun _ => rfl),
    ← sum_classMembers]
  apply Finset.sum_congr rfl
  intro c _
  rw [classProb, mul_comm (classSize c : ℝ), mul_assoc, classAction_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => congrArg (· * totalData d (indexedFamily i) r) (familyProb_constant W c i hi)

/-- The uncentered response on `wheel` lies in the unique-family hull
for every positive rate vector and every real perturbation. -/
theorem conjectureC_prime_G_n5 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, wheel u v → 0 < W u v) (d : Fin 5 × Fin 5 → ℝ) :
    ∃ θ : Profile wheel → ℝ, (∀ σ, 0 ≤ θ σ) ∧
      (∀ σ, ¬ Identifiable wheel σ → θ σ = 0) ∧ (∑ σ, θ σ = 1) ∧
      ∀ r, Gibbs.mean wheel W d r = ∑ σ, θ σ * totalData d σ r := by
  classical
  choose q hq hclass using fun c => class_combination c d
  let p := mix (classProb W) q
  have hp : ConvexWeights p := mix_convex (classProb_convex W hW) hq
  let α (j : Fin 12) := indexedFamily (uniqueIndex j)
  let θ (σ : Profile wheel) : ℝ := ∑ j, if σ = α j then p j else 0
  have hsum (f : Profile wheel → ℝ) :
      (∑ σ, θ σ * f σ) = ∑ j, p j * f (α j) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨θ, fun σ => Finset.sum_nonneg fun j _ => ?_, ?_, ?_, ?_⟩
  · split
    · exact hp.1 j
    · exact le_rfl
  · intro σ hn
    have hne (j : Fin 12) : σ ≠ α j := fun h => hn (h.symm ▸ uniqueFamily j)
    simp [θ, hne]
  · simpa only [mul_one, hp.2] using hsum (fun _ => 1)
  · intro r
    rw [hsum, F_vec_classes W hW]
    simp only [hclass]
    exact (mix_apply (classProb W) q (fun j => uniqueFactor d j r)).symm

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Five
