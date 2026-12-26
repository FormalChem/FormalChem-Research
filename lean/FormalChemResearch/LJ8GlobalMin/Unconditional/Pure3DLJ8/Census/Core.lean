module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.MaskBridge

@[expose] public section
set_option warningAsError false

/-! Exhaustive edge augmentation. A level contains 28-bit masks. Every
unused edge of every mask must have a checked relabelling into the next
level. The witnesses need not choose a unique isomorphism. -/

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8
noncomputable section

namespace Census
abbrev V := Fin 8
abbrev Pair := V × V
abbrev Perm := Equiv.Perm V

def ordered (a b : V) : Pair := (min a b, max a b)

theorem edge_lt : ∀ i j : V, edgeIndex i j < 28 := by decide +kernel

theorem edge_eq : ∀ i j a b : V, i ≠ j → a ≠ b →
    (edgeIndex i j = edgeIndex a b ↔ ordered i j = ordered a b) := by decide +kernel

theorem edge_surj : ∀ k : Fin 28, ∃ i j : V, i ≠ j ∧ edgeIndex i j = k.val := by
  decide +kernel

theorem edge_symm (i j : V) : edgeIndex i j = edgeIndex j i := by
  simp only [edgeIndex,min_comm i.val j.val,max_comm i.val j.val]

def encode (s : List Pair) : ℕ :=
  s.foldr (fun p n => 2 ^ edgeIndex p.1 p.2 ||| n) 0

theorem encode_spec (s : List Pair) (k : ℕ) :
    (encode s).testBit k = true ↔ ∃ p ∈ s, edgeIndex p.1 p.2 = k := by
  induction s with
  | nil => simp [encode]
  | cons a s ih =>
    change (2 ^ edgeIndex a.1 a.2 ||| encode s).testBit k = true ↔ _
    simp [Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem ordered_weak (X : Config 8) (i j : V) (ne : i ≠ j) :
    ordered i j ∈ weakEdges X ↔ Weak X i j := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp [ordered,min_eq_left h.le,max_eq_right h.le,weakEdges,unorderedPairs,Weak,h]
  · simp [ordered,min_eq_right h.le,max_eq_left h.le,weakEdges,unorderedPairs,Weak,h,
      Pure3DSubclusters.sq_symm X j i]

end Census

open Census

def weakMask (X : Config 8) : ℕ := encode (weakEdges X).toList

theorem weakMask_spec (X : Config 8) : HasMask X (weakMask X) := by
  intro i j ne
  rw [← ordered_weak X i j ne,weakMask,encode_spec]
  simp only [mem_toList]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rcases lt_or_gt_of_ne ne with t|t
    · simp [ordered,min_eq_left t.le,max_eq_right t.le]
    · simp [ordered,min_eq_right t.le,max_eq_left t.le,edge_symm j i]
  · rintro ⟨⟨a,b⟩,h,e⟩
    have hab : a < b := (mem_filter.mp (mem_filter.mp h).1).2
    rw [← (edge_eq a b i j hab.ne ne).mp e]
    simpa [ordered,min_eq_left hab.le,max_eq_right hab.le] using h

theorem weakMask_lt (X : Config 8) : weakMask X < 2^28 := by
  by_contra! h
  obtain ⟨k,hk,ht⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  obtain ⟨p,_,hp⟩ := (encode_spec _ _).mp ht
  exact (edge_lt p.1 p.2).not_ge (hp.symm ▸ hk)

theorem weakMask_eq_iff {X : Config 8} {m : ℕ} (hm : m < 2^28) :
    weakMask X = m ↔ HasMask X m := by
  refine ⟨fun e => e ▸ weakMask_spec X, fun h => Nat.eq_of_testBit_eq fun k => ?_⟩
  by_cases hk : k < 28
  · obtain ⟨i,j,ne,e⟩ := edge_surj ⟨k,hk⟩
    change edgeIndex i j = k at e
    rw [← e]
    exact Bool.eq_iff_iff.mpr ((weakMask_spec X i j ne).symm.trans (h i j ne))
  · have he : 2^28 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow ((weakMask_lt X).trans_le he),Nat.testBit_lt_two_pow (hm.trans_le he)]

namespace Census

structure Level where
  size : ℕ
  data : ℕ

def Level.read (l : Level) (i : ℕ) : ℕ := (l.data >>> (28*i)) % 268435456
def Level.masks (l : Level) : List ℕ := (List.range l.size).map l.read

/-- Three bits per vertex, with a second 24-bit word for the inverse. -/
def label (p : ℕ) (i : V) : V := ⟨(p >>> (3*i.val)) % 8, Nat.mod_lt _ (by decide)⟩

def bij (p : ℕ) : Bool :=
  (List.finRange 8).all fun i => label (p >>> 24) (label p i) == i

def pairs : List Pair := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
  (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
  (2,3),(2,4),(2,5),(2,6),(2,7),
  (3,4),(3,5),(3,6),(3,7),
  (4,5),(4,6),(4,7),
  (5,6),(5,7),
  (6,7)
]

theorem mem_pairs : ∀ i j : V, i < j → (i,j) ∈ pairs := by decide +kernel

def matchesMask (m n p : ℕ) : Bool :=
  bij p && pairs.all fun e =>
    n.testBit (edgeIndex e.1 e.2) == m.testBit (edgeIndex (label p e.1) (label p e.2))

theorem matches_sound {m n p : ℕ} (h : matchesMask m n p = true) :
    ∃ τ : Perm, ∀ i j : V, i ≠ j →
      n.testBit (edgeIndex i j) = m.testBit (edgeIndex (τ i) (τ j)) := by
  obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp h
  have hinv : Function.LeftInverse (label (p >>> 24)) (label p) := by
    intro i
    exact eq_of_beq (List.all_eq_true.mp hp i (List.mem_finRange i))
  let τ := Equiv.ofBijective (label p) (Finite.injective_iff_bijective.mp hinv.injective)
  have hlt (i j : V) (hij : i < j) :
      n.testBit (edgeIndex i j) = m.testBit (edgeIndex (τ i) (τ j)) :=
    eq_of_beq (List.all_eq_true.mp he (i,j) (mem_pairs i j hij))
  refine ⟨τ,fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne ne with hij|hij
  · exact hlt i j hij
  · rw [edge_symm i j,edge_symm (τ i) (τ j)]
    exact hlt j i hij

def entry (r k : ℕ) : ℕ := (r >>> (58*k)) % (2^58)

def checkRow (b : Level) (m r : ℕ) : Bool :=
  (List.range 28).all fun k =>
    m.testBit k || (let w := entry r k
                    let j := w >>> 48
                    decide (j < b.size) && matchesMask (m ||| 2^k) (b.read j) w)

def verify (a b : Level) (start : ℕ) : List ℕ → Bool
  | [] => true
  | r::rs => checkRow b (a.read start) r && verify a b (start+1) rs

def Step (a b : Level) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ k : ℕ, k < 28 → (a.read i).testBit k = false →
    ∃ j, j < b.size ∧ ∃ τ : Perm, ∀ x y, x ≠ y →
      (b.read j).testBit (edgeIndex x y) =
        (a.read i ||| 2^k).testBit (edgeIndex (τ x) (τ y))

theorem verified {a b : Level} {lo hi : ℕ} (rs : List ℕ) (len : lo + rs.length = hi)
    (ok : verify a b lo rs = true) : Step a b lo hi := by
  induction rs generalizing lo with
  | nil =>
    simp only [List.length_nil] at len
    intro i hl hh
    omega
  | cons r rs ih =>
    rw [verify,Bool.and_eq_true] at ok
    simp only [List.length_cons] at len
    intro i hl hh k hk ht
    rcases hl.eq_or_lt with e|e
    · subst i
      have h := List.all_eq_true.mp ok.1 k (List.mem_range.mpr hk)
      simp only [ht,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨_,h.1,matches_sound h.2⟩
    · exact ih (lo := lo+1) (by omega) ok.2 i e hh k hk ht

theorem Step.combine {a b : Level} {lo mid hi : ℕ} (h : Step a b lo mid)
    (g : Step a b mid hi) : Step a b lo hi := by
  intro i hl hh
  rcases lt_or_ge i mid with hi|hi
  · exact h i hl hi
  · exact g i hi hh

end Census
end
end Pure3DLJ8
