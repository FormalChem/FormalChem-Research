module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Boxes
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Check
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Order398
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Tensor

@[expose] public section

open LJ8SoundnessKernel MorseAnd2DLJ.Pilot Finset
namespace AllNonCandidate
open Pure3DLJ8 Pure3DLJ8.Replay
noncomputable section

abbrev Pair := Fin 8 × Fin 8

def edge : ℕ → Pair := fun n =>
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4),
   (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5),
   (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)][n]?.getD (0,0)

def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => 2 * bits n (fun i => f (i+1)) + (f 0).toNat

theorem read_bits (n : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < n) :
    (bits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [bits]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have h : ∀ (a : ℕ) (b : Bool), (2*a+b.toNat)/2 = a := by
        intro a b; cases b <;> simp ; omega
      rw [h, ih _ _ (by omega)]

def weakMask (X : Config 8) : ℕ := by
  classical
  exact bits 28 (fun n => decide (Weak X (edge n).1 (edge n).2))

set_option maxHeartbeats 2000000 in
theorem decode : ∀ i j : Fin 8, i ≠ j →
    edgeIndex i j < 28 ∧ (edge (edgeIndex i j) = (i,j) ∨ edge (edgeIndex i j) = (j,i)) := by
  decide +kernel

theorem has_weakMask (X : Config 8) : HasMask X (weakMask X) := by
  intro i j ne
  classical
  obtain ⟨lt, h⟩ := decode i j ne
  rw [weakMask, read_bits _ _ _ lt, decide_eq_true_eq]
  rcases h with h|h
  · rw [h]
  · rw [h]
    exact iff_of_eq (by unfold Weak; rw [Pure3DSubclusters.sq_symm X i j])

def Excluded (m : ℕ) := ∀ X : Config 8, CollisionFree X → Stationary X →
  ljEnergy X ≤ U8 → HasMask X m → False

def Excludes (ms : List ℕ) := ∀ m ∈ ms, Excluded m

theorem cons {m : ℕ} {ms : List ℕ} (h : Excluded m) (t : Excludes ms) :
    Excludes (m::ms) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hm
  · exact h
  · exact t _ hm

theorem append {ms ns : List ℕ} (h : Excludes ms) (g : Excludes ns) :
    Excludes (ms ++ ns) := fun m hm => (List.mem_append.mp hm).elim (h m) (g m)

theorem empty : Excludes [] := by simp [Excludes]

theorem overlap {a b : ℤ} {q : ℝ} (l h : ℤ) (hl : l ≤ h) (r : Range a b q) :
    Range a h q ∨ Range l b q := by
  rcases cut h r with r|r
  · exact .inl r
  exact .inr ⟨(show (l:ℝ) ≤ h by exact_mod_cast hl).trans r.1,r.2⟩

theorem impossible {a b c d : ℤ} {q r : ℝ} (h : r ≤ q)
    (hq : Range a b q) (hr : Range c d r) (lt : b < c) : False := by
  have : (b:ℝ) < c := by exact_mod_cast lt
  linarith only [this, h, hq.2, hr.1]

-- Checkpoint large sums in separate kernel reductions to bound peak memory.
def same : Row → Row → Bool
  | [], [] => true
  | x::xs, y::ys => x == y && same xs ys
  | _, _ => false

theorem same_sound {r s : Row} (h : same r s = true) : r = s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [same]
  | cons x xs ih =>
    cases s with
    | nil => simp [same] at h
    | cons y ys =>
      simp only [same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]

theorem checkpoint (r : Row) {s : Row} {X : Config 8} (v : Valid (lift X) s)
    (e : same r s = true) : Valid (lift X) r := same_sound e ▸ v

def dist (X : Config 8) (p : Pair) := sqDist X p.1 p.2

-- The head is the most recent pivot. Each step maximizes over the
-- maximizers of the previous steps. No enumeration of a whole orbit is needed.
def Best (X : Config 8) (m : ℕ) : List Pair → Prop
  | [] => True
  | p::ps => Best X m ps ∧ ∀ σ : Equiv.Perm (Fin 8),
      HasMask (X ∘ σ) m → Best (X ∘ σ) m ps → dist (X ∘ σ) p ≤ dist X p

theorem chooseBest (X : Config 8) {m : ℕ} (hm : HasMask X m) (ps : List Pair) :
    ∃ σ : Equiv.Perm (Fin 8), HasMask (X ∘ σ) m ∧ Best (X ∘ σ) m ps := by
  classical
  induction ps with
  | nil => exact ⟨Equiv.refl _, hm, trivial⟩
  | cons p ps ih =>
    let s := univ.filter fun σ : Equiv.Perm (Fin 8) => HasMask (X ∘ σ) m ∧ Best (X ∘ σ) m ps
    obtain ⟨τ,ht⟩ := ih
    have ne : s.Nonempty := ⟨τ, mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    obtain ⟨σ,hσ,hmax⟩ := exists_max_image s (fun σ => dist (X ∘ σ) p) ne
    obtain ⟨hm',hb⟩ := (mem_filter.mp hσ).2
    refine ⟨σ, hm', hb, fun ρ hρ b => ?_⟩
    exact hmax (ρ.trans σ) (mem_filter.mpr ⟨mem_univ _,hρ,b⟩)

def maps (f : Fin 8 → Fin 8) (p q : Pair) : Bool :=
  (f p.1, f p.2) == q || (f p.2, f p.1) == q

theorem maps_dist {f : Fin 8 → Fin 8} {p q : Pair} (X : Config 8)
    (h : maps f p q = true) : dist (X ∘ f) p = dist X q := by
  simp only [maps, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl|rfl
  · rfl
  · exact Pure3DSubclusters.sq_symm X _ _

theorem fixed {ps : List Pair} {X : Config 8} {m : ℕ} (b : Best X m ps)
    (σ : Equiv.Perm (Fin 8)) (h : ps.all (fun p => maps σ p p) = true) :
    Best (X ∘ σ) m ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    refine ⟨ih b.1 h.2, fun τ hm hb => ?_⟩
    rw [maps_dist X h.1]
    exact b.2 (τ.trans σ) hm hb

theorem compare {p : Pair} {ps : List Pair} {X : Config 8} {m : ℕ}
    (hm : HasMask X m) (b : Best X m (p::ps)) (q : Pair) (f g : Fin 8 → Fin 8)
    (ok : (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) ∧
      (∀ i j : Fin 8, i ≠ j → m.testBit (edgeIndex (f i) (f j)) = m.testBit (edgeIndex i j)) ∧
      ps.all (fun r => maps f r r) = true ∧ maps f p q = true) :
    dist X q ≤ dist X p := by
  let σ : Equiv.Perm (Fin 8) := ⟨f, g, ok.1, ok.2.1⟩
  rw [← maps_dist X ok.2.2.2.2]
  refine b.2 σ ?_ (fixed b.1 σ ok.2.2.2.1)
  intro i j ne
  change Weak X (f i) (f j) ↔ _
  rw [hm (f i) (f j) (σ.injective.ne ne : f i ≠ f j), ok.2.2.1 i j ne]

end
end AllNonCandidate
