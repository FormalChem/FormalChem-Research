module

public import FormalChemResearch.ZZUnimodality.HexagonalSystem

@[expose] public section
namespace FormalChemResearch.ZZ.Comb

def arm (n : ℕ) : Cell :=
  let x : ℤ := 2 * (n / 6 : ℕ)
  if n % 6 = 0 then (x+1,x)
  else if n % 6 = 1 then (x+2,x-1)
  else if n % 6 = 2 then (x+3,x-1)
  else if n % 6 = 3 then (x+1,x+1)
  else if n % 6 = 4 then (x+2,x+1)
  else (x+2,x+2)

def rot (a : Cell) : Cell := (-a.1-a.2,a.1)

def turn (r : ℕ) (a : Cell) := if r = 0 then a else if r = 1 then rot a else rot (rot a)

def point (n : ℕ) := turn (n%3) (arm (n/3))

def shape (n : ℕ) : System := insert (0,0) ((Finset.range n).image point)

def comb (k : ℕ) := shape (18*k+3)

def parent (n : ℕ) := if n%6 = 3 then n-3 else n-1

theorem sector (n : ℕ) :
    1 ≤ (arm n).1 ∧ 1 ≤ (arm n).1 + (arm n).2 ∧ -1 ≤ (arm n).2 ∧
    ((arm n).2 = -1 → 2 ≤ (arm n).1) ∧
    ((arm n).1 + (arm n).2 = 1 → (arm n).2 ≤ 0) := by
  unfold arm
  dsimp only
  split_ifs <;> dsimp <;> omega

set_option maxHeartbeats 2000000 in
theorem earlier {m n : ℕ} (h : m < n) :
    arm n ≠ arm m ∧ (Adj (arm n) (arm m) ↔ m = parent n) := by
  rw [adj_iff_bounds]
  simp only [ne_eq, Prod.ext_iff, arm, parent]
  split_ifs <;> dsimp <;> omega

theorem central (n : ℕ) : point n ≠ (0,0) ∧ (Adj (point n) (0,0) ↔ n < 3) := by
  rw [adj_iff_bounds]
  simp only [ne_eq, Prod.ext_iff, point, turn, rot, arm]
  split_ifs <;> dsimp <;> omega

theorem separate {m n : ℕ} (h : n%3 ≠ m%3) :
    point n ≠ point m ∧ ¬Adj (point n) (point m) := by
  have a := sector (n/3)
  have b := sector (m/3)
  rw [adj_iff_bounds]
  simp only [ne_eq, Prod.ext_iff, point, turn, rot]
  split_ifs <;> omega

theorem previous {m n : ℕ} (h : m < n) :
    point n ≠ point m ∧ (Adj (point n) (point m) ↔ m = 3*parent (n/3)+n%3) := by
  by_cases hr : n%3 = m%3
  · have ha := earlier (m := m/3) (n := n/3) (by omega)
    rw [adj_iff_bounds] at ha ⊢
    simp only [ne_eq, Prod.ext_iff, point, turn, rot, hr] at ha ⊢
    split_ifs <;> omega
  · have hs := separate hr
    exact ⟨hs.1, iff_of_false hs.2 (by omega)⟩

theorem fresh (n : ℕ) : point n ∉ shape n := by
  simp only [shape, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  rintro (h | ⟨m,hm,h⟩)
  · exact (central n).1 h
  · exact (previous hm).1 h.symm

theorem step (n : ℕ) : shape (n+1) = insert (point n) (shape n) := by
  simp [shape, Finset.range_add_one, Finset.insert_comm]

theorem size (n : ℕ) : (shape n).card = n+1 := by
  induction n with
  | zero => simp [shape]
  | succ n ih => rw [step, Finset.card_insert_of_notMem (fresh n), ih]

theorem comb_card (k : ℕ) : (comb k).card = 18*k+4 := size _

theorem tree (n : ℕ) : Catacondensed (shape n) := by
  induction n with
  | zero => simpa [shape] using Catacondensed.start (0,0)
  | succ n ih =>
    rw [step]
    apply Catacondensed.attach ih (fresh n)
    by_cases hn : n < 3
    · refine ⟨(0,0), ⟨Finset.mem_insert_self .., (central n).2.mpr hn⟩, ?_⟩
      rintro b ⟨hb,ha⟩
      rcases Finset.mem_insert.mp hb with h | h
      · exact h
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
      have ht := Finset.mem_range.mp hm
      have := (previous ht).2.mp ha
      omega
    · let j := 3*parent (n/3)+n%3
      have hj : j < n := by unfold j parent; split <;> omega
      refine ⟨point j, ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr hj, rfl⟩), (previous hj).2.mpr rfl⟩, ?_⟩
      rintro b ⟨hb,ha⟩
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        exact (hn ((central n).2.mp ha)).elim
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
      exact congrArg point ((previous (Finset.mem_range.mp hm)).2.mp ha)

theorem comb_catacondensed (k : ℕ) : Catacondensed (comb k) := tree _

end FormalChemResearch.ZZ.Comb
