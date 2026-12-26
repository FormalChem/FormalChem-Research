module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

namespace FormalChemResearch.PerdewSunFx.Partition

/-- Prefix octal stream, least significant digit first. The four terminal
digits encode tail, coarse, profile and simple leaves. -/
inductive Tree where
  | terminal (kind : ℕ)
  | split (axis : Bool) (left right : Tree)

@[expose] def decode : ℕ → ℕ → Option (Tree × ℕ)
  | 0, _ => none
  | depth + 1, w =>
    let k := w % 8
    if k = 0 ∨ k = 7 then none
    else if k < 5 then some (.terminal k, w / 8)
    else do
      let (l, rest) ← decode depth (w / 8)
      let (r, tail) ← decode depth rest
      return (.split (k == 6) l r, tail)

@[expose] def parse (w : ℕ) : Option Tree := do
  let (t, rest) ← decode 64 w
  if rest = 0 then some t else none

@[expose] def tally : Tree → ℕ × ℕ
  | .terminal k => (1, if k = 4 then 1 else 0)
  | .split _ l r => ((tally l).1 + (tally r).1, (tally l).2 + (tally r).2)

@[expose] def census (ws : List ℕ) : Option (ℕ × ℕ) :=
  ws.foldl (fun acc w => do
    let (n,s) ← acc
    let t ← parse w
    let (m,r) := tally t
    return (n+m,s+r)) (some (0,0))

@[expose] def contiguous (a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => a == 2^40
  | (l,r) :: more => (l == a) && decide (l < r) && contiguous r more

theorem grid_covers (grid : List (ℕ × ℕ)) (a : ℕ) (h : contiguous a grid = true)
    (x : ℝ) (hl : a ≤ x) (hr : x < (2:ℝ)^40) :
    ∃ p ∈ grid, (p.1 : ℝ) ≤ x ∧ x ≤ p.2 := by
  induction grid generalizing a with
  | nil =>
    simp only [contiguous, beq_iff_eq] at h
    rw [h, Nat.cast_pow, Nat.cast_ofNat] at hl
    exact (not_lt.mpr hl hr).elim
  | cons p ps ih =>
    rcases p with ⟨l,r⟩
    simp only [contiguous, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    by_cases hx : x ≤ r
    · exact ⟨(l,r), List.mem_cons_self, h.1.1.symm ▸ hl, hx⟩
    · obtain ⟨p,hp,he⟩ := ih r h.2 (le_of_not_ge hx)
      exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

structure Box where
  x₀ : ℝ
  x₁ : ℝ
  y₀ : ℝ
  y₁ : ℝ

@[expose] def inside (b : Box) (x y : ℝ) := b.x₀ ≤ x ∧ x ≤ b.x₁ ∧ b.y₀ ≤ y ∧ y ≤ b.y₁

/-- The high bit of the split tag selects the frequency (second) coordinate. -/
@[expose] noncomputable def half (b : Box) (axis high : Bool) : Box :=
  if !axis then
    let x := (b.x₀ + b.x₁)/2
    if high then {b with x₀ := x} else {b with x₁ := x}
  else
    let y := (b.y₀ + b.y₁)/2
    if high then {b with y₀ := y} else {b with y₁ := y}

@[expose] def check (leaf : ℕ → Box → Prop) : Tree → Box → Prop
  | .terminal k, b => leaf k b
  | .split axis l r, b => check leaf l (half b axis false) ∧ check leaf r (half b axis true)

theorem check_sound (leaf : ℕ → Box → Prop) (P : ℝ → ℝ → Prop)
    (sound : ∀ k b, leaf k b → ∀ x y, inside b x y → P x y)
    (t : Tree) (b : Box) (h : check leaf t b) (x y : ℝ) (hp : inside b x y) : P x y := by
  induction t generalizing b with
  | terminal k => exact sound k b h x y hp
  | split axis l r ihl ihr =>
    rw [check] at h
    have hc : inside (half b axis false) x y ∨ inside (half b axis true) x y := by
      cases axis <;> simp [inside, half] at hp ⊢ <;> grind
    exact hc.elim (ihl _ h.1) (ihr _ h.2)

end FormalChemResearch.PerdewSunFx.Partition
