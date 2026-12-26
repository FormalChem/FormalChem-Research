module

public import FormalChemResearch.PerdewSunFx.LeafMargin

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition Minorant
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Retain both 52-bit endpoints, omitting polynomial coefficients. -/
@[expose] def packEnds : List ℕ → ℕ
  | [] => 0
  | w :: ws => w % 2^104 + 2^104 * packEnds ws

@[expose] def header (i : ℕ) := (packEnds candidates >>> (i*104)) % 2^104

theorem read_header {xs : List ℕ} {i p : ℕ} (h : xs[i]? = some p) :
    (packEnds xs >>> (i*104)) % 2^104 = p % 2^104 := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      simp [packEnds,Nat.add_mul_mod_self_left]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [packEnds,Nat.succ_mul,add_comm (i*104),Nat.shiftRight_add]
      rw [Nat.shiftRight_eq_div_pow _ 104,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]
      exact ih h

theorem header_bounds {i p : ℕ} (h : candidates[i]? = some p) :
    (unpack (header i)).l = (unpack p).l ∧ (unpack (header i)).r = (unpack p).r := by
  have e : header i = p % 2^104 := read_header h
  simp only [e,unpack,Nat.shiftRight_eq_div_pow]
  constructor
  · exact Nat.mod_mod_of_dvd _ (by decide)
  · rw [show (2:ℕ)^104 = 2^52 * 2^52 by decide,Nat.mod_mul_right_div_self]
    simp

structure Cell where
  r : ℕ
  t : ℕ
  u : ℕ
  v : ℕ

@[expose] noncomputable def Cell.asBox (b : Cell) : Box := root (b.r,b.t) (b.u,b.v)

@[expose] def Cell.child (b : Cell) (axis high : Bool) : Cell :=
  if axis then
    if high then {b with u := (b.u+b.v)/2} else {b with v := (b.u+b.v)/2}
  else
    if high then {b with r := (b.r+b.t)/2} else {b with t := (b.r+b.t)/2}

@[expose] def bisectible (b : Cell) (axis : Bool) :=
  if axis then (b.u+b.v)%2 == 0 else (b.r+b.t)%2 == 0

theorem cell_half (b : Cell) (axis high : Bool) (h : bisectible b axis = true) :
    (b.child axis high).asBox = half b.asBox axis high := by
  have e (i j : ℕ) (he : (i+j)%2 = 0) :
      (↑((i+j)/2:ℕ):ℝ)/2^40 = ((i:ℝ)/2^40 + j/2^40)/2 := by
    have h₀ : 2 * (↑((i+j)/2:ℕ):ℝ) = (i:ℝ)+j := by exact_mod_cast (show 2*((i+j)/2) = i+j by omega)
    linarith
  cases axis <;> cases high <;>
    simp [bisectible] at h <;>
    simp [Cell.asBox,root,Cell.child,half,e _ _ h]

@[expose] def follow : ℕ → ℕ → Cell → Option Cell
  | 0,_,_ => none
  | n+1,p,b =>
    if p = 1 then some b else
    let axis := decide (p%4 ≥ 2)
    if bisectible b axis then follow n (p/4) (b.child axis (p%2 == 1)) else none

theorem follow_sound {p n : ℕ} {t : Tree} {b c : Cell}
    (ht : profilePath t p = true) (h : follow n p b = some c) :
    Reached t b.asBox 3 c.asBox := by
  induction n generalizing p t b with
  | zero => contradiction
  | succ n ih =>
    cases t with
    | terminal k =>
      simp [profilePath] at ht
      simp [follow,ht.1] at h
      rw [ht.2,h]
      exact .stop _ _
    | split axis l r =>
      simp only [profilePath,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
      obtain ⟨⟨hp,rfl⟩,ht⟩ := ht
      simp only [follow,show p ≠ 1 by omega,↓reduceIte] at h
      split at h
      · rename_i ok
        split at ht
        · rename_i odd
          apply Reached.right
          rw [← cell_half _ _ _ ok]
          exact ih ht (by simpa [odd] using h)
        · rename_i even
          apply Reached.left
          rw [← cell_half _ _ _ ok]
          have e : (p%2 == 1) = false := by simpa using even
          rw [e] at h
          exact ih ht h
      · contradiction

end FormalChemResearch.PerdewSunFx.D128
