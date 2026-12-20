import Stage8Universal.D512.Core.SimpleD512
import Stage8Universal.Core.PackedSplit

namespace Stage8Universal.D512
open Core Core.Bisect
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 3000000

def read64 (x i : Nat) := Nat.land (Nat.shiftRight x (64*i)) (2^64-1)

def input (g : List Nat) (i j : Nat) := (read64 (g[i]?.getD 0) j : Int) - 2^63

def matchRow (z : Box) (g : List Nat) (x j : Nat) :=
  every (fun i => (read64 x (i + 63*j):Int) == base 60 220 z (input g) i j + offset) 63

def initialOK (z : Box) (g : List Nat) (x : Nat) :=
  Nat.land x mask == x && every (matchRow z g x) 62

theorem read_eq (x i : Nat) : read64 x i = Bisect.digit x i := by
  change ((x >>> (64*i)) &&& (2^64-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  rfl

theorem initial_sound {z : Box} {g : List Nat} {x : Nat}
    (h : initialOK z g x = true) : Models x (Rows.base 60 220 z (input g)) := by
  rw [initialOK,Bool.and_eq_true,beq_iff_eq] at h
  constructor
  · have he : (x &&& mask) = x := h.1
    have hm : mask = flat (H-1) := rfl
    intro i
    rw [← he,digit_and,hm]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (flat_fits (by decide +kernel) _)
  · intro i hi j hj
    have hh := every_of_lt h.2 (Nat.lt_succ_of_le hj)
    unfold matchRow at hh
    have hp := every_of_lt hh (Nat.lt_succ_of_le hi)
    rw [beq_iff_eq,read_eq] at hp
    rw [Rows.base_eq]
    exact hp

/-- Propose the result in matrix order, with radial index varying fastest.
    Each limb is independently checked against its defining integer formula. -/
private def word (z : Box) (g : List Nat) : Nat :=
  let a := base 60 220 z (input g)
  (List.range 62).foldr (fun j w =>
    (List.range 63).foldr (fun i u => (a i j + offset).toNat + (u <<< 64)) w) 0

open Lean in
macro "baseWord " i:num j:num : term =>
  Basis.proposedNat (word (boxAt i.getNat j.getNat) (cachedGrid i.getNat j.getNat))


def floorOn (l h u v : Nat) : Nat → List Piece → Nat
  | _, [] => V
  | a, p :: ps =>
    let rest := floorOn l h u v p.right ps
    if l*U ≤ p.right*v ∧ a*u ≤ h*U then min p.floor rest else rest

def coarseNum (b : Box) :=
  let p := floorOn (Q+b.r) (Q+b.t) b.u b.v 0 pieces
  let m := floorOn (Q-b.t) (Q-b.r) b.u b.v 0 pieces
  B*(Q^2-b.t^2)*((Q-b.t)^3*p+(Q+b.r)^3*m)

def coarseDen (b : Box) := 2*Q^2*b.v^3*V

def coarse (b : Box) :=
  if T*b.v < (Q+b.r)*U then 2^61 else min (2^61) (coarseNum b / coarseDen b)

def available (b : Box) :=
  decide (b.inv = false ∧ b.r ≤ b.t ∧ b.t ≤ Q ∧ b.u ≤ b.v ∧ 0 < b.v)

/-- Check simple, coarse and tail leaves. ProfileLeaves carries the separate
    profile obligations used by basic_sound. -/
def basic : Method → Box → Nat → Bool
  | .simple, _, x => Bisect.nonnegative x 0
  | .profile, _, _ => true
  | .tail, b, x | .coarse, b, x => available b && Bisect.nonnegative x (coarse b)

def basicTree (i j x : Nat) := Bisect.check basic (treeAt i j) (boxAt i j) x

def Prepared (i j : Nat) :=
  j ∈ simpleRows[i]?.getD [] ∨ ∃ x, initialOK (boxAt i j) (cachedGrid i j) x = true ∧
    basicTree i j x = true

theorem prepared (i j x : Nat) (ha : initialOK (boxAt i j) (cachedGrid i j) x = true)
    (hb : basicTree i j x = true) : Prepared i j :=
  Or.inr ⟨x,ha,hb⟩

def Segment (P : Nat → Prop) : Nat → Nat → Prop
  | _, 0 => True
  | i, n+1 => P i ∧ Segment P (i+1) n

theorem fromSegment {P : Nat → Prop} {i n : Nat} (h : Segment P i n) :
    ∀ j, i ≤ j → j < i+n → P j := by
  induction n generalizing i with
  | zero => intros; omega
  | succ n ih =>
    intro j hl hu
    rw [Segment] at h
    by_cases he : i = j
    · exact he ▸ h.1
    · exact ih h.2 j (by omega) (by omega)

end Stage8Universal.D512
