module

public import FormalChemResearch.PerdewSunFx.GridWords

public import FormalChemResearch.PerdewSunFx.FastGrid

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
set_option exponentiation.threshold 20000

namespace Blocks
open Axis

theorem raw_eq (u v : ℕ) : rawDigit u v = cut u v := by
  change ((((((u*v) >>> 18575)+1) >>> 63)+2^81) &&& (2^82-1)) =
    (((((u*v+2^18576/2) >>> 18576)+2^143) &&& (2^144-1)) >>> 62)
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  rw [show 2^18576 / 2 = 2^18575 by decide +kernel,
    ← Nat.add_div_right _ (by positivity : 0 < (2:ℕ)^18575),
    Nat.div_div_eq_div_mul,show (2:ℕ)^18575*2^63=2^18576*2^62 by decide +kernel,
    ← Nat.div_div_eq_div_mul]
  generalize (u*v+2^18575)/2^18576 = t
  omega

theorem raw_lt (u v : ℕ) : rawDigit u v < 2^82 := by
  change ((((((u*v) >>> 18575)+1) >>> 63)+2^81) &&& (2^82-1)) < 2^82
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

@[expose] def get82 (z j : ℕ) := (z >>> (82*j)) &&& (2^82-1)

private theorem get_head (x z : ℕ) (hx : x < 2^82) :
    get82 (Nat.add x (Nat.shiftLeft z 82)) 0 = x := by
  change get82 (x + (z <<< 82)) 0 = _
  rw [Nat.shiftLeft_eq,mul_comm z,get82,mul_zero,Nat.shiftRight_zero,
    Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private theorem get_tail (x z j : ℕ) (hx : x < 2^82) :
    get82 (Nat.add x (Nat.shiftLeft z 82)) (j+1) = get82 z j := by
  change get82 (x + (z <<< 82)) (j+1) = _
  rw [Nat.shiftLeft_eq,mul_comm z,get82,Nat.shiftRight_eq_div_pow,Nat.mul_succ,
    add_comm (82*j),pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hx,zero_add,← Nat.shiftRight_eq_div_pow]
  rfl

private theorem read_seq (f : ℕ → ℕ) (g : List ℕ → ℕ)
    (h : ∀ z zs, g (z::zs) = Nat.add (f z) (Nat.shiftLeft (g zs) 82))
    (hf : ∀ z, f z < 2^82) {j y : ℕ} {ys : List ℕ} (hy : ys[j]? = some y) :
    get82 (g ys) j = f y := by
  induction ys generalizing j with
  | nil => simp at hy
  | cons z zs ih =>
    rw [h]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hy
      subst z
      exact get_head _ _ (hf y)
    | succ j =>
      exact (get_tail _ (g zs) j (hf z)).trans (ih hy)

theorem wide_eq {x j y : ℕ} {ys : List ℕ} (h : ys[j]? = some y) :
    get82 (wideRow x ys) j = cut x y :=
  (read_seq (rawDigit x) (wideRow x) (fun _ _ => rfl) (raw_lt x) h).trans
    (raw_eq x y)

@[expose] def unpackGrid (ws : List ℕ) (i j : ℕ) : ℤ :=
  (get82 (ws[i]?.getD 0) j:ℤ) - 2^81

theorem unpack_eq {p q : Edge} {v : Bool} {xs ys : List ℤ} {ws : List ℕ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns v q)) ys)
    (ok : gridOK xs ys ws = true) {i j : ℕ} (hi : i < 61) (hj : j < 61) :
    unpackGrid ws i j = gridEntry p q v i j := by
  have h₁ := (hx i hi).2
  have h₂ := (hy j hj).2
  have h₃ := congrArg (Option.map (residue 18576)) h₂
  rw [← List.getElem?_map,Option.map_some] at h₃
  rw [← (agrees_iff _ _ _).mp ok,unpackGrid,List.getElem?_map,h₁,Option.map_some,
    Option.getD_some,wide_eq h₃,cut_eq,add_sub_cancel_right]
  rw [← block_eq hx hy hi hj,blockGrid,ite_eq_left (show i < 61 ∧ j < 61 by omega),
    Axis.read,Axis.read,h₁,h₂,Option.getD_some,Option.getD_some,finish]

end Blocks

end FormalChemResearch.PerdewSunFx.D128
