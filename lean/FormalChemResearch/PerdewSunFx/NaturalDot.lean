module

public import FormalChemResearch.PerdewSunFx.WeightsBlock

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

/-- Reduce signed words modulo a full vector. Carries into the target
lane are preserved, even if the top coordinate is negative. -/
@[expose] def residue (s : ℕ) (x : ℤ) : ℕ := (x % (2^(s+144):ℤ)).toNat

@[expose] def digit144 (s u v : ℕ) : ℕ :=
  Nat.land (Nat.add (Nat.shiftRight (Nat.add (Nat.mul u v) ((2^s)/2)) s) (2^143)) (2^144-1)

private theorem shift_mod (s : ℕ) (x y : ℤ) :
    ∃ q : ℤ, (residue s x : ℤ) * residue s y = x*y + q*2^144*2^s := by
  have h (z : ℤ) : (residue s z:ℤ) = z - (2:ℤ)^(s+144)*(z/2^(s+144)) := by
    rw [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_def]
  rw [h,h]
  refine ⟨(2:ℤ)^(s+144)*(x/2^(s+144))*(y/2^(s+144))-x*(y/2^(s+144))-y*(x/2^(s+144)),?_⟩
  generalize x/(2:ℤ)^(s+144) = a
  generalize y/(2:ℤ)^(s+144) = b
  rw [pow_add]
  ring

theorem digit144_spec (s : ℕ) (x y : ℤ) :
    (digit144 s (residue s x) (residue s y):ℤ) =
      ((x*y+(2:ℤ)^s/2)/2^s+2^143)%2^144 := by
  obtain ⟨q,hq⟩ := shift_mod s x y
  change (((((residue s x * residue s y + 2^s/2) >>> s) + 2^143) &&& (2^144-1):ℕ):ℤ) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  push_cast
  rw [hq,add_right_comm,Int.add_mul_ediv_right _ _ (by positivity : (2:ℤ)^s ≠ 0),
    add_right_comm]
  norm_num

theorem natural_dot (n : ℕ) (x y : ℤ) :
    (digit144 (144*(n-1)) (residue (144*(n-1)) x) (residue (144*(n-1)) y) : ℤ) - 2^143 =
      readDot 144 n x y := by
  rw [digit144_spec,readDot_spec,Lanes.dot,lane,← pow_mul]
  rfl

@[expose] def cut (u v : ℕ) := (digit144 18576 u v) >>> 62

theorem cut_eq (x y : ℤ) :
    (cut (residue 18576 x) (residue 18576 y):ℤ) =
      (readDot 144 130 x y >>> 62) + 2^81 := by
  have h : (digit144 18576 (residue 18576 x) (residue 18576 y):ℤ) - 2^143 =
      readDot 144 130 x y := natural_dot 130 x y
  unfold cut
  rw [Nat.shiftRight_eq_div_pow,Int.shiftRight_eq_div_pow,← h]
  push_cast
  omega

@[expose] def scan (bound x : ℕ) : List ℕ → Bool
  | [] => true
  | y::ys => Nat.ble (cut x y) bound && scan bound x ys

@[expose] def under (bound : ℕ) (xs ys : List ℤ) :=
  let vs := ys.map (residue 18576)
  xs.all fun x => scan bound (residue 18576 x) vs

end Blocks
end FormalChemResearch.PerdewSunFx.D128
