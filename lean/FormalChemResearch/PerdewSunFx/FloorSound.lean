module

public import FormalChemResearch.PerdewSunFx.FloorWord


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem centered_nat {p : Edge} (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40)
    (ws : List ℕ) (i j : ℕ) (hi : i ≤ 62) :
    centered p (unpackGrid ws) i j =
      ((Coarse.left p i:ℤ)+Coarse.mid p i+Coarse.right p i)*(2^81-2^44-220) -
        (negPart (Coarse.left p i) (Coarse.mid p i) (Coarse.right p i)
          (ws[i]?.getD 0) (ws[i-1]?.getD 0) (ws[i-2]?.getD 0) j:ℤ) := by
  rw [Coarse.centered_cast hp ht _ _ _ hi]
  unfold penalty unpackGrid negPart
  push_cast
  ring

theorem parts_eq {p : Edge} (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40)
    (q : Edge) (v : Bool) (ws : List ℕ) (i j : ℕ) (hi : i ≤ 62) (hj : j ≤ 61) :
    ((parts p q v ws i j).1:ℤ) - (parts p q v ws i j).2 =
      2^62*unitScale + baseGrid p q v (unpackGrid ws) i j := by
  unfold baseGrid multiplyAxis liftInt
  rw [centered_nat hp ht _ _ _ hi,centered_nat hp ht _ _ _ hi]
  cases v <;> simp only [axisPair,parts,amounts,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub hj] <;> norm_num <;> ring

@[expose] def Bounded (w : ℕ) := ∀ i ≤ 62, ∀ j ≤ 61, read64 w (62*i+j) < 2^63
@[expose] def Below (w : ℕ) (g : Table) := ∀ i ≤ 62, ∀ j ≤ 61,
    (unitScale:ℤ)*at64 w i j ≤ g i j

theorem approved {p q : Edge} {v : Bool} {ws : List ℕ} {w : ℕ}
    (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40) (h : approve p q v ws w = true) :
    Bounded w ∧ Below w (baseGrid p q v (unpackGrid ws)) := by
  have H (i : ℕ) (hi : i ≤ 62) (j : ℕ) (hj : j ≤ 61) :=
    (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp h i
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  constructor
  · intro i hi j hj
    have := Nat.ble_eq.mp (H i hi j hj).1
    omega
  · intro i hi j hj
    have e := Int.ofNat_le.mpr (Nat.ble_eq.mp (H i hi j hj).2)
    rw [Nat.cast_add,Nat.cast_mul] at e
    have he := parts_eq hp ht q v ws i j hi hj
    unfold at64
    linarith only [e,he]

end Replay

end FormalChemResearch.PerdewSunFx.D128
