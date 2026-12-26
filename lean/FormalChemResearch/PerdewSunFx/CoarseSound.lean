module

public import FormalChemResearch.PerdewSunFx.CoarseScan

public import FormalChemResearch.PerdewSunFx.CoarseCredit

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Coarse
open Blocks Partition

@[expose] def left (p : Edge) (i : ℕ) :=
  (62-i)*(61-i)*(2^40+p.1)*(2^40-p.1)
@[expose] def mid (p : Edge) (i : ℕ) :=
  i*(62-i)*((2^40+p.1)*(2^40-p.2)+(2^40+p.2)*(2^40-p.1))
@[expose] def right (p : Edge) (i : ℕ) :=
  i*(i-1)*(2^40+p.2)*(2^40-p.2)

theorem centered_cast {p : Edge} (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40) (g : Table)
    (i j : ℕ) (hi : i ≤ 62) :
    centered p g i j =
      (left p i:ℤ)*penalty g i j + mid p i*penalty g (i-1) j +
      right p i*penalty g (i-2) j := by
  unfold centered liftInt left mid right
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub ht,Nat.cast_sub (hp.trans ht),
    Nat.cast_pow,Nat.cast_ofNat]
  by_cases he : i = 0
  · subst i; norm_num; ring
  rw [show 61-(i-1)=62-i by omega,show i-1-1=i-2 by omega]
  ring

theorem angular_cast {p : Edge} (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40)
    (ws : List ℕ) (i j : ℕ) (hi : i ≤ 62) (hj : j ≤ 61) :
    multiplyAxis (0,0) false (centered p (unpackGrid ws) i) j =
      2^40*(61*((left p i:ℤ)+mid p i+right p i)*(2^81-2^44-220) -
        (left p i* (blendNat (ws[i]?.getD 0) j:ℤ) +
          mid p i*(blendNat (ws[i-1]?.getD 0) j:ℤ) +
          right p i*(blendNat (ws[i-2]?.getD 0) j:ℤ))) := by
  rw [multiplyAxis,liftInt,centered_cast hp ht _ _ _ hi,centered_cast hp ht _ _ _ hi]
  simp only [axisPair,Bool.false_eq_true,↓reduceIte,penalty,unpackGrid,blendNat,
    Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj,Nat.cast_ofNat]
  ring

theorem passes_check {p q : Edge} {ws : List ℕ} {c : ℕ}
    (hp : p.1 ≤ p.2) (ht : p.2 ≤ 2^40) (ok : passes p q ws c = true) :
    entryCheck (baseGrid p q false (unpackGrid ws)) c = true := by
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := (Nat.cast_le (α:=ℤ)).mpr (Nat.ble_eq.mp h)
  change (↑(3*2^40*(left p i*blendNat (ws[i]?.getD 0) j +
    mid p i*blendNat (ws[i-1]?.getD 0) j + right p i*blendNat (ws[i-2]?.getD 0) j):ℕ):ℤ)
    ≤ ↑(c + 2*2^44*61*62*2^80*((61-j)*q.1+j*q.2) +
      3*2^40*61*(left p i+mid p i+right p i)*(2^81-2^44-220):ℕ) at hh
  push_cast at hh
  rw [decide_eq_true_eq,baseGrid,show multiplyAxis q false = multiplyAxis (0,0) false by rfl,
    angular_cast hp ht _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi)) hj']
  simp only [multiplyAxis,axisPair,Bool.not_false,↓reduceIte,liftInt]
  linarith only [hh]

theorem coarse_sign {p q : Edge} {ws : List ℕ} {c : ℕ}
    (ok : passes p q ws c = true) (h : valid p q c = true) :
    signAt false (root p q) (baseGrid p q false (unpackGrid ws)) := by
  have hc := of_decide_eq_true h
  apply sign_of_check (passes_check hc.1 hc.2.1 ok)
  · intro r u hi hr hu ht
    rw [Int.cast_natCast]
    exact valid_credit h hi hr hu ht
  · simp only [root]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.1) (by positivity),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.2.2.1) (by positivity)⟩

end Coarse

end FormalChemResearch.PerdewSunFx.D128
