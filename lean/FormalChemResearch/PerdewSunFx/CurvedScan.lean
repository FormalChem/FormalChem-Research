module

public import FormalChemResearch.PerdewSunFx.GridLimit

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis

structure Cap where
  c : ℕ
  dx : ℕ
  dy : ℕ
  dd : ℕ

@[expose] def capAt (a : Cap) (v : Bool) (i j : ℕ) :=
  2^81 - 2^44 - 220 + a.c + a.dx*i + a.dd*i*(i-1) + a.dy*(if v then 60-j else j)

@[expose] def strip (a : Cap) (v : Bool) (i x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, y::ys => Nat.ble (cut x y) (capAt a v i j) && strip a v i x (j+1) ys

@[expose] def across (a : Cap) (v : Bool) (ys : List ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | i, x::xs => strip a v i (residue 18576 x) 0 ys && across a v ys (i+1) xs

@[expose] def curved (a : Cap) (v : Bool) (xs ys : List ℤ) :=
  across a v (ys.map (residue 18576)) 0 xs

private theorem strip_le {a : Cap} {v : Bool} {i x j k y : ℕ} {ys : List ℕ}
    (h : strip a v i x j ys = true) (hy : ys[k]? = some y) :
    cut x y ≤ capAt a v i (j+k) := by
  induction ys generalizing k j with
  | nil => simp at hy
  | cons b bs ih =>
    simp only [strip,Bool.and_eq_true,Nat.ble_eq] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hy
      subst b;exact h.1
    | succ k =>
      rw [show j+k.succ=j+1+k by omega]
      exact ih h.2 hy

private theorem across_le {a : Cap} {v : Bool} {j i k y : ℕ} {x : ℤ}
    {xs : List ℤ} {ys : List ℕ}
    (h : across a v ys i xs = true) (hx : xs[k]? = some x) (hy : ys[j]? = some y) :
    cut (residue 18576 x) y ≤ capAt a v (i+k) j := by
  induction xs generalizing i k with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [across,Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
      subst b;simpa using strip_le h.1 hy
    | succ k =>
      rw [show i+k.succ=i+1+k by omega]
      exact ih h.2 hx

theorem curved_le {p q : Edge} {v : Bool} {xs ys : List ℤ} {a : Cap}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns v q)) ys)
    (ok : curved a v xs ys = true) (i : ℕ) (hi : i ≤ 60) (j : ℕ) (hj : j ≤ 60) :
    gridEntry p q v i j ≤ (capAt a v i j:ℤ)-2^81 := by
  replace hi : i < 61 := by omega
  replace hj : j < 61 := by omega
  have h₁ := (hx i hi).2
  have h₂ := (hy j hj).2
  have h₃ := congrArg (Option.map (residue 18576)) h₂
  rw [← List.getElem?_map,Option.map_some] at h₃
  have ht := Int.ofNat_le.mpr (across_le ok h₁ h₃)
  rw [cut_eq,zero_add] at ht
  rw [← block_eq hx hy hi hj,blockGrid,ite_eq_left (show i < 61 ∧ j < 61 by omega),
    Axis.read,Axis.read,h₁,h₂,Option.getD_some,Option.getD_some,finish]
  exact le_sub_iff_add_le.mpr ht

end Blocks

end FormalChemResearch.PerdewSunFx.D128
