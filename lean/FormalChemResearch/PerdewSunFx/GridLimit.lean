module

public import FormalChemResearch.PerdewSunFx.NaturalDot

public import FormalChemResearch.PerdewSunFx.BlockRoot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis

theorem scan_bound {m x : ℕ} {ys : List ℕ} (h : scan m x ys = true) :
    ∀ y ∈ ys, cut x y ≤ m := by
  induction ys with
  | nil => simp
  | cons a as ih =>
    simp only [scan,Bool.and_eq_true,Nat.ble_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with h'|h'
    · exact h' ▸ h.1
    · exact ih h.2 _ h'

theorem under_bound {p q : Edge} {inv : Bool} {xs ys : List ℤ} {m : ℕ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys)
    (ok : under m xs ys = true) (i : ℕ) (hi : i ≤ 60) (j : ℕ) (hj : j ≤ 60) :
    gridEntry p q inv i j ≤ (m:ℤ)-2^81 := by
  replace hi : i < 61 := by omega
  replace hj : j < 61 := by omega
  have h₁ := (hx i hi).2
  have h₂ := (hy j hj).2
  have he := List.all_eq_true.mp ok _ (List.mem_of_getElem? h₁)
  have hh := scan_bound he _ (List.mem_map_of_mem (f:=residue 18576) (List.mem_of_getElem? h₂))
  have ht := Int.ofNat_le.mpr hh
  rw [cut_eq] at ht
  rw [← block_eq hx hy hi hj,blockGrid,ite_eq_left (show i < 61 ∧ j < 61 by omega),
    Axis.read,Axis.read,h₁,h₂,Option.getD_some,Option.getD_some,finish]
  exact le_sub_iff_add_le.mpr ht

theorem grid_cap {p q : Edge} {inv : Bool} {xs ys : List ℤ} {m : ℕ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys)
    (ok : under m xs ys = true) {x y : ℝ} (h₁ : x ∈ Set.Icc 0 1) (h₂ : y ∈ Set.Icc 0 1) :
    blendGrid 60 60 (gridEntry p q inv) x y ≤ (m:ℝ)-2^81 := by
  rw [← blend_const 60 x ((m:ℝ)-2^81)]
  apply blend_mono 60 h₁
  intro i hi
  rw [← blend_const 60 y ((m:ℝ)-2^81)]
  exact blend_mono 60 h₂ fun j hj => by exact_mod_cast under_bound hx hy ok i hi j hj

end Blocks

end FormalChemResearch.PerdewSunFx.D128
