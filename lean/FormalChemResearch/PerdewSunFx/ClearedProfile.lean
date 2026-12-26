module

public import FormalChemResearch.PerdewSunFx.ResidualTree

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Profile
open Minorant Partition

noncomputable section

@[expose] def factor (p : ℕ) : ℝ :=
  let s := unpack p
  ((s.r:ℝ)-s.l)^5*10^36

@[expose] def homogeneous (p : ℕ) (n d : ℝ) :=
  let s := unpack p
  value s.poly (10^9*n-s.l*d) (s.r*d-10^9*n)

theorem positive_factor {p : ℕ} (h : p ∈ candidates) : 0 < factor p := by
  have hc := List.all_eq_true.mp candidates_checked.2 p h
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd : 0 < ((unpack p).r:ℝ)-(unpack p).l := sub_pos.mpr (Nat.cast_lt.mpr hc.1)
  unfold factor
  dsimp only
  positivity

theorem homogenize {p : ℕ} (h : p ∈ candidates) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    d^5*factor p*profileValue p (a/d) = homogeneous p a d := by
  have h₀ := positive_factor h
  have he : ((unpack p).r:ℝ)-(unpack p).l ≠ 0 := by
    intro e
    simp [factor,e] at h₀
  have scaling (c : Coeff) (x y : ℝ) : d^5*value c x y = value c (d*x) (d*y) := by
    unfold value; ring
  unfold profileValue evaluate factor homogeneous
  dsimp only
  rw [show d^5*((((unpack p).r:ℝ)-(unpack p).l)^5*10^36) *
      (value (unpack p).poly (a/d*10^9-(unpack p).l) ((unpack p).r-a/d*10^9) /
      ((unpack p).r-(unpack p).l:ℝ)^5 /10^36) =
      d^5*value (unpack p).poly (a/d*10^9-(unpack p).l) ((unpack p).r-a/d*10^9)
      by field_simp]
  rw [scaling]
  congr 1 <;> field_simp

@[expose] def cleared (p q : ℕ) (a b d : ℝ) :=
  b^3 * homogeneous p a d * factor q + a^3 * homogeneous q b d * factor p

theorem clear_eq {p q : ℕ} (hp : p ∈ candidates) (hq : q ∈ candidates)
    (r u : ℝ) (hu : 0 < u) (v : Bool) :
    let s := if v then u else 1
    let d := if v then 1 else u
    let w := if v then u⁻¹ else u
    cleared p q ((1+r)*s) ((1-r)*s) d =
      2*d^8*factor p*factor q*coveredValue r w p q := by
  intro s d w
  have hd : 0 < d := by unfold d; split <;> positivity
  have he (a : ℝ) : a*s/d = a/w := by cases v <;> simp [s,d,w]
  rw [cleared,← homogenize hp _ hd,← homogenize hq _ hd,coveredValue]
  rw [← he (1+r),← he (1-r)]
  field_simp

@[expose] def comparison (p q : ℕ) (v : Bool) (r u z : ℝ) :=
  let s := if v then u else 1
  let d := if v then 1 else u
  2*d^8*factor p*factor q*z + scaleGrid*s*(1-r)*(1+r)*
    cleared p q ((1+r)*s) ((1-r)*s) d

theorem comparison_sound {p q : ℕ} (hp : p ∈ candidates) (hq : q ∈ candidates)
    {r u z : ℝ} {v : Bool} (hr : r ∈ Set.Ico 0 1) (hu : 0 < u)
    (hc : Credit r (if v then u⁻¹ else u) (coveredValue r (if v then u⁻¹ else u) p q))
    (h : 0 ≤ comparison p q v r u z) : 0 ≤ z + scaleGrid * adjustment v r u := by
  have he := clear_eq hp hq r u hu v
  dsimp only at he
  unfold comparison at h
  dsimp only at h
  rw [he] at h
  let k := 2*(if v then 1 else u)^8*factor p*factor q
  have hk : 0 < k := by
    have := positive_factor hp
    have := positive_factor hq
    unfold k; split <;> positivity
  have hw : 0 < (if v then u⁻¹ else u) := by split <;> positivity
  have hb := credit_bound hr hw hc
  have hs : 0 ≤ scaleGrid*(if v then u else 1)*(1-r)*(1+r) := by
    have := scale_positive
    have := sub_pos.mpr hr.2
    have : 0 < 1+r := by linarith [hr.1]
    split <;> positivity
  have h₀ := mul_le_mul_of_nonneg_left hb hs
  apply nonneg_of_mul_nonneg_right _ hk
  unfold adjustment k
  dsimp only
  linear_combination h + 2*(if v then 1 else u)^8*factor p*factor q*h₀

end
end Profile

end FormalChemResearch.PerdewSunFx.D128
