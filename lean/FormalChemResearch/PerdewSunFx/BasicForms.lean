module

public import FormalChemResearch.PerdewSunFx.AreaPack


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem area_form {w : ℕ} (hw : Bounded w) (x y : ℝ) :
    Form x y 62 61 197 (packed w) (blendGrid 62 61 (at64 w) x y) := by
  refine ⟨ℕ × ℕ,range 63 ×ˢ range 62,Prod.fst,Prod.snd,
    fun p => at64 w p.1 p.2 * Nat.choose 62 p.1 * Nat.choose 61 p.2,?_,?_,?_,?_⟩
  · simp only [mem_product,mem_range]
    exact fun _ h => ⟨Nat.le_of_lt_succ h.1,Nat.le_of_lt_succ h.2⟩
  · rw [sum_product]
    apply le_trans (b:=∑ _i ∈ range 63, ∑ _j ∈ range 62, ((2:ℤ)^62*2^62*2^61))
    · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_mul]
      have he := hw i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))
      have ha : |at64 w i j| ≤ 2^62 := by unfold at64; rw [abs_le];omega
      exact mul_le_mul (mul_le_mul ha (choose_bound (le_refl 62) _) (abs_nonneg _)
        (by positivity)) (choose_bound (le_refl 61) _) (abs_nonneg _) (by positivity)
    · norm_num
  · rw [sum_product,packed_eq]
  · rw [sum_product,blendGrid,blendRow]
    refine sum_congr rfl fun i _ => ?_
    rw [blendRow,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Int.cast_mul,Int.cast_natCast,basisWeight,mono]
    ring

theorem radial_form {s t : ℤ} {a : ℕ} (hs : |s| ≤ 2^a) (ht : |t| ≤ 2^a) (x y : ℝ) :
    Form x y 1 0 (a+1) (s+t*X) ((1-x)*s+x*t) := by
  have h := (Form.term (x:=x) (y:=y) (by decide : 0 ≤ 1) (le_refl 0) hs).add
    (Form.term (le_refl 1) (le_refl 0) ht)
  simpa [mono,mul_comm] using h

theorem angular_form {s t : ℤ} {a : ℕ} (hs : |s| ≤ 2^a) (ht : |t| ≤ 2^a) (x y : ℝ) :
    Form x y 0 1 (a+1) (s+t*Y) ((1-y)*s+y*t) := by
  have h := (Form.term (x:=x) (y:=y) (le_refl 0) (by decide : 0 ≤ 1) hs).add
    (Form.term (le_refl 0) (le_refl 1) ht)
  simpa [mono,mul_comm] using h

theorem e_form (x y : ℝ) : Form x y 1 0 1 (1+X) 1 := by
  simpa using radial_form (s:=1) (t:=1) (a:=0) (by norm_num) (by norm_num) x y

theorem f_form (x y : ℝ) : Form x y 0 1 1 (1+Y) 1 := by
  simpa using angular_form (s:=1) (t:=1) (a:=0) (by norm_num) (by norm_num) x y

theorem numeral (x y : ℝ) (n : ℕ) : Form x y 0 0 n (2^n) (2^n) := by
  simpa using Form.const (x:=x) (y:=y) (a:=n) (z:=2^n) (by simp)

theorem scaled_form {x y v : ℝ} {m n a b : ℕ} {z c : ℤ} (h : Form x y m n a z v)
    (hc : |c| ≤ 2^b) : Form x y m n (b+a) (c*z) ((c:ℝ)*v) := by
  simpa only [zero_add] using (Form.const (x:=x) (y:=y) hc).mul h

end Replay

end FormalChemResearch.PerdewSunFx.D128
