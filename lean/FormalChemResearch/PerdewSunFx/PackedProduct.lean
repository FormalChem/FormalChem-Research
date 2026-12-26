module

public import FormalChemResearch.PerdewSunFx.PackedDot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Lanes

/-- Evaluate a low-to-high vector at a power of two. -/
@[expose] def packList (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::xs => a + (packList w xs <<< w)

theorem pack_spec (w : ℕ) (xs : List ℤ) :
    packList w xs = encode (2^w) xs.length (fun i => xs[i]?.getD 0) := by
  induction xs with
  | nil => simp [packList,encode]
  | cons a xs ih =>
    rw [packList,ih,Int.shiftLeft_eq,List.length_cons,encode,encode,sum_range_succ',sum_mul]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,
      mul_one,pow_succ,mul_assoc]
    ring

@[expose] def front (w n : ℕ) (a : ℕ → ℤ) :=
  packList w ((List.range n).map a)

theorem front_eq (w n : ℕ) (a : ℕ → ℤ) :
    front w n a = encode (2^w) n a := by
  rw [front,pack_spec,List.length_map,List.length_range,encode,encode]
  refine sum_congr rfl fun i hi => ?_
  have h : i < (List.range n).length := by simpa using hi
  rw [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
  rfl

@[expose] def dot (w n : ℕ) (x y : ℤ) :=
  lane (2^w) (n-1) (x*y)

theorem dot_spec {w n : ℕ} (hw : 2 ≤ w) (hn : 0 < n) {a b : ℕ → ℤ} {A B : ℤ}
    (ha : ∀ i < n, |a i| ≤ A) (hb : ∀ i < n, |b i| ≤ B) (h : 4*((n:ℤ)*(A*B)) ≤ 2^w) :
    dot w n (front w n a) (front w n (reverse n b)) = ∑ i ∈ range n, a i * b i := by
  rw [dot,front_eq,front_eq]
  have hs : (4:ℤ) ≤ 2^w := (show (4:ℤ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hw)
  exact recover_dot hs hn ha hb h

end Lanes

end FormalChemResearch.PerdewSunFx.D128
