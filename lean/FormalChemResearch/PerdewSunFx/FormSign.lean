module

public import FormalChemResearch.PerdewSunFx.SignBits


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem Form.nonneg {x y : ℝ} {z : ℤ} {b : ℕ} {v : ℝ}
    (h : Form x y 62 69 b z v) (hb : b ≤ 1790) (ok : clearSign z = true)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : 0 ≤ v := by
  classical
  obtain ⟨ι,s,i,j,c,hi,hc,hz,hv⟩ := h
  let addr (k : ι) := 70*i k+j k
  let f (a : ℕ) := ∑ k ∈ s with addr k = a, c k
  have hs (k : ι) (hk : k ∈ s) : addr k ∈ range 4410 := by
    obtain ⟨hu,hw⟩ := hi k hk
    rw [mem_range]
    unfold addr
    omega
  have hf (a : ℕ) (_ : a < 4410) : |f a| ≤ 2^1790 := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      abs_nonneg _)).trans (hc.trans (pow_le_pow_right₀ (by norm_num) hb))
  have he : z = ∑ a ∈ range 4410, f a*Y^a := by
    rw [hz,← sum_fiberwise_of_maps_to hs]
    refine sum_congr rfl fun a _ => ?_
    unfold f
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [← (mem_filter.mp hk).2]
    have eq : X = Y^70 := by unfold X Y; rw [mul_comm 70 bits, pow_mul]
    rw [eq,← pow_mul]
    unfold addr
    rw [pow_add,mul_assoc]
  have hn := clean_score ok
  rw [he] at hn
  have hl := sign_sum hn hf
  rw [hv,← sum_fiberwise_of_maps_to hs]
  refine sum_nonneg fun a ha => ?_
  have hg : (∑ k ∈ s with addr k = a, (c k:ℝ)*mono x y 62 69 (i k) (j k)) =
      (f a:ℝ)*mono x y 62 69 (a/70) (a%70) := by
    unfold f
    rw [Int.cast_sum,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk,heq⟩ := mem_filter.mp hk
    have := (hi k hk).2
    unfold addr at heq
    rw [show a/70=i k by omega,show a%70=j k by omega]
  rw [hg]
  refine mul_nonneg (by exact_mod_cast hl a (mem_range.mp ha)) ?_
  unfold mono
  have := hx.1
  have := hy.1
  have := sub_nonneg.mpr hx.2
  have := sub_nonneg.mpr hy.2
  positivity

end Replay

end FormalChemResearch.PerdewSunFx.D128
