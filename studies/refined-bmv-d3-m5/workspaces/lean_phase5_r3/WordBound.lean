import MarkedTrace
import GapQuadratic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


def encodeBlocks (l : List ℕ) : List Bool :=
  l.flatMap fun a => true :: List.replicate a false

theorem encodeBlocks_count (l : List ℕ) :
    (encodeBlocks l).count false = l.sum ∧ (encodeBlocks l).count true = l.length := by
  induction l with
  | nil => simp [encodeBlocks]
  | cons a l ih =>
    change ((true :: (List.replicate a false ++ encodeBlocks l)).count false = _ ∧
      (true :: (List.replicate a false ++ encodeBlocks l)).count true = _)
    simp [List.count_replicate, ih.1, ih.2, add_comm]

theorem letters_encode (K B : Mat d) (l : List ℕ) :
    letters K B (encodeBlocks l) = (l.map fun a => B * K^a).prod := by
  induction l with
  | nil => simp [letters, encodeBlocks]
  | cons a l ih =>
    change letters K B (true :: (List.replicate a false ++ encodeBlocks l)) = _
    rw [letters_cons, letters_append, ih]
    simp [letters, mul_assoc]

def swapPrice (k m : ℕ) (E : ℝ) :=
  (k : ℝ) * m * (((k-1 : ℕ) : ℝ) * (m-1 : ℕ) *
    (256 * (k : ℝ)^3 * 4^(m-2) * E) / 2)

def tailPrice (m : ℕ) : ℝ := 96 * 4^(m-2) * (m : ℝ) * ((m : ℝ)-1)

theorem energy_nonneg (m : ℕ) (K B : Mat d) (hB : B.IsHermitian) :
    0 ≤ energy m K B hB := by
  unfold energy
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem block_difference {K B : Mat d} (hK : K.IsHermitian) (hn : ‖K‖ ≤ 1)
    (hB : B.IsHermitian) {a b : Fin m → ℕ} (ha : a ∈ compositions k m)
    (hb : b ∈ compositions k m) :
    |blockTrace K B a - blockTrace K B b| ≤ swapPrice k m (energy m K B hB) := by
  have he := energy_nonneg m K B hB
  have hcount (c : Fin m → ℕ) (hc : c ∈ compositions k m) :
      (encodeBlocks (List.ofFn c)).count false = k ∧
      (encodeBlocks (List.ofFn c)).count true = m := by
    simpa [List.sum_ofFn, mem_compositions.mp hc] using encodeBlocks_count (List.ofFn c)
  have h := word_difference K B hK hB (by positivity :
    0 ≤ 256 * (k : ℝ)^3 * 4^(m-2) * energy m K B hB) (marked_all hK hn hB k m)
    _ _ (hcount _ ha).1 (hcount _ ha).2 (hcount _ hb).1 (hcount _ hb).2
  simpa only [letters_encode, List.map_ofFn, Function.comp_def, blockTrace, swapPrice] using h

theorem gap_difference {K B : Mat d} (hK : K.IsHermitian) (hx : ‖K‖ ≤ 1)
    (hB : B.IsHermitian) (hm : 1 ≤ m) (k : ℕ)
    (s t : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs' : ∑ i, s i = 1) (ht' : ∑ i, t i = 1) :
    -(swapPrice k m (energy m K B hB)) ≤ pathMoment hK B s k - pathMoment hK B t k := by
  let L := swapPrice k m (energy m K B hB)
  let W := fun a : Fin m → ℕ => blockTrace K B a
  have aux (a : Fin m → ℕ) (ha : a ∈ compositions k m) :
      pathMoment hK B t k ≤ W a + L := by
    rw [moment_blocks hK B hm]
    calc
      _ ≤ ∑ b ∈ compositions k m, gapWeight t b * (W a + L) := by
        refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (gapWeight_nonneg ht b)
        exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (block_difference hK hx hB hb ha))
      _ = _ := by rw [← sum_mul, gapWeight_sum ht', one_mul]
  have main : pathMoment hK B t k - L ≤ pathMoment hK B s k := by
    rw [moment_blocks hK B hm s]
    calc
      _ = ∑ a ∈ compositions k m, gapWeight s a * (pathMoment hK B t k - L) := by
        rw [← sum_mul, gapWeight_sum hs', one_mul]
      _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (sub_le_iff_le_add.mpr (aux a ha)) (gapWeight_nonneg hs a)
  change -L ≤ _
  linarith only [main]

theorem all_moments_bound {K B : Mat d} (hK : K.IsHermitian) (hx : ‖K‖ ≤ 1)
    (hB : B.IsHermitian) (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    -(swapPrice k m (energy m K B hB)) ≤ momentDelta n m hK B k := by
  let t := fun _ : Fin m => (m : ℝ)⁻¹
  have ht : ∑ i, t i = 1 := by simp [t, mul_inv_cancel₀ (show (m : ℝ) ≠ 0 by positivity)]
  let L := swapPrice k m (energy m K B hB)
  let C := compositions n m
  have hC : 0 < (C.card : ℝ) := lt_of_le_of_ne (by positivity)
    (compositions_card_ne_zero n m hm).symm
  rw [momentDelta, le_sub_iff_add_le, ← div_eq_inv_mul, le_div_iff₀ hC]
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  have hs : ∑ i, grid n c i = 1 := by
    unfold grid
    rw [← sum_div, composition_sum_cast hc, div_self (by positivity)]
  exact le_sub_iff_add_le.mp (gap_difference hK hx hB hm k (grid n c) t
    (fun _ => by unfold grid; positivity) (fun _ => by unfold t; positivity) hs ht)

theorem swapPrice_le {E : ℝ} (he : 0 ≤ E) (hm : 3 ≤ m) (hk : 3 ≤ k) :
    swapPrice k m E ≤ tailPrice m * (k : ℝ)^7 * E := by
  have h1 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 ≤ (m : ℝ)-1 := by linarith
  unfold swapPrice tailPrice
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have h : (k : ℝ)-1 ≤ (3/4 : ℝ)*k^3 := by
    have h3 : (3 : ℝ)^2 ≤ (k : ℝ)^2 := pow_le_pow_left₀ (by norm_num) h1 _
    nlinarith only [h1, mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (k : ℝ))]
  have hp := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 128 * (k : ℝ)^4 * m * (m-1 : ℝ) * 4^(m-2)*E by positivity)
  linarith only [hp]

end
end RefinedBMV.Phase5R3
