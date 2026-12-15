import GapTrace
import CompositionVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


theorem block_average (hm : 1 ≤ m) (n : ℕ) (K B : Mat d) :
    (wordAvg n m K B).re = ((compositions n m).card : ℝ)⁻¹ *
      ∑ a ∈ compositions n m, blockTrace K B a := by
  rw [wordAvg_eq_compAvg n m hm, ← card_compositions n m hm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [blockTrace, List.ofFn_eq_map]

theorem block_single (K B : Mat d) (i : Fin m) (p : ℕ) :
    blockTrace K B (Pi.single i p) = ((K^p * B^m).trace).re := by
  obtain ⟨a,c,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange m
  rw [h, List.nodup_append, List.nodup_cons] at hn
  have ha : i ∉ a := fun hi => hn.2.2 i hi i List.mem_cons_self rfl
  have hc : i ∉ c := hn.2.1.1
  have hl : a.length + 1 + c.length = m := by
    have hs := congrArg List.length h
    simp only [List.length_finRange, List.length_append, List.length_cons] at hs
    omega
  have hmap (l : List (Fin m)) (hi : i ∉ l) :
      (l.map fun j => B * K ^ (Pi.single i p : Fin m → ℕ) j) = List.replicate l.length B := by
    apply List.map_eq_replicate_iff.mpr
    intro j hj
    simp [Pi.single_eq_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
  rw [blockTrace, List.ofFn_eq_map, h, List.map_append, List.map_cons, hmap a ha, hmap c hc,
    Pi.single_eq_same, List.prod_append, List.prod_cons, List.prod_replicate, List.prod_replicate,
    ← mul_assoc, ← mul_assoc, ← pow_succ, Matrix.trace_mul_cycle,
    Matrix.trace_mul_comm, ← pow_add, Nat.add_comm c.length, hl]

theorem card_two (hm : 1 ≤ m) :
    2 * ((compositions 2 m).card : ℝ) = m * ((m : ℝ)+1) := by
  rw [card_compositions _ _ hm, show 2 + m - 1 = m+1 by omega,
    Nat.choose_symm_of_eq_add (show m+1 = m-1+2 by omega)]
  have h := Nat.descFactorial_eq_factorial_mul_choose (m+1) 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.add_sub_cancel, mul_one, show Nat.factorial 2 = 2 by decide] at h
  exact_mod_cast h.symm

def grid (n : ℕ) (a : Fin m → ℕ) (j : Fin m) : ℝ := (a j : ℝ) / n

def momentDelta (n m : ℕ) {K : Mat d} (hK : K.IsHermitian) (B : Mat d) (k : ℕ) :=
  ((compositions n m).card : ℝ)⁻¹ *
    ∑ a ∈ compositions n m, pathMoment hK B (grid n a) k -
  pathMoment hK B (fun _ : Fin m => (m : ℝ)⁻¹) k

theorem paths_squares {K : Mat d} (hK : K.IsHermitian) (B : Mat d) (hm : 1 ≤ m) :
    onPaths hK B m (fun x => ∑ i, x i ^ 2) = m * twoInsert K B 0 m := by
  have he : (fun x : Fin m → ℝ => ∑ i, x i ^ 2) =
      ∑ i : Fin m, monomial (Pi.single i 2) := by
    funext x
    simp [Finset.sum_apply, monomial_single]
  rw [he, map_sum]
  simp_rw [paths_block hK B hm, block_single]
  simp [twoInsert, sq, mul_assoc]

theorem paths_total_square {K : Mat d} (hK : K.IsHermitian) (B : Mat d) (hm : 1 ≤ m) :
    onPaths hK B m (fun x => (∑ i, x i)^2) =
      (m * ((m : ℝ)+1)) * (wordAvg 2 m K B).re - m * twoInsert K B 0 m := by
  have he : (fun x : Fin m → ℝ => (∑ i, x i)^2) =
      (2 : ℝ) • (∑ a ∈ compositions 2 m, monomial a) - (fun x => ∑ i, x i^2) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      second_polynomial, add_sub_cancel_right]
  rw [he, map_sub, map_smul, map_sum, paths_squares hK B hm, smul_eq_mul,
    ← card_two hm, block_average hm, mul_assoc 2, ← mul_assoc _ _ (∑ a ∈ _, _),
    mul_inv_cancel₀ (compositions_card_ne_zero 2 m hm), one_mul]
  simp_rw [paths_block hK B hm]

theorem momentDelta_two {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (hn : 1 ≤ n) (hm : 2 ≤ m) :
    momentDelta n m hK B 2 =
      (1 + (m : ℝ)/n) / m * (twoInsert K B 0 m - (wordAvg 2 m K B).re) := by
  have he :
      ((compositions n m).card : ℝ)⁻¹ •
        (∑ a ∈ compositions n m, (fun x : Fin m → ℝ => (∑ i, grid n a i * x i)^2)) -
        (fun x => (∑ i, (m : ℝ)⁻¹ * x i)^2) =
      varianceFactor n m •
        ((m : ℝ) • (fun x : Fin m → ℝ => ∑ i, x i^2) - (fun x => (∑ i, x i)^2)) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact composition_variance hn hm x
  have h := congrArg (onPaths hK B m) he
  have hm' : 1 ≤ m := by omega
  rw [map_sub, map_smul, map_sum, map_smul, map_sub, map_smul, paths_squares hK B hm',
    paths_total_square hK B hm', smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  refine h.trans ?_
  unfold varianceFactor
  field_simp
  ring

theorem momentDelta_lower {K B : Mat d} (hK : K.IsHermitian)
    (hn : 1 ≤ n) (hm : 3 ≤ m) (hB : shape m B) :
    energy m K B hB.1 / (2 * m * ((m : ℝ)+1)) ≤ momentDelta n m hK B 2 := by
  have he : 0 ≤ energy m K B hB.1 := by
    unfold energy
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
  have hq := quadratic_trace K B hK hm hB
  rw [momentDelta_two hK B hn (by omega), div_le_iff₀ (by positivity)]
  have hh : 1 ≤ 1 + (m : ℝ)/n := le_add_of_nonneg_right (by positivity)
  exact hq.trans ((le_mul_of_one_le_left (he.trans hq) hh).trans_eq (by field_simp))

end
end RefinedBMV.Phase5R3
