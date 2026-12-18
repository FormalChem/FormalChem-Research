import Stage7CClosure.Decay
import Stage7BridgeRepair.S7DirectTailDecay

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem slowest :
    s6DirectSlowest certificate (0 : Fin 14) = -1 / 17179869184 := by
  let b0 : Fin 7 := 0
  let last : Fin (certificate.Y b0).rank := ⟨5, Nat.lt_succ_self 5⟩
  have hb : (certificate.Y b0).mode = .phasor 0 := by
    change CMode.phasor ((0 : ℕ) / (8:ℝ)) = _
    norm_num
  have he : cBlockSlowestCoeff (certificate.Y b0) (some (0 : Fin 14)) = -1 / 262144 := by
    rw [cBlockSlowestCoeff, ite_eq_left hb, Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
    · change (star ((certificate.Y b0).v last (0 : Fin 14)) * (certificate.Y b0).v0 last).re = _
      rw [y_last.1, y_last.2, star_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      norm_num
    · intro l _ hl
      have hz := y_slow_vanish b0 l (.inr fun h => hl (Fin.ext h))
      simp only [CBlock.coeff, hz, star_zero, zero_mul, Complex.zero_re]
  unfold s6DirectSlowest
  erw [Finset.sum_eq_single_of_mem b0 (Finset.mem_univ _)]
  · change (rateY 0)^2 * _ = _
    erw [rateY_zero, he]
    norm_num
  · intro b _ h
    have hz (l : Fin (certificate.Y b).rank) :=
      y_slow_vanish b l (.inl fun eq => h (Fin.ext eq))
    unfold cBlockSlowestCoeff
    split <;> simp [cBlockAbsWeight, CBlock.coeff, hz]

theorem faster : s6DirectFaster certificate (0 : Fin 14) 768 ≤ 4 / 10^11 := by
  unfold s6DirectFaster
  refine (sum_le (x := 1 / 10^12 * (7 * (6 / 16))) fun i => ?_).trans ?_
  · split
    · norm_num
    · rename_i h
      have hu := sum_le (fun b => y_weight b i)
      change _ ≤ ((7:ℕ):ℝ) * (6 / 16) at hu
      refine mul_le_mul (rate_decay i h) (by simpa using hu)
        (Finset.sum_nonneg fun _ _ => cBlockAbsWeight_nonneg _ _ _) (by norm_num)
  · change ((14 : ℕ) : ℝ) * _ ≤ _
    norm_num

theorem hermite_charge : s7DirectHermCharge certificate 768 ≤ 1 / 10^15 := by
  unfold s7DirectHermCharge
  have he := sum_le (fun b => sum_le (fun i => sum_le (herm_charge_entry b i)))
  have hπ := Real.pi_lt_four.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hπ (by norm_num : (0:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 768))
    he ?_ (by norm_num)).trans ?_
  · refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (cBlockAbsWeight_nonneg _ _ _)
      (s6Pi32_nonneg (certificate.p_pos i).le))
      (lagAbsPoly_nonneg _ (mul_nonneg (certificate.p_pos i).le (sq_nonneg _)))) (Real.exp_pos _).le
  · change _ * (((30 : ℕ) : ℝ) * _) ≤ _
    norm_num

theorem direct : S7DirectTailSignOK certificate 768 := by
  refine .inr ⟨(0 : Fin 14), ?_, ?_, ?_, ?_⟩
  · intro i
    change rateY 0 ≤ rateY i
    by_cases hi : i = (0 : Fin 14)
    · exact hi ▸ le_rfl
    rw [rateY_zero]
    linarith [(rateY_range i hi).1]
  · intro i
    change rateY 0 ≤ rateE i * 768 / 2
    rw [rateY_zero]
    linarith [(rateE_range i).1]
  · intro i
    change 13 ≤ rateE i * 768^2
    linarith [(rateE_range i).1]
  · rw [slowest]
    linarith only [hermite_charge, faster]

end Stage7C
