import BoxExactPhysical
import BoxExactDigits
import BoxExactFirstClaim
import BoxJetSound

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private def firstG : PackedFactorRows boxInputG ((1 <<< 456 : ℕ):ℤ) 130 18 13 18 18 where
  rows := BoxExactFirstGRows
  mass := 0xcbdfe60bc63e4f6f1b6f5219a1c02fd9fa9647a0
  nonneg := by decide +kernel
  packed i hi := by
    apply Eq.trans _ (box_grouped_raw_eval BoxExactFirstGConfig boxInputG i)
    interval_cases i
    · exact (BoxExactFirstGCheck0).1.symm
    · exact (BoxExactFirstGCheck1).1.symm
    · exact (BoxExactFirstGCheck2).1.symm
    · exact (BoxExactFirstGCheck3).1.symm
    · exact (BoxExactFirstGCheck4).1.symm
    · exact (BoxExactFirstGCheck5).1.symm
    · exact (BoxExactFirstGCheck6).1.symm
    · exact (BoxExactFirstGCheck7).1.symm
    · exact (BoxExactFirstGCheck8).1.symm
    · exact (BoxExactFirstGCheck9).1.symm
    · exact (BoxExactFirstGCheck10).1.symm
    · exact (BoxExactFirstGCheck11).1.symm
    · exact (BoxExactFirstGCheck12).1.symm
    · exact (BoxExactFirstGCheck13).1.symm
    · exact (BoxExactFirstGCheck14).1.symm
    · exact (BoxExactFirstGCheck15).1.symm
    · exact (BoxExactFirstGCheck16).1.symm
    · exact (BoxExactFirstGCheck17).1.symm
    · exact (BoxExactFirstGCheck18).1.symm
  bounded i hi := by
    apply le_of_eq_of_le (box_grouped_raw_mass BoxExactFirstGConfig boxInputG i).symm
    interval_cases i
    · exact (BoxExactFirstGCheck0).2
    · exact (BoxExactFirstGCheck1).2
    · exact (BoxExactFirstGCheck2).2
    · exact (BoxExactFirstGCheck3).2
    · exact (BoxExactFirstGCheck4).2
    · exact (BoxExactFirstGCheck5).2
    · exact (BoxExactFirstGCheck6).2
    · exact (BoxExactFirstGCheck7).2
    · exact (BoxExactFirstGCheck8).2
    · exact (BoxExactFirstGCheck9).2
    · exact (BoxExactFirstGCheck10).2
    · exact (BoxExactFirstGCheck11).2
    · exact (BoxExactFirstGCheck12).2
    · exact (BoxExactFirstGCheck13).2
    · exact (BoxExactFirstGCheck14).2
    · exact (BoxExactFirstGCheck15).2
    · exact (BoxExactFirstGCheck16).2
    · exact (BoxExactFirstGCheck17).2
    · exact (BoxExactFirstGCheck18).2

private def firstH : PackedFactorRows boxInputH ((1 <<< 456 : ℕ):ℤ) 130 18 13 18 18 where
  rows := BoxExactFirstHRows
  mass := 0x1b8181c116d63bdf6179329379152c20
  nonneg := by decide +kernel
  packed i hi := by
    apply Eq.trans _ (box_grouped_raw_eval BoxExactFirstHConfig boxInputH i)
    interval_cases i
    · exact (BoxExactFirstHCheck0).1.symm
    · exact (BoxExactFirstHCheck1).1.symm
    · exact (BoxExactFirstHCheck2).1.symm
    · exact (BoxExactFirstHCheck3).1.symm
    · exact (BoxExactFirstHCheck4).1.symm
    · exact (BoxExactFirstHCheck5).1.symm
    · exact (BoxExactFirstHCheck6).1.symm
    · exact (BoxExactFirstHCheck7).1.symm
    · exact (BoxExactFirstHCheck8).1.symm
    · exact (BoxExactFirstHCheck9).1.symm
    · exact (BoxExactFirstHCheck10).1.symm
    · exact (BoxExactFirstHCheck11).1.symm
    · exact (BoxExactFirstHCheck12).1.symm
    · exact (BoxExactFirstHCheck13).1.symm
    · exact (BoxExactFirstHCheck14).1.symm
    · exact (BoxExactFirstHCheck15).1.symm
    · exact (BoxExactFirstHCheck16).1.symm
    · exact (BoxExactFirstHCheck17).1.symm
    · exact (BoxExactFirstHCheck18).1.symm
  bounded i hi := by
    apply le_of_eq_of_le (box_grouped_raw_mass BoxExactFirstHConfig boxInputH i).symm
    interval_cases i
    · exact (BoxExactFirstHCheck0).2
    · exact (BoxExactFirstHCheck1).2
    · exact (BoxExactFirstHCheck2).2
    · exact (BoxExactFirstHCheck3).2
    · exact (BoxExactFirstHCheck4).2
    · exact (BoxExactFirstHCheck5).2
    · exact (BoxExactFirstHCheck6).2
    · exact (BoxExactFirstHCheck7).2
    · exact (BoxExactFirstHCheck8).2
    · exact (BoxExactFirstHCheck9).2
    · exact (BoxExactFirstHCheck10).2
    · exact (BoxExactFirstHCheck11).2
    · exact (BoxExactFirstHCheck12).2
    · exact (BoxExactFirstHCheck13).2
    · exact (BoxExactFirstHCheck14).2
    · exact (BoxExactFirstHCheck15).2
    · exact (BoxExactFirstHCheck16).2
    · exact (BoxExactFirstHCheck17).2
    · exact (BoxExactFirstHCheck18).2

private def firstP : PackedFactorRows boxInputP ((1 <<< 456 : ℕ):ℤ) 130 18 13 18 18 where
  rows := BoxExactFirstPRows
  mass := 0x5f1beb4ae6e73ad68c24d42b690e9b4101602c8d40
  nonneg := by decide +kernel
  packed i hi := by
    apply Eq.trans _ (box_grouped_raw_eval BoxExactFirstPConfig boxInputP i)
    interval_cases i
    · exact (BoxExactFirstPCheck0).1.symm
    · exact (BoxExactFirstPCheck1).1.symm
    · exact (BoxExactFirstPCheck2).1.symm
    · exact (BoxExactFirstPCheck3).1.symm
    · exact (BoxExactFirstPCheck4).1.symm
    · exact (BoxExactFirstPCheck5).1.symm
    · exact (BoxExactFirstPCheck6).1.symm
    · exact (BoxExactFirstPCheck7).1.symm
    · exact (BoxExactFirstPCheck8).1.symm
    · exact (BoxExactFirstPCheck9).1.symm
    · exact (BoxExactFirstPCheck10).1.symm
    · exact (BoxExactFirstPCheck11).1.symm
    · exact (BoxExactFirstPCheck12).1.symm
    · exact (BoxExactFirstPCheck13).1.symm
    · exact (BoxExactFirstPCheck14).1.symm
    · exact (BoxExactFirstPCheck15).1.symm
    · exact (BoxExactFirstPCheck16).1.symm
    · exact (BoxExactFirstPCheck17).1.symm
    · exact (BoxExactFirstPCheck18).1.symm
  bounded i hi := by
    apply le_of_eq_of_le (box_grouped_raw_mass BoxExactFirstPConfig boxInputP i).symm
    interval_cases i
    · exact (BoxExactFirstPCheck0).2
    · exact (BoxExactFirstPCheck1).2
    · exact (BoxExactFirstPCheck2).2
    · exact (BoxExactFirstPCheck3).2
    · exact (BoxExactFirstPCheck4).2
    · exact (BoxExactFirstPCheck5).2
    · exact (BoxExactFirstPCheck6).2
    · exact (BoxExactFirstPCheck7).2
    · exact (BoxExactFirstPCheck8).2
    · exact (BoxExactFirstPCheck9).2
    · exact (BoxExactFirstPCheck10).2
    · exact (BoxExactFirstPCheck11).2
    · exact (BoxExactFirstPCheck12).2
    · exact (BoxExactFirstPCheck13).2
    · exact (BoxExactFirstPCheck14).2
    · exact (BoxExactFirstPCheck15).2
    · exact (BoxExactFirstPCheck16).2
    · exact (BoxExactFirstPCheck17).2
    · exact (BoxExactFirstPCheck18).2

private def firstQ : PackedFactorRows boxInputQ ((1 <<< 456 : ℕ):ℤ) 130 18 13 18 18 where
  rows := BoxExactFirstQRows
  mass := 0x29e28c6d6bfe5d308f99d80000
  nonneg := by decide +kernel
  packed i hi := by
    apply Eq.trans _ (box_grouped_raw_eval BoxExactFirstQConfig boxInputQ i)
    interval_cases i
    · exact (BoxExactFirstQCheck0).1.symm
    · exact (BoxExactFirstQCheck1).1.symm
    · exact (BoxExactFirstQCheck2).1.symm
    · exact (BoxExactFirstQCheck3).1.symm
    · exact (BoxExactFirstQCheck4).1.symm
    · exact (BoxExactFirstQCheck5).1.symm
    · exact (BoxExactFirstQCheck6).1.symm
    · exact (BoxExactFirstQCheck7).1.symm
    · exact (BoxExactFirstQCheck8).1.symm
    · exact (BoxExactFirstQCheck9).1.symm
    · exact (BoxExactFirstQCheck10).1.symm
    · exact (BoxExactFirstQCheck11).1.symm
    · exact (BoxExactFirstQCheck12).1.symm
    · exact (BoxExactFirstQCheck13).1.symm
    · exact (BoxExactFirstQCheck14).1.symm
    · exact (BoxExactFirstQCheck15).1.symm
    · exact (BoxExactFirstQCheck16).1.symm
    · exact (BoxExactFirstQCheck17).1.symm
    · exact (BoxExactFirstQCheck18).1.symm
  bounded i hi := by
    apply le_of_eq_of_le (box_grouped_raw_mass BoxExactFirstQConfig boxInputQ i).symm
    interval_cases i
    · exact (BoxExactFirstQCheck0).2
    · exact (BoxExactFirstQCheck1).2
    · exact (BoxExactFirstQCheck2).2
    · exact (BoxExactFirstQCheck3).2
    · exact (BoxExactFirstQCheck4).2
    · exact (BoxExactFirstQCheck5).2
    · exact (BoxExactFirstQCheck6).2
    · exact (BoxExactFirstQCheck7).2
    · exact (BoxExactFirstQCheck8).2
    · exact (BoxExactFirstQCheck9).2
    · exact (BoxExactFirstQCheck10).2
    · exact (BoxExactFirstQCheck11).2
    · exact (BoxExactFirstQCheck12).2
    · exact (BoxExactFirstQCheck13).2
    · exact (BoxExactFirstQCheck14).2
    · exact (BoxExactFirstQCheck15).2
    · exact (BoxExactFirstQCheck16).2
    · exact (BoxExactFirstQCheck17).2
    · exact (BoxExactFirstQCheck18).2

private theorem first_eps_bound : ∀ a ∈ boxInputG++boxInputH++boxInputP++boxInputQ, a.epsDegree ≤ 7 := by
  decide +kernel

private theorem first_modulus_eq : ((1 <<< 456 : ℕ):ℤ)^1820 = boxFirstModulus := by decide +kernel
private theorem first_err_zero : boxFirstControls.err = 0 := by decide +kernel

set_option maxRecDepth 16000 in
theorem box_first_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (e : ℝ) (he : InRange 22 e) : 0 ≤ coeff univ term 20 4 18 13 e := by
  let f := (boxFullOuter 18 13 18 18).coeff 13
  have hc (j : Fin 130) : f.coeff j.val = boxFirstRaw[j.val]?.getD 0 := by
    have h := box_exact_digit (w := 456) (l := 13) (j := j.val) (by decide +kernel) 130
      (by decide +kernel) j.isLt first_eps_bound firstG firstH firstP firstQ (by decide +kernel)
    change boxLane 456 1820 (1690+j.val)
      (boxRowTriple (((1 <<< 456 : ℕ):ℤ)^1820) BoxExactFirstGRows BoxExactFirstHRows 18 -
       boxRowTriple (((1 <<< 456 : ℕ):ℤ)^1820) BoxExactFirstPRows BoxExactFirstQRows 18) =
      f.coeff j.val at h
    rw [first_modulus_eq] at h
    exact h.symm.trans (box_first_read j).1
  have hdeg : f.natDegree < 130 :=
    Nat.lt_succ_of_le (box_full_outer_degree 18 13 18 18 7 first_eps_bound 13)
  have eqn : (∑ j ∈ range 130, (boxFirstControls.atDegree j:ℝ)*(22*e)^j) =
      (22:ℝ)^129 * boxReadOuter e (boxFullOuter 18 13 18 18) 13 := by
    change _ = 22^129 * f.eval₂ (Int.castRingHom ℝ) e
    rw [eval₂_eq_sum_range' _ hdeg,mul_sum]
    apply sum_congr rfl
    intro j hj
    let t : Fin 130 := ⟨j,mem_range.mp hj⟩
    rw [(box_first_read t).2,← hc t]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.coe_castRingHom,Fin.val_mk,mul_pow,t]
    rw [show (22:ℝ)^129 = 22^(129-j)*22^j by rw [← pow_add]; congr 1; have := mem_range.mp hj; omega]
    ring
  have hp : 0 < (22:ℝ)^129 * boxReadOuter e (boxFullOuter 18 13 18 18) 13 := by
    apply box_integer_sign_pos boxFirstControls 129 box_first_controls he
    rw [eqn]
    simp only [first_err_zero,Int.cast_zero,sub_zero,le_refl]
  have h := pos_of_mul_pos_right hp (by positivity)
  rw [box_full_exact_physical 18 13 18 18 13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) e he.1] at h
  rw [box_physical_coeff term hrep e he 18 13]
  exact mul_nonneg (by positivity) (pos_of_mul_pos_right h (by positivity)).le

end
end RefinedBMV.AllNCubic.Interior
