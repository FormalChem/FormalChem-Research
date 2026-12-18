import Phase4ASpanRecord
import Phase4ASpanSound
import Phase4AMassSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial
noncomputable section

private def degrees (w : Nat) : Fin 5 →₀ Nat :=
  let d := phase4aWordDigit w
  Finsupp.single 0 (d 6) + Finsupp.single 1 (d 5) + Finsupp.single 2 (d 4) +
    Finsupp.single 3 (d 3) + Finsupp.single 4 (d 2)

private theorem inner_form (w : Nat) : inner w = monomial (degrees w) (phase4aWordCoefficient w) := by
  simp only [inner,C_apply,X_pow_eq_monomial,monomial_mul_monomial,degrees,zero_add,mul_one]

private theorem inner_degree {m r w : Nat} (h : phase4aFitsSpan m r w = true) (i : Fin 5) :
    (inner w).degreeOf i < widths i := by
  have hd : degrees w i < widths i := by
    have hs := of_decide_eq_true h
    fin_cases i <;> simp [degrees,widths,Finsupp.single_apply] <;> omega
  by_cases hz : phase4aWordCoefficient w = 0
  · rw [inner_form,hz,map_zero,degreeOf_zero]
    exact (Nat.zero_le _).trans_lt hd
  · simpa only [inner_form,degreeOf_monomial_eq _ _ hz] using hd

theorem span_eq (s n : Nat) : span s n = ((phase4aSpanWords s n).map inner).sum := by
  simp [span,phase4aSpanWords,List.map_map,Function.comp_def]

theorem span_degree {s n m r cost : Nat} (record : Phase4ASpanRecord s n m r cost) (i : Fin 5) :
    (span s n).degreeOf i < widths i := by
  have pos : 0 < widths i := by fin_cases i <;> decide +kernel
  have h := record.exponents
  rw [span_eq]
  generalize phase4aSpanWords s n = ws at h ⊢
  induction ws with
  | nil => simpa using pos
  | cons w ws ih =>
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp h
    exact (degreeOf_add_le ..).trans_lt (max_lt (inner_degree hw i) (ih ht))

theorem span_mass {s n m r cost : Nat} (record : Phase4ASpanRecord s n m r cost) :
    mass (span s n) ≤ (cost:ℤ) := by
  rw [← record.mass]
  rw [span_eq]
  generalize phase4aSpanWords s n = ws
  induction ws with
  | nil => simp [mass]
  | cons w ws ih =>
    have hw : mass (inner w) = |phase4aWordCoefficient w| := by rw [inner_form,mass_monomial]
    calc
      _ ≤ mass (inner w) + mass ((ws.map inner).sum) := mass_add_le .. 
      _ ≤ |phase4aWordCoefficient w| + (((ws.map fun q => (phase4aWordCoefficient q).natAbs).sum:Nat):ℤ) :=
        add_le_add hw.le ih
      _ = _ := by simp

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
