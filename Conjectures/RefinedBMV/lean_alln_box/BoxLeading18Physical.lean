import BoxLeading18GWord
import BoxLeading18HWord
import BoxLeading18PWord
import BoxLeading18QWord
import BoxLaneBlock
import BoxFastSourceSound
import BoxExactMargin
import BoxLeading18Word
import BoxLeading18GZero
import BoxLeading18HZero
import BoxLeading18PZero

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private abbrev B : ℤ := (1 <<< 1896 : ℕ)
private theorem prefix_rates : ∀ a ∈ boxInputG++boxInputH++boxInputP++boxInputQ, a.epsDegree≤7 := by
  set_option maxRecDepth 40000 in decide +kernel

private theorem mass_bound : 2*boxMassPoly (boxFlatten 138 (boxFullOuter 18 98 98 18)) < B := by
  have bound (s : List BoxAtom) (D : BoxIndexedSource s) (m : ℤ) (h : D.wholeTotal 18 98 18=m) :
      boxTotalRaw s 18 98 98 18 = m :=
    (box_whole_total_sound D 18 98 98 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm.trans h
  have H := box_total_raw_bounds 18 98 98 18 138
  rw [bound _ _ _ BoxLeading18G_mass,bound _ _ _ BoxLeading18H_mass,
    bound _ _ _ BoxLeading18P_mass,bound _ _ _ BoxLeading18Q_mass] at H
  have h : 2*(BoxLeading18GMass^2*BoxLeading18HMass + BoxLeading18PMass^2*BoxLeading18QMass) < B := by
    decide +kernel
  omega

private theorem word_value : boxLeading18Word = boxOuterEval 138 B (boxFullOuter 18 98 98 18) := by
  have row (s : List BoxAtom) (D : BoxIndexedSource s) (i : ℕ) (hi : i≤18) :
      boxEvalRaw s B 138 18 98 i 98 = D.wholeRow B 18 98 138 i :=
    (box_whole_row_sound D B 18 98 138 i 98 hi (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm
  have g (i : ℕ) (hi : i<7) : boxEvalRaw boxInputG B 138 18 98 i 98 = 0 := by
    rw [row _ BoxLeading18GSource i (by omega)]
    interval_cases i
    · exact BoxLeading18G_zero_0
    · exact BoxLeading18G_zero_1
    · exact BoxLeading18G_zero_2
    · exact BoxLeading18G_zero_3
    · exact BoxLeading18G_zero_4
    · exact BoxLeading18G_zero_5
    · exact BoxLeading18G_zero_6
  have h (i : ℕ) (hi : i<4) : boxEvalRaw boxInputH B 138 18 98 i 98 = 0 := by
    rw [row _ BoxLeading18HSource i (by omega)]
    interval_cases i
    · exact BoxLeading18H_zero_0
    · exact BoxLeading18H_zero_1
    · exact BoxLeading18H_zero_2
    · exact BoxLeading18H_zero_3
  have p (i : ℕ) (hi : i<9) : boxEvalRaw boxInputP B 138 18 98 i 98 = 0 := by
    rw [row _ BoxLeading18PSource i (by omega)]
    interval_cases i
    · exact BoxLeading18P_zero_0
    · exact BoxLeading18P_zero_1
    · exact BoxLeading18P_zero_2
    · exact BoxLeading18P_zero_3
    · exact BoxLeading18P_zero_4
    · exact BoxLeading18P_zero_5
    · exact BoxLeading18P_zero_6
    · exact BoxLeading18P_zero_7
    · exact BoxLeading18P_zero_8
  rw [box_leading_eval B 18 98 98 138 g h p,
    row _ BoxLeading18GSource 7 (by decide +kernel),row _ BoxLeading18HSource 4 (by decide +kernel),
    row _ BoxLeading18PSource 9 (by decide +kernel),row _ BoxLeading18QSource 0 (by decide +kernel),
    BoxLeading18G_leading,BoxLeading18H_leading,BoxLeading18P_leading,BoxLeading18Q_leading]
  rfl

theorem box_leading18_payload {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (l : ℕ) (hl : l≤98) (r : BoxIntegerJet) (block : ℤ)
    (hblock : boxLaneBlock 1896 13662 (138*l) 138 boxLeading18Word = block)
    (hdigits : ∀ j : Fin 138, r.atDegree j.val = boxBlockDigit 1896 j.val block * 22^(137-j.val))
    (hs : r.signCheck 137 = true ∧ r.err=0) (e : ℝ) (he : InRange 22 e) :
    0 ≤ coeff univ term 20 4 18 l e := by
  have deg := box_full_order 18 98 98 7 prefix_rates 18
  apply box_complete_poly_nonneg term hrep 18 98 98 18 l 137 (by decide +kernel) hl (by decide +kernel)
    (by decide +kernel) r hs.2 hs.1 _ _ e he
  · have := deg l
    omega
  · intro j hj
    have h := hdigits (⟨j,by omega⟩ : Fin 138)
    rw [←hblock,box_block_digit_eq_lane 1896 13662 (138*l) 137 j hj] at h
    have lane := box_locally_bounded_digit (boxFullOuter 18 98 98 18) boxLeading18Word 1896 138 13662 l j
      (by decide +kernel) (by omega) (by omega) (fun i hi => by have := deg i; omega) mass_bound
      (by rw [word_value])
    simpa only [lane] using h

end
end RefinedBMV.AllNCubic.Interior
