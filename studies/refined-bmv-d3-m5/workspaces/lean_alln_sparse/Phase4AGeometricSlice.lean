import Phase4AGeometricPoly
namespace RefinedBMV.AllNCubic.Interior.LowOrders
open MvPolynomial Phase4AKronecker
noncomputable section

private theorem words_size (ws : List Nat) {m r : Nat}
    (shape : ws.all (phase4aFitsSpan m r) = true) (h : Nat) :
    (fromWords ws h).degreeOf 0 < 35 ∧
    mass (fromWords ws h) ≤ (((ws.map fun w => (phase4aWordCoefficient w).natAbs).sum:Nat):ℤ)*2^28 := by
  induction ws with
  | nil => simp [fromWords,mass]
  | cons w ws ih =>
    obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp shape
    have bits := of_decide_eq_true hw
    obtain ⟨hd,hm⟩ := ih ht
    change (_ + fromWords ws h).degreeOf 0 < 35 ∧ mass (_ + fromWords ws h) ≤ _
    have d : (geomWord w).degreeOf 0 < 35 := (degree_word _).trans_lt (by omega)
    have bound : mass (geomWord w) ≤ |phase4aWordCoefficient w| * (2:ℤ)^28 :=
      (mass_geom_word w).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by decide +kernel) (by omega)) (abs_nonneg _))
    by_cases eq : degreeAtInfinity w=h
    · simp only [eq,ite_true]
      exact ⟨(degreeOf_add_le ..).trans_lt (max_lt d hd),
        (mass_add_le ..).trans (by simpa [add_mul] using add_le_add bound hm)⟩
    · simp only [eq,ite_false,zero_add,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
      exact ⟨hd,hm.trans (le_add_of_nonneg_left (mul_nonneg
        (Int.natCast_nonneg (phase4aWordCoefficient w).natAbs) (by decide +kernel : (0:ℤ)≤2^28)))⟩

private theorem coef_cost (xs : List Int) (h : Nat) :
    |xs[h]?.getD 0| ≤ ((xs.map Int.natAbs).sum:Nat) := by
  induction xs generalizing h with
  | nil => simp
  | cons c cs ih =>
    cases h with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.sum_cons,Nat.cast_add,Int.natCast_natAbs]
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    | succ h =>
      simp only [List.getElem?_cons_succ,List.map_cons,List.sum_cons,Nat.cast_add]
      exact (ih h).trans (le_add_of_nonneg_left (by positivity))

private theorem rates_size (cs : List Cell) {m r : Nat}
    (shape : cs.all (Cell.rateShape m r) = true) (h : Nat) :
    (fromRates cs h).degreeOf 0 < 35 ∧ mass (fromRates cs h) ≤ ((cs.map Cell.mass).sum:Nat) := by
  induction cs with
  | nil => simp [fromRates,mass]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨_,_,_,_,bd,_⟩ := of_decide_eq_true hc
    obtain ⟨hd,hm⟩ := ih ht
    let u := c.beta.offset.natAbs/3
    let v := c.gap.offset.natAbs/3
    let a := c.coefficients[h]?.getD 0
    change (monomialAt u v a + fromRates cs h).degreeOf 0 < 35 ∧
      mass (monomialAt u v a + fromRates cs h) ≤ _
    have d : (monomialAt u v a).degreeOf 0 < 35 := by
      rw [mono_eq]
      by_cases ha : a=0
      · simp [ha]
      · rw [degreeOf_monomial_eq _ _ ha]; simpa using bd
    refine ⟨(degreeOf_add_le ..).trans_lt (max_lt d hd),(mass_add_le ..).trans ?_⟩
    rw [mono_eq,mass_monomial]
    simpa only [List.map_cons,List.sum_cons,Nat.cast_add,Cell.mass] using
      add_le_add (coef_cost c.coefficients h) hm

theorem geometric_slice {s n m r cost : Nat} (shape : Phase4ASpanRecord s n m r cost)
    (small : cost < 2^43) (cs : List Cell) (valid : cs.all (Cell.rateShape m r) = true)
    (budget : (cs.map Cell.mass).sum < 2^62) (h : Nat)
    (eq : transformedSource s n h = transformedTarget cs h) :
    fromWords (phase4aSpanWords s n) h = fromRates cs h := by
  obtain ⟨dw,mw⟩ := words_size _ shape.exponents h
  obtain ⟨dr,mr⟩ := rates_size cs valid h
  rw [shape.mass] at mw
  apply equal_of_geometric_pack
  · exact (degreeOf_sub_le ..).trans_lt (max_lt dw dr)
  · intro d _
    change |(fromWords _ h).coeff d - (fromRates cs h).coeff d| < _
    have ha := (coeff_le_mass _ d).trans mw
    have hb := (coeff_le_mass _ d).trans mr
    have hs : (cost:ℤ) < 2^43 := by exact_mod_cast small
    have hb' : (((cs.map Cell.mass).sum:Nat):ℤ) < 2^62 := by exact_mod_cast budget
    have add := abs_add_le ((fromWords (phase4aSpanWords s n) h).coeff d) (-(fromRates cs h).coeff d)
    rw [← sub_eq_add_neg,abs_neg] at add
    unfold geometricBase
    omega
  · rw [pack_from_words,pack_from_rates]; exact eq

end
end RefinedBMV.AllNCubic.Interior.LowOrders
