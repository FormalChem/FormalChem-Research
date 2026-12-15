import BoundaryPrefixData
import BoundaryRates

namespace RefinedBMV.AllNCubic

open SparseTerm BoundaryTable Polynomial

private theorem cmp_eq (B d a b : ℕ) : compareDigits B d a b = digitsDominate B d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih => simp only [compareDigits,digitsDominate,ih]

noncomputable section

private def rowPoly (k : ℕ) (t : SparseTerm) : Polynomial ℕ :=
  let a := 63-t.pow.rate
  let c := a*36-3*t.pow.step
  (X+36)^t.pow.eps * ((a:Polynomial ℕ)*X + (c:Polynomial ℕ))^k

private def rowPolys (pos : Bool) (k : ℕ) (xs : List SparseTerm) : Polynomial ℕ :=
  (xs.map fun t => C (if pos then t.coeff else -t.coeff).toNat * rowPoly k t).sum

private theorem row_eval (pos : Bool) (k : ℕ) (xs : List SparseTerm) (v : ℕ) :
    (rowPolys pos k xs).eval v = rowPart pos k v xs := by
  induction xs with
  | nil => simp [rowPart,rowPolys]
  | cons t xs ih =>
    change (C _ * rowPoly k t + rowPolys pos k xs).eval v = _ + rowPart pos k v xs
    simp [rowPoly,rowVal,eval_add,eval_mul,ih]

private theorem row_real (k : ℕ) (xs : List SparseTerm)
    (guard : ∀ t ∈ xs, t.pow.rate ≤ 63 ∧ 3*t.pow.step ≤ (63-t.pow.rate)*36)
    (n : ℝ) (hn : 36 ≤ n) :
    let v : ℝ := n-36
    (rowPolys true k xs).eval₂ (Nat.castRingHom ℝ) v -
      (rowPolys false k xs).eval₂ (Nat.castRingHom ℝ) v =
      (3*(n:ℝ))^k * score xs (rateMoment n 21 k) := by
  have hn' : n ≠ 0 := by linarith
  induction xs with
  | nil => simp [score,rowPolys]
  | cons t xs ih =>
    dsimp only at *
    have ht := guard t (by simp)
    specialize ih (fun u hu => guard u (by simp [hu]))
    have a : ((63-t.pow.rate:ℕ):ℝ) = 63-t.pow.rate := by rw [Nat.cast_sub ht.1]; norm_num
    have b : (((63-t.pow.rate)*36-3*t.pow.step:ℕ):ℝ) = (63-t.pow.rate)*36-3*t.pow.step := by
      rw [Nat.cast_sub ht.2]; push_cast; rw [a]
    have e : ((63-t.pow.rate:ℕ):ℝ)*((n:ℝ)-36)+(((63-t.pow.rate)*36-3*t.pow.step:ℕ):ℝ) =
        (3*(n:ℝ)) * (21-(t.pow.rate:ℝ)/3-(t.pow.step:ℝ)/n) := by rw [a,b]; field_simp; ring
    have cp : (t.coeff.toNat:ℝ) - ((-t.coeff).toNat:ℝ) = t.coeff := by
      have h : (t.coeff.toNat:ℤ) - ((-t.coeff).toNat:ℤ) = t.coeff := by omega
      exact_mod_cast h
    change (C t.coeff.toNat * rowPoly k t + rowPolys true k xs).eval₂ _ _ -
        (C (-t.coeff).toNat * rowPoly k t + rowPolys false k xs).eval₂ _ _ =
      _ * ((t.coeff:ℝ)*rateMoment n 21 k t.pow + score xs (rateMoment n 21 k))
    simp only [eval₂_add,eval₂_mul,eval₂_C,rowPoly,eval₂_pow,eval₂_X, eval₂_ofNat,eval₂_natCast,
      Nat.coe_castRingHom, sub_add_cancel, rateMoment]
    rw [e,mul_pow]
    linear_combination ih + ((n:ℝ)^t.pow.eps * (3*(n:ℝ))^k *
      (21-(t.pow.rate:ℝ)/3-(t.pow.step:ℝ)/n)^k)*cp

private theorem prefix_mass_lt (k : ℕ) : rowPart true k 1 rateTerms < prefixBase k ∧
    rowPart false k 1 rateTerms < prefixBase k := by
  let m := max (rowPart true k 1 rateTerms) (rowPart false k 1 rateTerms)
  have h : m < prefixBase k := by
    unfold prefixBase
    rw [Nat.one_shiftLeft]
    exact Nat.lt_log2_self
  exact ⟨(le_max_left ..).trans_lt h,(le_max_right ..).trans_lt h⟩

theorem prefixRow_sound (k : ℕ) (hc : prefixRow k = true) (n : ℝ) (hn : 36 ≤ n)
    (guard : ∀ t ∈ rateTerms, t.pow.rate ≤ 63 ∧ 3*t.pow.step ≤ (63-t.pow.rate)*36) :
    0 ≤ score rateTerms (rateMoment n 21 k) := by
  obtain ⟨h₁,h₂⟩ := prefix_mass_lt k
  have hcheck : digitsDominate (prefixBase k) (k+13) (rowPart true k (prefixBase k) rateTerms)
      (rowPart false k (prefixBase k) rateTerms) = true := by simpa [prefixRow,cmp_eq] using hc
  let p := rowPolys true k rateTerms
  let q := rowPolys false k rateTerms
  have hpos : 0 ≤ n-36 := sub_nonneg.mpr hn
  have hle := packed_eval_le p q (prefixBase k) (k+13)
    (by simpa [p,row_eval] using h₁) (by simpa [q,row_eval] using h₂)
    (by simpa [p,q,row_eval] using hcheck) hpos
  have h := sub_nonneg.mpr hle
  change 0 ≤ (rowPolys true k rateTerms).eval₂ _ _ - (rowPolys false k rateTerms).eval₂ _ _ at h
  rw [row_real k rateTerms guard n hn] at h
  have hn' : 0 < n := by linarith
  exact nonneg_of_mul_nonneg_right h (by positivity)

end
end RefinedBMV.AllNCubic
