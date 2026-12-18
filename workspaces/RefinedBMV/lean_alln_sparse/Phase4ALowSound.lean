import Phase4ALowOrders
import Phase4AMassSound
import Phase4APackedSound

namespace RefinedBMV.AllNCubic.Interior.LowOrders
open Phase4AKronecker MvPolynomial Finset
noncomputable section

abbrev EPoly := MvPolynomial (Fin 1) ℤ

def Rate.poly (a : Rate) : EPoly := C a.slope*X 0+C a.offset

def coeffPoly : List Int → EPoly
  | [] => 0
  | c :: cs => C c + X 0 * coeffPoly cs

def momentPoly (cs : List Cell) (k l : Nat) : EPoly :=
  (cs.map fun c => coeffPoly c.coefficients * c.beta.poly^k * c.gap.poly^l).sum

private theorem mass_C (c : Int) : mass (C c : EPoly) = |c| := mass_monomial 0 c

private theorem mass_X : mass (X 0 : EPoly) = 1 := by
  change mass (monomial _ 1 : EPoly) = _
  simpa using mass_monomial (Finsupp.single (0:Fin 1) 1) (1:ℤ)

private theorem mass_pow_le (p : EPoly) (n : Nat) : mass (p^n) ≤ (mass p)^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg p))

private theorem mass_coeff (cs : List Int) :
    mass (coeffPoly cs) ≤ ((cs.map Int.natAbs).sum:Nat) := by
  induction cs with
  | nil => simp [mass,coeffPoly]
  | cons c cs ih =>
    calc
      _ ≤ mass (C c : EPoly)+mass (X 0 * coeffPoly cs) := mass_add_le _ _
      _ ≤ |c| + mass (coeffPoly cs) := by
        rw [mass_C]; exact add_le_add le_rfl ((mass_mul_le ..).trans_eq (by rw [mass_X,one_mul]))
      _ ≤ _ := by simpa using add_le_add (le_refl |c|) ih

private theorem mass_rate (r : Rate) :
    mass r.poly ≤ (r.slope.natAbs+r.offset.natAbs:Nat) := by
  calc
    _ ≤ mass ((C r.slope:EPoly)*X 0) + mass (C r.offset:EPoly) := mass_add_le _ _
    _ ≤ mass (C r.slope:EPoly)*mass (X 0:EPoly)+mass (C r.offset:EPoly) := add_le_add (mass_mul_le ..) le_rfl
    _ = _ := by rw [mass_C,mass_C,mass_X]; simp

private theorem mass_moment (cs : List Cell) (k l : Nat) (h : cs.all Cell.valid = true) :
    mass (momentPoly cs k l) ≤ ((cs.map Cell.mass).sum:Nat) * (256:ℤ)^(k+l) := by
  induction cs with
  | nil => simp [momentPoly,mass]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,hb,hq⟩ := of_decide_eq_true hc
    have rate (r : Rate) (hr : r.slope.natAbs+r.offset.natAbs ≤ 256) (n : Nat) :
        mass (r.poly^n) ≤ (256:ℤ)^n :=
      (mass_pow_le _ _).trans (pow_le_pow_left₀ (mass_nonneg _) ((mass_rate r).trans (by exact_mod_cast hr)) _)
    have one := (mass_mul_le (coeffPoly c.coefficients * c.beta.poly^k) (c.gap.poly^l)).trans
      (mul_le_mul ((mass_mul_le _ _).trans (mul_le_mul (mass_coeff _) (rate _ hb k)
        (mass_nonneg _) (by positivity))) (rate _ hq l) (mass_nonneg _) (by positivity))
    change mass (_ + momentPoly cs k l) ≤ _
    apply (mass_add_le _ _).trans
    simpa [Cell.mass,pow_add,add_mul,mul_assoc] using add_le_add one (ih ht)

private theorem eval_coeff (x : Int) (cs : List Int) :
    eval (fun _ => x) (coeffPoly cs) = horner x cs := by
  induction cs with
  | nil => simp [horner,coeffPoly]
  | cons c cs ih =>
    change eval _ (C c + X 0 * coeffPoly cs) = c+x*horner x cs
    rw [map_add,map_mul,eval_C,eval_X,ih]

private theorem eval_moment (cs : List Cell) (k l : Nat) (h : cs.all Cell.valid = true) :
    eval (fun _ => radix) (momentPoly cs k l) = twoMoment cs k l := by
  induction cs with
  | nil => simp [momentPoly,twoMoment]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
    have hcoeff := (of_decide_eq_true hc).1
    change eval _ (_ + momentPoly cs k l) = _
    simp only [map_add,map_mul,map_pow,Rate.poly,eval_C,eval_X,eval_coeff,← hcoeff,ih ht,
      twoMoment,List.map_cons,List.sum_cons,Rate.atInt]

theorem moment_poly_zero (cs : List Cell) (k l : Nat) (hkl : k+l ≤ 30)
    (h : cs.all Cell.valid = true) (small : (cs.map Cell.mass).sum < 2^70)
    (numeric : twoMoment cs k l = 0) : momentPoly cs k l = 0 := by
  classical
  let p := momentPoly cs k l
  have hb : mass p < radix := by
    calc
      mass p ≤ _ := mass_moment cs k l h
      _ ≤ (2:ℤ)^70 * 256^30 := mul_le_mul (by exact_mod_cast small.le)
        (pow_le_pow_right₀ (by decide +kernel) hkl) (by positivity) (by positivity)
      _ < radix := by decide +kernel
  have ep := (eval_moment cs k l h).trans numeric
  have eq : ∑ d ∈ p.support, p.coeff d * radix^(d 0) = 0 := by
    simpa [p,MvPolynomial.eval_eq',Fin.prod_univ_one] using ep
  have hinj : Set.InjOn (fun d : Fin 1 →₀ ℕ => d 0) (p.support : Set _) := by
    intro d _ f _ hd
    apply Finsupp.ext
    intro i; fin_cases i; exact hd
  have hz := phase4a_packing_unique p.support (fun d => d 0) p.coeff (fun _ => 0)
    (B := radix) (by decide +kernel) hinj
    (by intro d _; simpa using (coeff_le_mass p d).trans_lt hb) (by simpa using eq)
  change p = 0
  ext d
  by_cases hd : d ∈ p.support
  · simpa using hz d hd
  · simpa using (MvPolynomial.notMem_support_iff.mp hd)

end
end RefinedBMV.AllNCubic.Interior.LowOrders
