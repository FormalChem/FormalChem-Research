module

public import FormalChemResearch.ZZUnimodality.Examples.Posets
public import FormalChemResearch.ZZUnimodality.Analysis.Moments

@[expose] public section
open Polynomial Filter
open scoped Topology
namespace FormalChemResearch.ZZ.Posets
noncomputable section

def pinnedBase (R : Type*) [CommSemiring R] (n : ℕ) : R[X] := (1+2*X)^2*(1+X)^n
def pinnedShift (R : Type*) [CommSemiring R] (n : ℕ) : R[X] := (3+2*X)^2*(2+X)^n

theorem pinned_shift (R : Type*) [CommSemiring R] (n : ℕ) :
    (pinnedBase R n).comp (X+1) = pinnedShift R n := by
  simp only [pinnedBase,pinnedShift,mul_comp,add_comp,one_comp,X_comp,pow_comp,ofNat_comp]
  congr 2 <;> ring

theorem pinned_roots {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ((pinnedBase ℂ n).IsRoot z ↔ z = -(1/2) ∨ z = -1) ∧
    ((pinnedShift ℂ n).IsRoot z ↔ z = -(3/2) ∨ z = -2) := by
  simp only [IsRoot,pinnedBase,pinnedShift,eval_mul,eval_add,eval_X,eval_pow,eval_one,eval_ofNat,
    mul_eq_zero,pow_eq_zero_iff hn,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  constructor <;> constructor <;> rintro (h|h) <;> first | left; linear_combination h / 2 | right; linear_combination h | left; linear_combination 2*h

def meanAtOne (p : ℝ[X]) : ℝ := p.derivative.eval 1 / p.eval 1
def varianceAtOne (p : ℝ[X]) : ℝ :=
  p.derivative.derivative.eval 1 / p.eval 1 + meanAtOne p - (meanAtOne p)^2

private theorem moments_mul (p q : ℝ[X]) (hp : p.eval 1 ≠ 0) (hq : q.eval 1 ≠ 0) :
    meanAtOne (p*q) = meanAtOne p + meanAtOne q ∧
    varianceAtOne (p*q) = varianceAtOne p + varianceAtOne q := by
  simp only [varianceAtOne,meanAtOne,derivative_mul,derivative_add,eval_add,eval_mul]
  constructor <;> field_simp ; ring

theorem pinned_moments (n : ℕ) :
    meanAtOne (pinnedBase ℝ n) = 4/3 + n/2 ∧
    varianceAtOne (pinnedBase ℝ n) = 4/9 + n/4 := by
  induction n with
  | zero =>
    norm_num [pinnedBase,meanAtOne,varianceAtOne,derivative_pow,derivative_mul,derivative_add]
  | succ n ih =>
    have he : pinnedBase ℝ (n+1) = pinnedBase ℝ n * (1+X) := by simp [pinnedBase,pow_succ,mul_assoc]
    have hp : (pinnedBase ℝ n).eval 1 ≠ 0 := by simp [pinnedBase]; positivity
    obtain ⟨hm,hv⟩ := moments_mul (pinnedBase ℝ n) (1+X) hp (by norm_num)
    rw [he,hm,hv,ih.1,ih.2]
    constructor <;> norm_num [meanAtOne,varianceAtOne] <;> ring

def pinnedRatio (n : ℕ) := varianceAtOne (pinnedBase ℝ n) / meanAtOne (pinnedBase ℝ n)

theorem pinned_ratio_eq (n : ℕ) : pinnedRatio n = (9*n+16)/(18*n+48) ∧
    pinnedRatio n = 1/2 - 8/(18*n+48) := by
  have h := pinned_moments n
  rw [pinnedRatio,h.1,h.2]
  constructor <;> field_simp <;> ring

theorem pinned_ratio_strictMono : StrictMono pinnedRatio := by
  intro n m h
  rw [(pinned_ratio_eq _).2,(pinned_ratio_eq _).2]
  have hn : (n : ℝ) < m := by exact_mod_cast h
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)) _

theorem pinned_ratio_tendsto : Tendsto pinnedRatio atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n : ℕ => 18*(n : ℝ)+48) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 18)).atTop_add (tendsto_const_nhds (x := (48 : ℝ)))
  have hz := (tendsto_const_nhds (x := (8 : ℝ))).div_atTop ht
  simpa only [← (pinned_ratio_eq _).2,sub_zero] using
    (tendsto_const_nhds (x := (1/2 : ℝ))).sub hz

theorem pinned_ratio_247 : pinnedRatio 247 = 2239/4494 := by rw [(pinned_ratio_eq _).1]; norm_num

end
end FormalChemResearch.ZZ.Posets

open Finset Polynomial
namespace FormalChemResearch.ZZ.Posets
noncomputable section
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]

private def unionAntichains : IndependentFamily P × IndependentFamily Q ≃ IndependentFamily (P ⊕ Q) where
  toFun ab := ⟨ab.1.val.disjSum ab.2.val, by
    intro x hx y hy hne h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hne (congrArg Sum.inl (ab.1.property.eq (inl_mem_disjSum.mp hx)
          (inl_mem_disjSum.mp hy) (Sum.inl_le_inl_iff.mp h)))
      | inr b => exact Sum.not_inl_le_inr h
    | inr a =>
      cases y with
      | inl b => exact Sum.not_inr_le_inl h
      | inr b => exact hne (congrArg Sum.inr (ab.2.property.eq (inr_mem_disjSum.mp hx)
          (inr_mem_disjSum.mp hy) (Sum.inr_le_inr_iff.mp h)))⟩
  invFun s := (⟨s.val.toLeft, fun _ ha _ hb hn h => hn (Sum.inl.inj
    (s.property.eq (mem_toLeft.mp ha) (mem_toLeft.mp hb) (Sum.inl_le_inl_iff.mpr h)))⟩,
    ⟨s.val.toRight, fun _ ha _ hb hn h => hn (Sum.inr.inj
    (s.property.eq (mem_toRight.mp ha) (mem_toRight.mp hb) (Sum.inr_le_inr_iff.mpr h)))⟩)
  left_inv _ := Prod.ext (Subtype.ext toLeft_disjSum) (Subtype.ext toRight_disjSum)
  right_inv _ := Subtype.ext toLeft_disjSum_toRight

theorem antichainPoly_disjoint_sum : antichainPoly (P ⊕ Q) = antichainPoly P * antichainPoly Q := by
  classical
  rw [antichainPoly,← unionAntichains.sum_comp (fun a : IndependentFamily (P ⊕ Q) => (X : ℕ[X]) ^ a.val.card)]
  simp [unionAntichains, pow_add, antichainPoly, Fintype.sum_prod_type, sum_mul, mul_sum]
  exact sum_comm

abbrev pinnedPoset (n : ℕ) := (SpinedOrder 2 0 (fun _ => 0) ⊕ SpinedOrder 2 0 (fun _ => 0)) ⊕
  SpinedOrder 0 n (fun _ => 0)

theorem pinnedPoset_antichainPoly (n : ℕ) : antichainPoly (pinnedPoset n) = pinnedBase ℕ n := by
  have h : antichainPoly (SpinedOrder 2 0 fun _ => 0) = 1+2*X := by
    rw [SpinedOrder.antichainPoly_spine]; simp [SpinedOrder.incomparableLeaves, nsmul_eq_mul]
  have ht : antichainPoly (SpinedOrder 0 n fun _ => 0) = (1+X)^n := by
    rw [SpinedOrder.antichainPoly_spine]; simp
  change antichainPoly (_ ⊕ _) = _
  rw [antichainPoly_disjoint_sum,antichainPoly_disjoint_sum, h,ht,pinnedBase,pow_two]

theorem pinnedPoset_cubePoly (n : ℕ) : cubePoly (pinnedPoset n) = pinnedShift ℕ n := by
  rw [cubePoly_eq_antichainPoly_shift,pinnedPoset_antichainPoly,pinned_shift]

end
end FormalChemResearch.ZZ.Posets

open Polynomial
namespace FormalChemResearch.ZZ.Posets
noncomputable section

private def extendedCoeff (p : ℕ[X]) : ℤ → ℕ
  | .ofNat n => p.coeff n
  | .negSucc _ => 0

private def orderedMinors (p : ℕ[X]) := ∀ i j : ℤ, i ≤ j →
  extendedCoeff p i * extendedCoeff p (j+1) ≤ extendedCoeff p (i+1) * extendedCoeff p j

private theorem seq_mul_linear (p : ℕ[X]) (a b : ℕ) (z : ℤ) :
    extendedCoeff (p*(C a + C b * X)) z = a*extendedCoeff p z + b*extendedCoeff p (z-1) := by
  cases z with
  | negSucc n => rfl
  | ofNat n =>
    cases n with
    | zero =>
      change (p*(C a+C b*X)).coeff 0 = a*p.coeff 0 + b*0
      simp [mul_add,←mul_assoc,Nat.mul_comm]
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by change ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ); push_cast; omega]
      change (p*(C a + C b*X)).coeff (n+1) = a*p.coeff (n+1) + b*p.coeff n
      simp [mul_add, ← mul_assoc,coeff_mul_X,Nat.mul_comm]

private theorem cross_mul (p : ℕ[X]) (h : orderedMinors p) (a b : ℕ) : orderedMinors (p*(C a+C b*X)) := by
  intro i j hij
  by_cases he : i = j
  · subst j; exact (Nat.mul_comm _ _).le
  have hi := h i j hij
  have hp := h (i-1) (j-1) (by omega)
  have hm := h (i-1) j (by omega)
  have hn := h i (j-1) (by omega)
  simp only [sub_add_cancel] at hp hm hn
  have hx := hm.trans hn
  simp only [seq_mul_linear,add_sub_cancel_right]
  nlinarith [Nat.mul_le_mul_left (a*a) hi, Nat.mul_le_mul_left (b*b) hp, Nat.mul_le_mul_left (a*b) hx]

private theorem cross_one : orderedMinors 1 := by
  have eqv (i : ℤ) : extendedCoeff 1 i = if i = 0 then 1 else 0 := by
    cases i with
    | negSucc n => simp [extendedCoeff]
    | ofNat n => simp [extendedCoeff,coeff_one]
  intro i j hij
  simp only [eqv]
  split_ifs <;> omega

private theorem cross_product (a b c d m n : ℕ) :
    orderedMinors ((C a + C b*X)^m*(C c+C d*X)^n) := by
  have grow (p : ℕ[X]) (hp : orderedMinors p) (x y k : ℕ) : orderedMinors (p*(C x + C y*X)^k) := by
    induction k with
    | zero => simpa using hp
    | succ k ih => simpa only [pow_succ,← mul_assoc] using cross_mul _ ih x y
  apply grow
  simpa using grow 1 cross_one a b m

private theorem shape_of_cross {p : ℕ[X]} (h : orderedMinors p) :
    (∀ k : ℕ, p.coeff k * p.coeff (k+2) ≤ p.coeff (k+1)^2) ∧ Unimodal p := by
  constructor
  · intro k
    have he := h (k : ℤ) ((k+1 : ℕ) : ℤ) (by omega)
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,← Nat.cast_add] at he
    have hs (r : ℕ) : extendedCoeff p (r : ℤ) = p.coeff r := rfl
    simpa only [hs,pow_two] using he
  · classical
    by_cases hd : ∃ k, p.coeff (k+1) < p.coeff k
    · let m := Nat.find hd
      refine ⟨m,fun k hk => le_of_not_gt (Nat.find_min hd hk),?_⟩
      intro k hk
      have hm : p.coeff (m+1) < p.coeff m := Nat.find_spec hd
      have hmk : p.coeff m * p.coeff (k+1) ≤ p.coeff (m+1) * p.coeff k := h m k (by exact_mod_cast hk)
      by_contra! hr
      exact (not_lt_of_ge hmk) ((Nat.mul_le_mul_right _ hm.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left hr (by omega)))
    · refine ⟨p.natDegree, fun k _ => le_of_not_gt (fun h => hd ⟨k,h⟩),fun k hk => ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k+1)]
      exact Nat.zero_le _

theorem pinned_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedBase ℕ n).coeff k * (pinnedBase ℕ n).coeff (k+2) ≤ (pinnedBase ℕ n).coeff (k+1)^2) ∧
    Unimodal (pinnedBase ℕ n) := by
  apply shape_of_cross
  simpa [pinnedBase] using cross_product 1 2 1 1 2 n

theorem pinnedZZ_logConcave_unimodal (n : ℕ) :
    (∀ k, (pinnedShift ℕ n).coeff k * (pinnedShift ℕ n).coeff (k+2) ≤ (pinnedShift ℕ n).coeff (k+1)^2) ∧
    Unimodal (pinnedShift ℕ n) := by
  apply shape_of_cross
  simpa [pinnedShift] using cross_product 3 2 2 1 2 n

end
end FormalChemResearch.ZZ.Posets
