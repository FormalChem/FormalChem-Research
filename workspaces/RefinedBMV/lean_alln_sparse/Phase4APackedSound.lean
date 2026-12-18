import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

namespace RefinedBMV.AllNCubic.Interior
open Finset

/-- If two signed coefficient tables agree at a packing base, their individual
digits agree whenever the encoding separates the keys and each difference has
magnitude less than the base. No list of empty slots is needed. -/
theorem phase4a_packing_unique {ι : Type*} (s : Finset ι) (pos : ι → ℕ) (a b : ι → ℤ)
    {B : ℤ} (hB : 0 < B) (hinj : Set.InjOn pos (s : Set ι))
    (hbound : ∀ i ∈ s, |a i-b i| < B)
    (hp : ∑ i ∈ s, a i*B^(pos i) = ∑ i ∈ s, b i*B^(pos i)) :
    ∀ i ∈ s, a i = b i := by
  classical
  let d := fun i => a i-b i
  let t := s.filter (fun i => d i ≠ 0)
  have ht : ∑ i ∈ t, d i*B^(pos i) = 0 := by
    calc
      _ = ∑ i ∈ s, d i*B^(pos i) := by
        apply sum_subset (filter_subset ..)
        intro j hj h
        have hd : d j = 0 := by
          by_contra hh
          exact h (mem_filter.mpr ⟨hj,hh⟩)
        rw [hd,zero_mul]
      _ = _ := by simp only [d,sub_mul,sum_sub_distrib,hp,sub_self]
  intro k hk
  by_contra bad
  have htk : k ∈ t := mem_filter.mpr ⟨hk,sub_ne_zero.mpr bad⟩
  obtain ⟨i,hi,hmin⟩ := t.exists_min_image pos ⟨k,htk⟩
  have his : i ∈ s := (mem_filter.mp hi).1
  have step (j : ι) (hj : j ∈ t.erase i) : pos i < pos j := by
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (hmin j hjt) (fun eq => hji (hinj (mem_filter.mp hjt).1 his eq.symm))
  let tail := ∑ j ∈ t.erase i, d j*B^(pos j-pos i-1)
  have hs : (∑ j ∈ t.erase i, d j*B^(pos j)) = B^(pos i)*(B*tail) := by
    simp only [tail,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := step j hj
    conv_lhs => rw [show pos j = pos i + 1 + (pos j - pos i - 1) by omega, pow_add,pow_succ]
    ring
  have hz : B^(pos i)*(d i+B*tail) = 0 := by
    rw [← sum_erase_add _ _ hi, hs] at ht
    linear_combination ht
  have hd := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hB.ne')
  have hdiv : B ∣ d i := ⟨-tail,by linear_combination hd⟩
  exact (mem_filter.mp hi).2 (Int.eq_zero_of_abs_lt_dvd hdiv (hbound i his))

/-- The positional equality can be evaluated against arbitrary real monomials,
including products of gap and exponential factors. -/
theorem phase4a_packed_eval {ι : Type*} (s : Finset ι) (pos : ι → ℕ) (a b : ι → ℤ)
    {B : ℤ} (hB : 0 < B) (hinj : Set.InjOn pos (s : Set ι))
    (hbound : ∀ i ∈ s, |a i-b i| < B)
    (hp : ∑ i ∈ s, a i*B^(pos i) = ∑ i ∈ s, b i*B^(pos i)) (w : ι → ℝ) :
    ∑ i ∈ s, (a i:ℝ)*w i = ∑ i ∈ s, (b i:ℝ)*w i := by
  exact sum_congr rfl fun i hi => by rw [phase4a_packing_unique s pos a b hB hinj hbound hp i hi]

namespace Phase4AKronecker

abbrev Poly := MvPolynomial (Fin 5) ℤ

def stride : Fin 5 → ℕ := ![1,15,165,3135,31350]
def widths : Fin 5 → ℕ := ![15,11,19,10,17]
def slot (d : Fin 5 →₀ ℕ) := ∑ i, stride i * d i

private theorem slot_injective {d f : Fin 5 →₀ ℕ}
    (hd : ∀ i, d i < widths i) (hf : ∀ i, f i < widths i)
    (heq : slot d = slot f) : d = f := by
  have hs : d 0 + 15*d 1 + 165*d 2 + 3135*d 3 + 31350*d 4 =
      f 0 + 15*f 1 + 165*f 2 + 3135*f 3 + 31350*f 4 := by
    simpa [slot,stride,Fin.sum_univ_succ,Nat.add_assoc] using heq
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
  have f0 := hf 0; have f1 := hf 1; have f2 := hf 2; have f3 := hf 3
  norm_num [widths] at d0 d1 d2 d3 f0 f1 f2 f3
  have e0 : d 0 = f 0 := by omega
  have e1 : d 1 = f 1 := by omega
  have e2 : d 2 = f 2 := by omega
  have e3 : d 3 = f 3 := by omega
  ext i
  fin_cases i <;> dsimp <;> omega

theorem eval_injective_on_box (p : Poly) (B : ℤ) (hB : 0 < B)
    (degrees : ∀ i, p.degreeOf i < widths i)
    (digits : ∀ d ∈ p.support, |p.coeff d| < B)
    (packed : MvPolynomial.eval (fun i => B^(stride i)) p = 0) : p = 0 := by
  classical
  have box (d) (hd : d ∈ p.support) (i) := (MvPolynomial.monomial_le_degreeOf i hd).trans_lt (degrees i)
  have hinj : Set.InjOn slot (p.support : Set (Fin 5 →₀ ℕ)) := by
    intro d hd f hf eq
    exact slot_injective (box d hd) (box f hf) eq
  have hpack : ∑ d ∈ p.support, p.coeff d*B^(slot d) = 0 := by
    simpa only [MvPolynomial.eval_eq',slot,Finset.prod_pow_eq_pow_sum,← pow_mul] using packed
  have hz := phase4a_packing_unique p.support slot p.coeff (fun _ => 0) hB hinj
    (by simpa using digits) (by simpa using hpack)
  ext d
  by_cases hd : d ∈ p.support
  · simpa using hz d hd
  · simpa using (MvPolynomial.notMem_support_iff.mp hd)

end Phase4AKronecker
end RefinedBMV.AllNCubic.Interior
