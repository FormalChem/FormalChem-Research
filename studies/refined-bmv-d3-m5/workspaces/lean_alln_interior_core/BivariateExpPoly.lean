import ExponentialPolynomial
import MomentDominance

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

structure Axis where
  rate : ℤ
  step : ℕ
  degree : ℕ
  deriving DecidableEq

def Axis.base (a : Axis) (shift : ℕ) : ℝ := shift + (a.rate : ℝ) / 3

def Axis.moment (a : Axis) (shift k : ℕ) (e : ℝ) : ℝ :=
  gapMoment k a.degree (a.base shift) e a.step

structure Term where
  beta : Axis
  gap : Axis
  weight : ℝ → ℝ

def Term.value (t : Term) (e β q : ℝ) : ℝ :=
  t.weight e * gapL e β ^ t.beta.degree * gapL e q ^ t.gap.degree *
    Real.exp (((t.beta.rate:ℝ)/3 - e*t.beta.step)*β + ((t.gap.rate:ℝ)/3 - e*t.gap.step)*q)

def Term.moment (t : Term) (A B K L : ℕ) (e : ℝ) : ℝ :=
  t.weight e * t.beta.moment A K e * t.gap.moment B L e

def coeff {ι : Type*} (s : Finset ι) (t : ι → Term) (A B K L : ℕ) (e : ℝ) :=
  ∑ i ∈ s, (t i).moment A B K L e

theorem chart_add {e : ℝ} (he : 0 < e) (β q : ℝ) :
    gapL e (β+q) = gapL e β + Real.exp (-e*β)*gapL e q := gapL_add he.ne' β q

theorem chart_inverse {e q : ℝ} (he : 0 < e) (hq : 0 < q) :
    1 / gapL e q = e + Real.exp (-e*q) / gapL e q := by
  field_simp [(gapL_pos he hq).ne']
  simp [gapL, he.ne']

private theorem low_diff {k d : ℕ} (hlt : k < d) (C e u : ℝ) :
    finiteDiff d (fun x => (C-e*x)^k) u = 0 := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    rw [finiteDiff]
    rcases (show k ≤ d by omega).eq_or_lt with rfl | h
    · have h (x : ℝ) := finiteDiff_moment k 0 C e x
      simp only [zero_add,pow_zero,cubeMean_const,mul_one] at h
      rw [h,h,sub_self]
    · rw [ih h,ih h,sub_self]

private theorem diff_eq_moment (k d : ℕ) (C e u : ℝ) :
    finiteDiff d (fun x => (C-e*x)^k) u = e^d * gapMoment k d C e u := by
  by_cases hd : d ≤ k
  · have h := finiteDiff_moment d (k-d) C e u
    rw [Nat.sub_add_cancel hd] at h
    rw [h,gapMoment]; ring
  · simp [low_diff (by omega : k < d), gapMoment,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < d)]

private theorem diff_series (d : ℕ) (C e u w : ℝ) :
    HasSum (fun k : ℕ => finiteDiff d (fun x => (C-e*x)^k) u / k.factorial * w^k)
      (Real.exp ((C-e*u)*w) * (1-Real.exp (-e*w))^d) := by
  induction d generalizing u with
  | zero =>
    have h : HasSum (fun k : ℕ => ((C-e*u)*w)^k / k.factorial) (Real.exp ((C-e*u)*w)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    simpa [finiteDiff,mul_pow,div_eq_mul_inv,mul_right_comm] using h
  | succ d ih =>
    convert (ih u).sub (ih (u+1)) using 1
    · funext k; dsimp [finiteDiff]; ring
    · rw [show (C-e*(u+1))*w = (C-e*u)*w + (-e*w) by ring,Real.exp_add,pow_succ]; ring

theorem axis_series (kGap : ℕ) (C u w : ℝ) {e : ℝ} (he : 0 < e) :
    HasSum (fun k : ℕ => gapMoment k kGap C e u / k.factorial * w^k)
      (Real.exp ((C-e*u)*w) * gapL e w^kGap) := by
  convert (diff_series kGap C e u w).mul_right (e^kGap)⁻¹ using 1
  · funext k; rw [diff_eq_moment]; field_simp [he.ne']
  · simp [gapL,mul_pow,div_eq_mul_inv,mul_assoc,inv_pow]

def termOfSeries (a : ℕ → ℕ → ℝ) (β q : ℝ) (p : ℕ × ℕ) :=
  a p.1 p.2 / ((p.1.factorial:ℝ) * p.2.factorial) * β^p.1 * q^p.2

private theorem mul_series {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (x * y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Entire expansion with arbitrary real rates, offsets, and scalar weights.
The integral coefficients already include both falling factorials. -/
theorem separated_hasSum {ι : Type*} (s : Finset ι) (c a b u v : ι → ℝ)
    (y z : ι → ℕ) (A B β q : ℝ) {e : ℝ} (he : 0 < e) :
    HasSum (termOfSeries (fun K L => ∑ i ∈ s,
      c i*gapMoment K (y i) (A+a i) e (u i)*gapMoment L (z i) (B+b i) e (v i)) β q)
      (Real.exp (A*β+B*q)*∑ i ∈ s, c i*gapL e β^y i*gapL e q^z i*
        Real.exp ((a i-e*u i)*β+(b i-e*v i)*q)) := by
  have H (i : ι) :=
    let h := axis_series (y i) (A+a i) (u i) β he
    let g := axis_series (z i) (B+b i) (v i) q he
    (mul_series h g).mul_left (c i)
  convert hasSum_sum (s := s) (fun i _ => H i) using 1
  · funext p
    simp only [termOfSeries,Finset.sum_div,Finset.sum_mul]
    apply sum_congr rfl; intro i _; ring
  · rw [mul_sum]
    apply sum_congr rfl; intro i _
    simp only [add_sub_assoc,add_mul,Real.exp_add]
    ring

theorem entire_hasSum {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ)
    {e : ℝ} (he : 0 < e) (β q : ℝ) :
    HasSum (termOfSeries (fun K L => coeff s t A B K L e) β q)
      (Real.exp (A*β+B*q) * ∑ i ∈ s, (t i).value e β q) :=
  separated_hasSum s (fun i => (t i).weight e) (fun i => ((t i).beta.rate:ℝ)/3)
    (fun i => ((t i).gap.rate:ℝ)/3) (fun i => (t i).beta.step) (fun i => (t i).gap.step)
    (fun i => (t i).beta.degree) (fun i => (t i).gap.degree) A B β q he

theorem entire_tsum {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ)
    {e : ℝ} (he : 0 < e) (β q : ℝ) :
    let f := termOfSeries (fun K L => coeff s t A B K L e) β q
    Summable (fun p => |f p|) ∧
      Real.exp (A*β+B*q) * (∑ i ∈ s, (t i).value e β q) = ∑' K, ∑' L, f (K,L) := by
  have h := entire_hasSum s t A B he β q
  exact ⟨h.summable.abs,h.tsum_eq.symm.trans h.summable.tsum_prod⟩

theorem entire_nonneg {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ)
    {e β q : ℝ} (he : 0 < e) (hb : 0 ≤ β) (hq : 0 ≤ q)
    (h : ∀ K L, 0 ≤ coeff s t A B K L e) : 0 ≤ ∑ i ∈ s, (t i).value e β q := by
  apply nonneg_of_mul_nonneg_right (a := Real.exp (A*β+B*q)) _ (Real.exp_pos _)
  rw [← (entire_hasSum s t A B he β q).tsum_eq]
  exact tsum_nonneg fun p => mul_nonneg (mul_nonneg (div_nonneg (h _ _) (by positivity))
    (pow_nonneg hb _)) (pow_nonneg hq _)

theorem entire_pos {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ)
    {e β q : ℝ} (he : 0 < e) (hb : 0 < β) (hq : 0 < q)
    (h : ∀ K L, 0 ≤ coeff s t A B K L e) (hp : ∃ K L, 0 < coeff s t A B K L e) :
    0 < ∑ i ∈ s, (t i).value e β q := by
  apply taylor_pos_two (a := fun K L => coeff s t A B K L e / ((K.factorial:ℝ)*L.factorial)) (A := (A:ℝ)) (B := (B:ℝ)) hb hq (entire_hasSum s t A B he β q)
  · intro K L; exact div_nonneg (h K L) (by positivity)
  · obtain ⟨K,L,hkl⟩ := hp
    exact ⟨K,L,div_pos hkl (by positivity)⟩

end
end RefinedBMV.AllNCubic.Interior
