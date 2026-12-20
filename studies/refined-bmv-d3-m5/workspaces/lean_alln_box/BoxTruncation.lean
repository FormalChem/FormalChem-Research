import BoxPerturbation

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

def boxPrefix (d : ℕ) (f : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ range (d+1), C (f i)*X^i

theorem box_prefix_coeff (d : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    (boxPrefix d f).coeff j = if j ≤ d then f j else 0 := by
  simp [boxPrefix,finsetSum_coeff,coeff_C_mul_X_pow,Nat.lt_succ_iff]

def BoxAgrees (d : ℕ) (a b : Polynomial ℚ) := ∀ j ≤ d, a.coeff j = b.coeff j

theorem box_agrees_mul {d : ℕ} {a b p q : Polynomial ℚ} (ha : BoxAgrees d a p)
    (hb : BoxAgrees d b q) : BoxAgrees d (a*b) (p*q) := by
  intro j hj
  simp only [coeff_mul]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  have H := mem_antidiagonal.mp huv
  rw [ha u (by dsimp at H; omega),hb v (by dsimp at H; omega)]

theorem box_agrees_sum {ι : Type*} (s : Finset ι) {d : ℕ} {p q : ι → Polynomial ℚ}
    (h : ∀ i ∈ s, BoxAgrees d (p i) (q i)) : BoxAgrees d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro j hj
  simp only [finsetSum_coeff]
  exact sum_congr rfl (fun i hi => h i hi j hj)

theorem box_agrees_cauchy {a b p q : BoxPolyPlane} {d : ℕ}
    (ha : ∀ i j, BoxAgrees d (a i j) (p i j)) (hb : ∀ i j, BoxAgrees d (b i j) (q i j)) (k l : ℕ) :
    BoxAgrees d (boxPolyCauchy a b k l) (boxPolyCauchy p q k l) :=
  box_agrees_sum _ (fun i _ => box_agrees_sum _ (fun j _ => box_agrees_mul (ha i j) (hb _ _)))

theorem box_rounded_input (p : Polynomial ℚ) (r : ℕ → ℤ) (d : ℕ) (δ : ℚ)
    (hdr : ∀ j ≤ d, |p.coeff j-(r j:ℚ)| ≤ δ) :
    let low := boxPrefix d (fun j => |(r j:ℚ)|)
    let high := boxPrefix d (fun j => |(r j:ℚ)|+δ)
    BoxMajorizes low (boxPrefix d (fun j => (r j:ℚ))) ∧
      BoxMajorizes (high-low) (boxPrefix d p.coeff - boxPrefix d (fun j => (r j:ℚ))) := by
  constructor <;> intro j <;> by_cases hj : j ≤ d <;>
    simp [coeff_sub,box_prefix_coeff,hj, *]

def BoxUnder (a m : Polynomial ℚ) := ∀ j, 0 ≤ a.coeff j ∧ a.coeff j ≤ m.coeff j

theorem box_under_mul {a b m n : Polynomial ℚ} (ha : BoxUnder a m) (hb : BoxUnder b n) :
    BoxUnder (a*b) (m*n) := by
  intro j
  simp only [coeff_mul]
  exact ⟨sum_nonneg (fun i _ => mul_nonneg (ha _).1 (hb _).1),
    sum_le_sum (fun i _ => mul_le_mul (ha _).2 (hb _).2 (hb _).1 ((ha _).1.trans (ha _).2))⟩

theorem box_under_sum {ι : Type*} (s : Finset ι) {a m : ι → Polynomial ℚ}
    (h : ∀ i ∈ s, BoxUnder (a i) (m i)) : BoxUnder (∑ i ∈ s, a i) (∑ i ∈ s, m i) := by
  intro j
  simp only [finsetSum_coeff]
  exact ⟨sum_nonneg (fun i hi => (h i hi j).1),sum_le_sum (fun i hi => (h i hi j).2)⟩

theorem box_under_cauchy {a b m n : BoxPolyPlane} (ha : ∀ i j, BoxUnder (a i j) (m i j))
    (hb : ∀ i j, BoxUnder (b i j) (n i j)) (k l : ℕ) :
    BoxUnder (boxPolyCauchy a b k l) (boxPolyCauchy m n k l) :=
  box_under_sum _ (fun i _ => box_under_sum _ (fun j _ => box_under_mul (ha i j) (hb _ _)))

theorem box_prefix_under (m : Polynomial ℚ) (hm : ∀ j, 0 ≤ m.coeff j) (r : ℕ → ℤ) (d : ℕ)
    (hr : ∀ j ≤ d, 0 ≤ r j ∧ (r j:ℚ) ≤ m.coeff j) :
    BoxUnder (boxPrefix d (fun j => (r j:ℚ))) m := by
  intro j
  by_cases h : j ≤ d
  · simp only [box_prefix_coeff,h,if_true]
    exact ⟨by exact_mod_cast (hr j h).1,(hr j h).2⟩
  · simp [box_prefix_coeff,h,hm]

end
end RefinedBMV.AllNCubic.Interior
