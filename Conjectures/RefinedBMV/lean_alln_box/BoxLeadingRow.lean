import BoxOuter

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_line_below {R : Type*} [Semiring R] {a b : ℕ → R} {m n : ℕ}
    (ha : ∀ i < m, a i = 0) (hb : ∀ i < n, b i = 0) (k : ℕ) (hk : k<m+n) :
    boxLine a b k = 0 := by
  apply sum_eq_zero; intro i hi
  by_cases h : i<m
  · simp [ha i h]
  · have hik := mem_range.mp hi
    simp [hb (k-i) (by omega)]

theorem box_line_first {R : Type*} [Semiring R] {a b : ℕ → R} {m n : ℕ}
    (ha : ∀ i < m, a i = 0) (hb : ∀ i < n, b i = 0) :
    boxLine a b (m+n) = a m * b n := by
  rw [boxLine,sum_eq_single m]
  · simp
  · intro j hj h
    by_cases h' : j<m
    · simp [ha j h']
    · have hk := mem_range.mp hj
      simp [hb (m+n-j) (by omega)]
  · simp

theorem box_triple_first {R : Type*} [Semiring R] {a h : ℕ → R} {m n : ℕ}
    (ha : ∀ i < m, a i = 0) (hh : ∀ i < n, h i = 0) :
    boxLineTriple a h (m+m+n) = a m*a m*h n := by
  rw [boxLineTriple,box_line_first (box_line_below ha ha) hh,box_line_first ha ha]

end RefinedBMV.AllNCubic.Interior
