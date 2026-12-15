import BoxRawPacking

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

abbrev BoxOuter := Polynomial (Polynomial ℤ)

def boxColumnPoly {R : Type*} [Semiring R] (L : ℕ) (f : ℕ → Polynomial R) : Polynomial (Polynomial R) :=
  ∑ l ∈ range (L+1), C (f l)*X^l

theorem box_column_coeff {R : Type*} [Semiring R] (L : ℕ) (f : ℕ → Polynomial R) (l : ℕ) :
    (boxColumnPoly L f).coeff l = if l≤L then f l else 0 := by
  simp [boxColumnPoly,finsetSum_coeff,coeff_C_mul_X_pow,Nat.lt_succ_iff]

def boxPlaneInt (s : List BoxAtom) (kb lb k d l : ℕ) : Polynomial ℤ :=
  (s.map fun a => a.intPlane kb lb k d l).sum

def boxOuterInput (s : List BoxAtom) (kb lb d k : ℕ) : BoxOuter :=
  boxColumnPoly lb (boxPlaneInt s kb lb k d)

def boxLine {R : Type*} [Semiring R] (a b : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ range (k+1), a i * b (k-i)

def boxLineTriple {R : Type*} [Semiring R] (a h : ℕ → R) (k : ℕ) : R :=
  boxLine (boxLine a a) h k

theorem box_line_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a b : ℕ → R) (k : ℕ) :
    f (boxLine a b k) = boxLine (fun i => f (a i)) (fun i => f (b i)) k := by
  simp [boxLine]

theorem box_outer_line_coeff (a b : ℕ → BoxOuter) (k l : ℕ) :
    (boxLine a b k).coeff l =
      ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), (a i).coeff j * (b (k-i)).coeff (l-j) := by
  simp only [boxLine,finsetSum_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end
end RefinedBMV.AllNCubic.Interior
