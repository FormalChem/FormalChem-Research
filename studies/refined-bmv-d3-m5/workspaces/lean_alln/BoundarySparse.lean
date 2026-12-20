import BoundaryUniformForm
import BoundarySparseData

set_option autoImplicit false
namespace RefinedBMV.AllNCubic

namespace SparseTerm

def monomial (k : Powers) (a u l e : ℝ) := a^k.rate*u^k.step*l^k.gap*e^k.eps
def atPoint (t : SparseTerm) (a u l e : ℝ) := (t.coeff:ℝ) * monomial t.pow a u l e

private theorem at_combine (x y : SparseTerm) (a u l e : ℝ) :
    (combine x y).atPoint a u l e = x.atPoint a u l e * y.atPoint a u l e := by
  simp [atPoint,monomial,combine,pow_add]
  ring

def total (xs : List SparseTerm) (a u l e : ℝ) := (xs.map (fun t => t.atPoint a u l e)).sum

private theorem mergeHead_total (t : SparseTerm) (xs : List SparseTerm) (a u l e : ℝ) :
    total (mergeHead t xs) a u l e = t.atPoint a u l e + total xs a u l e := by
  cases xs with
  | nil =>
    by_cases h : t.coeff = 0 <;> simp [mergeHead,total,atPoint,h]
  | cons h rest =>
    by_cases he : t.pow = h.pow
    · by_cases hc : t.coeff+h.coeff = 0
      · have hc' : (t.coeff:ℝ) + h.coeff = 0 := by exact_mod_cast hc
        simp [mergeHead,he,hc,total,atPoint]
        linear_combination -(monomial h.pow a u l e)*hc'
      · simp [mergeHead,he,hc,total,atPoint]; ring
    · by_cases hc : t.coeff = 0 <;> simp [mergeHead,he,hc,total,atPoint]

private theorem merge_perm (k : ℕ) (xs ys : List SparseTerm) : (merge k xs ys).Perm (xs++ys) := by
  induction k generalizing xs ys with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        rw [merge]; split
        · exact (ih _ _).cons _
        · exact List.perm_cons_append_cons y (ih _ _)

private theorem sort_perm (k : ℕ) (xs : List SparseTerm) : (sort k xs).Perm xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [sort]
    split
    · rfl
    · apply (merge_perm ..).trans
      simpa only [List.take_append_drop] using (ih (xs.take (xs.length/2))).append (ih (xs.drop (xs.length/2)))

theorem total_canonical (xs : List SparseTerm) (a u l e : ℝ) :
    total (canonical xs) a u l e = total xs a u l e := by
  have h (ys : List SparseTerm) : total (ys.foldr mergeHead []) a u l e = total ys a u l e := by
    induction ys with
    | nil => rfl
    | cons t ys ih =>
      rw [List.foldr_cons,mergeHead_total,ih]
      rfl
  exact (h _).trans (((sort_perm (xs.length.log2+1) xs).map _).sum_eq)

/-- A linear functional of the exponent tuple, used for Taylor coefficients. -/
def score (xs : List SparseTerm) (f : Powers → ℝ) := (xs.map (fun t => (t.coeff:ℝ)*f t.pow)).sum

private theorem mergeHead_score (t : SparseTerm) (xs : List SparseTerm) (f : Powers → ℝ) :
    score (mergeHead t xs) f = (t.coeff:ℝ)*f t.pow + score xs f := by
  cases xs with
  | nil =>
    by_cases h : t.coeff = 0 <;> simp [mergeHead,score,h]
  | cons h rest =>
    by_cases he : t.pow = h.pow
    · by_cases hc : t.coeff+h.coeff = 0
      · have hc' : (t.coeff:ℝ) + h.coeff = 0 := by exact_mod_cast hc
        simp [mergeHead,he,hc,score]
        linear_combination -(f h.pow)*hc'
      · simp [mergeHead,he,hc,score]; ring
    · by_cases hc : t.coeff = 0 <;> simp [mergeHead,he,hc,score]

theorem score_canonical (xs : List SparseTerm) (f : Powers → ℝ) :
    score (canonical xs) f = score xs f := by
  have h (ys : List SparseTerm) : score (ys.foldr mergeHead []) f = score ys f := by
    induction ys with
    | nil => rfl
    | cons t ys ih => rw [List.foldr_cons,mergeHead_score,ih]; rfl
  exact (h _).trans (((sort_perm (xs.length.log2+1) xs).map _).sum_eq)

theorem score_scaled (c : ℤ) (xs : List SparseTerm) (f : Powers → ℝ) :
    score (xs.map (fun t => {t with coeff := c*t.coeff})) f = c*score xs f := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons,Int.cast_mul] at *
    rw [ih]; ring

theorem total_product (xs ys : List SparseTerm) (a u l e : ℝ) :
    total (product xs ys) a u l e = total xs a u l e * total ys a u l e := by
  rw [product,total_canonical]
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h (zs : List SparseTerm) : total (zs.map (combine x)) a u l e =
        atPoint x a u l e * total zs a u l e := by
      induction zs with
      | nil => simp [total]
      | cons z zs ih =>
        change atPoint (combine x z) a u l e + total (zs.map (combine x)) a u l e =
          x.atPoint a u l e * (z.atPoint a u l e + total zs a u l e)
        rw [at_combine,ih,mul_add]
    simp only [List.flatMap_cons]
    have hadd (u₁ u₂ : List SparseTerm) : total (u₁++u₂) a u l e = total u₁ a u l e + total u₂ a u l e := by
      simp [total]
    rw [hadd,h,ih]
    simp [total,add_mul]

theorem total_scaled (c : ℤ) (xs : List SparseTerm) (a u l e : ℝ) :
    total (scaled c xs) a u l e = c * total xs a u l e := by
  induction xs with
  | nil => simp [scaled,total]
  | cons x xs ih =>
    change atPoint {x with coeff := c*x.coeff} a u l e + total (scaled c xs) a u l e = _
    rw [ih]
    simp [atPoint,total,mul_add,mul_assoc]

theorem total_sum (xs ys : List SparseTerm) (a u l e : ℝ) :
    total (canonical (xs++ys)) a u l e = total xs a u l e + total ys a u l e := by
  rw [total_canonical]; simp [total]

end SparseTerm
end RefinedBMV.AllNCubic
