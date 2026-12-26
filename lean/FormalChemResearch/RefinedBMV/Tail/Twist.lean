module

public import FormalChemResearch.RefinedBMV.Tail.Closure

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Newton Clearing Real

/-- A separable factor in the three spectral gaps and the upper eigenvalue. -/
structure Twist where
  a : ℕ
  b : ℕ
  g : ℕ
  e : ℕ
  n : ℕ
  y : ℕ

def shift (t : Twist) (z : Block) : Block :=
  {z with a := z.a+t.a, b := z.b+t.b, g := z.g+t.g, h := z.h+t.e, k := z.k+t.e, y := z.y+t.y}

def weighted (f : Format) (xs ys : Axis) (t : Twist) (u : ℕ) :=
  times (power f (plus (atom f 51 0 0) (atom f 1 1 0)) t.n)
    (project f xs ys ((table u).map (shift t)))

def available (xs ys : Axis) (t : Twist) (u : ℕ) :=
  [014,023,032,041,104,113,122,131,140,203,212,221,230,302,311,320,401,410].contains u &&
  ((table u).map (shift t)).all (covers xs ys)

noncomputable section

def scalar (t : Twist) (N b c Y : ℝ) :=
  (b-1)^t.a * (b*(c-1))^t.b * (b*c-1)^t.g * (b*c)^t.e * N^t.n * Y^t.y

def adjusted (M : ℝ) (xs ys : Axis) (i j : ℕ) (t : Twist) (u : ℕ) :=
  (51+M)^t.n * weight M xs ys i j ((table u).map (shift t))

theorem shifted_term (t : Twist) (z : Block) (N b c X Y : ℝ) :
    N^t.n * term N b c X Y (shift t z) = scalar t N b c Y * term N b c X Y z := by
  simp only [term,shift,scalar,factor,pow_add,mul_pow]
  ring

theorem shifted_poly (t : Twist) (zs : List Block) (N b c X Y : ℝ) :
    N^t.n * polynomial N b c X Y (zs.map (shift t)) =
      scalar t N b c Y * polynomial N b c X Y zs := by
  induction zs with
  | nil => simp [polynomial]
  | cons z zs ih =>
    simp only [polynomial,List.map_cons,List.sum_cons,mul_add,shifted_term] at ih ⊢
    rw [ih]

theorem weighted_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (t : Twist) (u : ℕ) :
    Represents f (weighted f (xs.take i) (ys.take j) t u) M 0 (adjusted M xs ys i j t u) := by
  refine Represents.mul (Represents.pow ?_ _) (project_rep _ _ _ _ _ _ _)
  simpa using (atom_rep f M 0 51 0 0).add (atom_rep f M 0 1 1 0)

theorem weighted_sum (M x y : ℝ) (xs ys : Axis) (t : Twist) (a : ℕ)
    (ha : available xs ys t a = true) :
    plane M xs ys x y (fun i j => adjusted M xs ys i j t a) =
      scalar t (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*y)) *
      cleared (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*x)) (exp ((51+M)*y)) a := by
  simp only [available,Bool.and_eq_true] at ha
  simp only [adjusted]
  rw [plane_mul,weight_sum M xs ys x y _ ha.2,shifted_poly]
  have h := List.contains_iff_mem.mp ha.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  congr 1
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact identity014 _ _ _ _ _
  · exact identity023 _ _ _ _ _
  · exact identity032 _ _ _ _ _
  · exact identity041 _ _ _ _ _
  · exact identity104 _ _ _ _ _
  · exact identity113 _ _ _ _ _
  · exact identity122 _ _ _ _ _
  · exact identity131 _ _ _ _ _
  · exact identity140 _ _ _ _ _
  · exact identity203 _ _ _ _ _
  · exact identity212 _ _ _ _ _
  · exact identity221 _ _ _ _ _
  · exact identity230 _ _ _ _ _
  · exact identity302 _ _ _ _ _
  · exact identity311 _ _ _ _ _
  · exact identity320 _ _ _ _ _
  · exact identity401 _ _ _ _ _
  · exact identity410 _ _ _ _ _

end
end FormalChemResearch.RefinedBMV.Sweep
