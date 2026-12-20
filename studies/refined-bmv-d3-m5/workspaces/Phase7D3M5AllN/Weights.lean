import Mathlib.Basic.Real.Basic

namespace RefinedBMV.Phase7H
noncomputable section

structure Weights where
  w014 : ℝ
  w023 : ℝ
  w032 : ℝ
  w041 : ℝ
  w104 : ℝ
  w113 : ℝ
  w122 : ℝ
  w131 : ℝ
  w140 : ℝ
  w203 : ℝ
  w212 : ℝ
  w221 : ℝ
  w230 : ℝ
  w302 : ℝ
  w311 : ℝ
  w320 : ℝ
  w401 : ℝ
  w410 : ℝ

def Weights.Nonneg (w : Weights) : Prop :=
  0 ≤ w.w014 ∧
  0 ≤ w.w023 ∧
  0 ≤ w.w032 ∧
  0 ≤ w.w041 ∧
  0 ≤ w.w104 ∧
  0 ≤ w.w113 ∧
  0 ≤ w.w122 ∧
  0 ≤ w.w131 ∧
  0 ≤ w.w140 ∧
  0 ≤ w.w203 ∧
  0 ≤ w.w212 ∧
  0 ≤ w.w221 ∧
  0 ≤ w.w230 ∧
  0 ≤ w.w302 ∧
  0 ≤ w.w311 ∧
  0 ≤ w.w320 ∧
  0 ≤ w.w401 ∧
  0 ≤ w.w410

def orbitSum (w : Weights) (x y z a b c t : ℝ) : ℝ :=
  w.w014*(z^3*a) +
  w.w023*(z*a*(z*y+a)) +
  w.w032*(y*a*(y*z+a)) +
  w.w041*(y^3*a) +
  w.w104*(z^3*b) +
  w.w113*(2*z*(a*b+z*t)) +
  w.w122*(a*(y*b+z*c)+2*(y*z+a)*t) +
  w.w131*(2*y*(a*c+y*t)) +
  w.w140*(y^3*c) +
  w.w203*(z*b*(z*x+b)) +
  w.w212*(b*(x*a+z*c)+2*(x*z+b)*t) +
  w.w221*(c*(x*a+y*b)+2*(x*y+c)*t) +
  w.w230*(y*c*(y*x+c)) +
  w.w302*(x*b*(x*z+b)) +
  w.w311*(2*x*(b*c+x*t)) +
  w.w320*(x*c*(x*y+c)) +
  w.w401*(x^3*b) +
  w.w410*(x^3*c)

def Weights.scale (w : Weights) (x y z : ℝ) : Weights :=
  ⟨w.w014*y*z^4,
   w.w023*y^2*z^3,
   w.w032*y^3*z^2,
   w.w041*y^4*z,
   w.w104*x*z^4,
   w.w113*x*y*z^3,
   w.w122*x*y^2*z^2,
   w.w131*x*y^3*z,
   w.w140*x*y^4,
   w.w203*x^2*z^3,
   w.w212*x^2*y*z^2,
   w.w221*x^2*y^2*z,
   w.w230*x^2*y^3,
   w.w302*x^3*z^2,
   w.w311*x^3*y*z,
   w.w320*x^3*y^2,
   w.w401*x^4*z,
   w.w410*x^4*y⟩

def Weights.mul (w : Weights) (c : ℝ) : Weights :=
  ⟨c*w.w014,
   c*w.w023,
   c*w.w032,
   c*w.w041,
   c*w.w104,
   c*w.w113,
   c*w.w122,
   c*w.w131,
   c*w.w140,
   c*w.w203,
   c*w.w212,
   c*w.w221,
   c*w.w230,
   c*w.w302,
   c*w.w311,
   c*w.w320,
   c*w.w401,
   c*w.w410⟩

end
end RefinedBMV.Phase7H
