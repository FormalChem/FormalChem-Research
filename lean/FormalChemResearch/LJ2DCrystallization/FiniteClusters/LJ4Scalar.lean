module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DSeparationAndWitness

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- A common denominator for the squared-distance endpoints and subdivision points.
def den : ℤ := 13349918974505688014968885663559700716266903264729079812169010048888873286129003437643513043353600000000
theorem den_pos : (0:ℝ) < den := by norm_num [den]

-- Twice the virial summand in lj2d_stationary_virial_zero, matching the archived dual.
def tau (q : ℝ) := 2 * (q⁻¹ ^ 6 - q⁻¹ ^ 3)
def Inside (a b : ℤ) (q : ℝ) := (a:ℝ) ≤ den * q ∧ (den:ℝ) * q ≤ b

structure Scalar where
  c : ℤ
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ

def Scalar.val (s : Scalar) (q : ℝ) : ℝ :=
  s.c + s.x*q + s.y*q^2 + s.u*ljPair q + s.v*tau q

-- Coefficients of x^(8-k) y^k after multiplying a scalar slack by q^6
-- and homogenizing at q = (a*x+b*y)/(d*(x+y)).
def Scalar.b0 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(1*a^0*b^0) + (-2*(s.u+s.v))*d^5*(1*a^3*b^0) + s.c*d^2*(1*a^6*b^0) + s.x*d^1*(1*a^7*b^0) + s.y*d^0*(1*a^8*b^0)

def Scalar.b1 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(8*a^0*b^0) + (-2*(s.u+s.v))*d^5*(5*a^3*b^0 + 3*a^2*b^1) + s.c*d^2*(2*a^6*b^0 + 6*a^5*b^1) + s.x*d^1*(1*a^7*b^0 + 7*a^6*b^1) + s.y*d^0*(8*a^7*b^1)

def Scalar.b2 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(28*a^0*b^0) + (-2*(s.u+s.v))*d^5*(10*a^3*b^0 + 15*a^2*b^1 + 3*a^1*b^2) + s.c*d^2*(1*a^6*b^0 + 12*a^5*b^1 + 15*a^4*b^2) + s.x*d^1*(7*a^6*b^1 + 21*a^5*b^2) + s.y*d^0*(28*a^6*b^2)

def Scalar.b3 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(56*a^0*b^0) + (-2*(s.u+s.v))*d^5*(10*a^3*b^0 + 30*a^2*b^1 + 15*a^1*b^2 + 1*a^0*b^3) + s.c*d^2*(6*a^5*b^1 + 30*a^4*b^2 + 20*a^3*b^3) + s.x*d^1*(21*a^5*b^2 + 35*a^4*b^3) + s.y*d^0*(56*a^5*b^3)

def Scalar.b4 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(70*a^0*b^0) + (-2*(s.u+s.v))*d^5*(5*a^3*b^0 + 30*a^2*b^1 + 30*a^1*b^2 + 5*a^0*b^3) + s.c*d^2*(15*a^4*b^2 + 40*a^3*b^3 + 15*a^2*b^4) + s.x*d^1*(35*a^4*b^3 + 35*a^3*b^4) + s.y*d^0*(70*a^4*b^4)

def Scalar.b5 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(56*a^0*b^0) + (-2*(s.u+s.v))*d^5*(1*a^3*b^0 + 15*a^2*b^1 + 30*a^1*b^2 + 10*a^0*b^3) + s.c*d^2*(20*a^3*b^3 + 30*a^2*b^4 + 6*a^1*b^5) + s.x*d^1*(35*a^3*b^4 + 21*a^2*b^5) + s.y*d^0*(56*a^3*b^5)

def Scalar.b6 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(28*a^0*b^0) + (-2*(s.u+s.v))*d^5*(3*a^2*b^1 + 15*a^1*b^2 + 10*a^0*b^3) + s.c*d^2*(15*a^2*b^4 + 12*a^1*b^5 + 1*a^0*b^6) + s.x*d^1*(21*a^2*b^5 + 7*a^1*b^6) + s.y*d^0*(28*a^2*b^6)

def Scalar.b7 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(8*a^0*b^0) + (-2*(s.u+s.v))*d^5*(3*a^1*b^2 + 5*a^0*b^3) + s.c*d^2*(6*a^1*b^5 + 2*a^0*b^6) + s.x*d^1*(7*a^1*b^6 + 1*a^0*b^7) + s.y*d^0*(8*a^1*b^7)

def Scalar.b8 (s : Scalar) (d a b : ℤ) : ℤ :=
  (s.u+2*s.v)*d^8*(1*a^0*b^0) + (-2*(s.u+s.v))*d^5*(1*a^0*b^3) + s.c*d^2*(1*a^0*b^6) + s.x*d^1*(1*a^0*b^7) + s.y*d^0*(1*a^0*b^8)

def Scalar.good (s : Scalar) (a b : ℤ) : Prop :=
  a < b ∧ 0 ≤ s.b0 den a b ∧ 0 ≤ s.b1 den a b ∧ 0 ≤ s.b2 den a b ∧ 0 ≤ s.b3 den a b ∧ 0 ≤ s.b4 den a b ∧ 0 ≤ s.b5 den a b ∧ 0 ≤ s.b6 den a b ∧ 0 ≤ s.b7 den a b ∧ 0 ≤ s.b8 den a b
instance (s : Scalar) (a b : ℤ) : Decidable (s.good a b) := by unfold Scalar.good; infer_instance

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Scalar_expansion (s : Scalar) (d a b : ℤ) (x y : ℝ) :
    (s.b0 d a b : ℝ)*x^8*y^0 +
    (s.b1 d a b : ℝ)*x^7*y^1 +
    (s.b2 d a b : ℝ)*x^6*y^2 +
    (s.b3 d a b : ℝ)*x^5*y^3 +
    (s.b4 d a b : ℝ)*x^4*y^4 +
    (s.b5 d a b : ℝ)*x^3*y^5 +
    (s.b6 d a b : ℝ)*x^2*y^6 +
    (s.b7 d a b : ℝ)*x^1*y^7 +
    (s.b8 d a b : ℝ)*x^0*y^8 =
    let r := (a:ℝ)*x+b*y
    let t := (d:ℝ)*(x+y)
    (s.u+2*(s.v:ℝ))*t^8 - 2*(s.u+(s.v:ℝ))*r^3*t^5 +
      s.c*r^6*t^2 + s.x*r^7*t + s.y*r^8 := by
  simp only [Scalar.b0, Scalar.b1, Scalar.b2, Scalar.b3, Scalar.b4, Scalar.b5, Scalar.b6, Scalar.b7, Scalar.b8]
  push_cast
  ring

theorem Scalar.sound {s : Scalar} {a b : ℤ} {q : ℝ} (h : s.good a b)
    (hq : 0 < q) (hi : Inside a b q) : 0 ≤ s.val q := by
  rcases h with ⟨hab,h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  let x := (b:ℝ)-den*q
  let y := (den:ℝ)*q-a
  have hx : 0 ≤ x := sub_nonneg.mpr hi.2
  have hy : 0 ≤ y := sub_nonneg.mpr hi.1
  have ht : 0 < (den:ℝ)*(x+y) := mul_pos den_pos (by
    dsimp [x,y]; linarith only [show (a:ℝ) < b by exact_mod_cast hab])
  have hr : (a:ℝ)*x+b*y = q*(den*(x+y)) := by dsimp [x,y]; ring
  have hh := _ljp_Conjectures_MorseAnd2DLJ_LJ4Scalar_expansion s den a b x y
  dsimp only at hh
  have hn : 0 ≤ (s.b0 den a b : ℝ)*x^8*y^0 +
      (s.b1 den a b : ℝ)*x^7*y^1 +
      (s.b2 den a b : ℝ)*x^6*y^2 +
      (s.b3 den a b : ℝ)*x^5*y^3 +
      (s.b4 den a b : ℝ)*x^4*y^4 +
      (s.b5 den a b : ℝ)*x^3*y^5 +
      (s.b6 den a b : ℝ)*x^2*y^6 +
      (s.b7 den a b : ℝ)*x^1*y^7 +
      (s.b8 den a b : ℝ)*x^0*y^8 := by positivity
  rw [hh, hr] at hn
  apply nonneg_of_mul_nonneg_left _ (show 0 < q^6*((den:ℝ)*(x+y))^8 by positivity)
  unfold val ljPair tau
  convert hn using 1
  field_simp
  ring

theorem split {a b : ℤ} (t : ℤ) {q : ℝ} (h : Inside a b q) :
    Inside a t q ∨ Inside t b q :=
  (le_total ((den:ℝ)*q) t).imp (fun l => ⟨h.1,l⟩) (fun r => ⟨r,h.2⟩)


end
end MorseAnd2DLJ.Pilot
