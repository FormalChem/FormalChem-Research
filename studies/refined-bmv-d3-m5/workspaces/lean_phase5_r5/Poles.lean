import MixedKernel
import SourceIdentity

namespace RefinedBMV.Phase5R5
noncomputable section
open Phase5R3 Phase5R3.Mirror
set_option maxHeartbeats 1800000

def t3 (M : ℝ) := (M+2)*(M+3)*(M+4)
def leftNum (M a u : ℝ) := u^4*a^3-1-(M+4)*(a-1)
def rightNum (M a u : ℝ) := (M+4)*u^4*a^2*(a-1)-(u^4*a^3-1)
def pureLeft (M a u : ℝ) :=
  6*leftNum M a u-3*(M+4)*(M+3)*(a-1)^2 - t3 M*u*(a-1)^3
def pureCenter (M a u : ℝ) :=
  6*((M+4)*(a-1)*(u^4*a^2+1)-2*(u^4*a^3-1))-t3 M*u^2*(a-1)^3
def pureRight (M a u : ℝ) :=
  3*(M+4)*(M+3)*(a-1)^2*u^4*a-6*rightNum M a u-t3 M*u^3*(a-1)^3

def mixedLeft (M b X d Y : ℝ) :=
  6*(leftNum M (b*d) (X*Y)*(b-1)^2-leftNum M b X*(b*d-1)^2) -
    t3 M*X^2*Y*(b-1)^2*(b*d-1)^2*(d-1)*b
def mixedCenter (M b X d Y : ℝ) :=
  6*(X^4*b*leftNum M d Y*(b-1)^2-rightNum M b X*(d-1)^2) -
    t3 M*X^3*Y*(b-1)^2*(b*d-1)*(d-1)^2
def mixedRight (M b X d Y : ℝ) :=
  6*(X^4*b*rightNum M d Y*(b*d-1)^2-rightNum M (b*d) (X*Y)*(d-1)^2) -
    t3 M*X^3*Y^2*(b-1)*(b*d-1)^2*(d-1)^2

def normFactor (n : ℕ) (a : ℝ) := 6*((compositions n 4).card : ℝ)/a^n

theorem pair_poles (n : ℕ) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    let M := (n:ℝ)-1
    let b := x^4
    let C := normFactor n a
    (b-1)^3*(C*deltaKernel n 4 ![a,a,a,a*b]) = pureLeft M b (x^n) ∧
    (b-1)^3*(C*deltaKernel n 4 ![a,a,a*b,a*b]) = pureCenter M b (x^n) ∧
    (b-1)^3*(C*deltaKernel n 4 ![a,a*b,a*b,a*b]) = pureRight M b (x^n) := by
  have e (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) :
      (x^4-1)^3*(normFactor n a * deltaKernel n 4 (fun i => a*v i)) =
        edgeScale ((n:ℝ)-1) x * deltaKernel n 4 v := by
    rw [delta_scale n a ha.le v hv,normFactor,← mul_assoc (6*_/_),
      div_mul_cancel₀ _ (pow_ne_zero n ha.ne'),choose3,edgeScale]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := binary_forms n hx
  dsimp only
  rw [show (![a,a,a,a*x^4] : Fin 4 → ℝ) = fun i => a * ![1,1,1,x^4] i by
        funext i; fin_cases i <;> simp,
      show (![a,a,a*x^4,a*x^4] : Fin 4 → ℝ) = fun i => a * ![1,1,x^4,x^4] i by
        funext i; fin_cases i <;> simp,
      show (![a,a*x^4,a*x^4,a*x^4] : Fin 4 → ℝ) = fun i => a * ![1,x^4,x^4,x^4] i by
        funext i; fin_cases i <;> simp]
  rw [e _ (by intro i; fin_cases i <;> simp; positivity),
      e _ (by intro i; fin_cases i <;> simp <;> positivity),
      e _ (by intro i; fin_cases i <;> simp <;> positivity),h₁,h₂,h₃]
  unfold pureLeft pureCenter pureRight t3 leftNum rightNum firstForm middleForm lastForm edgeScale
  exact ⟨by ring,by ring,by ring⟩

theorem twice_scaled (n : ℕ) {b d : ℝ} (hb : 0 < b) :
    twiceLeft n b (b*d) = b^n*b*twiceLeft n 1 d ∧
    twiceRight n b (b*d) = b^n*b*twiceRight n 1 d := by
  unfold twiceLeft twiceRight
  rw [show b*d-b = b*(d-1) by ring]
  simp only [mul_pow, pow_add, one_pow, mul_div_assoc', div_mul_eq_div_div]
  constructor <;> field_simp

theorem twice_unit (n : ℕ) (x : ℝ) :
    twiceLeft n 1 (x^4) = leftNum ((n:ℝ)-1) (x^4) (x^n) / (x^4-1)^2 ∧
    twiceRight n 1 (x^4) = rightNum ((n:ℝ)-1) (x^4) (x^n) / (x^4-1)^2 := by
  unfold twiceLeft twiceRight leftNum rightNum
  simp only [one_pow,pow_add,pow_right_comm x 4 n]
  exact ⟨by ring,by ring⟩

end
end RefinedBMV.Phase5R5
