import Recipes
import MixedPoles
import SourceCode
namespace RefinedBMV.Phase5R5.Kronecker
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem transfer122_1_212 {M b X d Y C : ℝ} {W : W4}
    (a : PoleValues M b X d Y C W) :
    (formal formula122_1_212).eval ⟨M,b,X,d,Y⟩ =
      C^4 * (b-1)^7 * (b*d-1)^7 * (d-1)^7 * (q122 W*(b^2*(X^2*(b-1)*d)) + q212 W*(b^2*((X*Y)^2*(b*d-1)))) := by
  simp only [formal,formula122_1_212,Formula.eval,mon,Int.cast_ofNat,Int.cast_one,
    pow_zero,pow_one,one_mul,mul_one,← sub_eq_add_neg]
  change (X^2*(b-1)*d)*(
    (16)*(pureLeft M b X)*(mixedRight M b X d Y)*(pureRight M (b*d) (X*Y))*(X^4 * pureLeft M d Y)*(b-1)^3*(b*d-1)^2*(d-1)^2*b^2 +
    (8)*(pureLeft M b X)*(pureCenter M (b*d) (X*Y))*(X^4 * pureLeft M d Y)*(X^4 * pureRight M d Y)*(b-1)^4*(b*d-1)^4*(d-1)*b^2 +
    (8)*(pureLeft M (b*d) (X*Y))*(pureRight M b X)*(pureRight M (b*d) (X*Y))*(X^4 * pureCenter M d Y)*(b-1)^4*(b*d-1)*(d-1)^4*b^2 +
    (16)*(pureLeft M (b*d) (X*Y))*(pureRight M b X)*(mixedRight M b X d Y)*(X^4 * pureRight M d Y)*(b-1)^3*(b*d-1)^2*(d-1)^2*b^2 +
    (16)*(pureLeft M (b*d) (X*Y))*(mixedCenter M b X d Y)*(pureRight M (b*d) (X*Y))*(X^4 * pureLeft M d Y)*(b-1)^5*(d-1)^2*b^2 +
    (16)*(pureLeft M (b*d) (X*Y))*(mixedLeft M b X d Y)*(X^4 * pureLeft M d Y)*(X^4 * pureRight M d Y)*(b-1)^5*(b*d-1)^2*b +
    (-16)*(pureLeft M (b*d) (X*Y))*(mixedRight M b X d Y)*(mixedRight M b X d Y)*(X^4 * pureLeft M d Y)*(b-1)^5*b^2 +
    (-2)*(pureLeft M b X)*(pureCenter M (b*d) (X*Y))*(X^4 * pureCenter M d Y)*(X^4 * pureCenter M d Y)*(b-1)^4*(b*d-1)^4*(d-1)*b^2 +
    (-4)*(pureLeft M (b*d) (X*Y))*(mixedLeft M b X d Y)*(X^4 * pureCenter M d Y)*(X^4 * pureCenter M d Y)*(b-1)^5*(b*d-1)^2*b +
    (16)*(pureLeft M (b*d) (X*Y))*(mixedCenter M b X d Y)*(mixedRight M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)^4*(b*d-1)*b^2 +
    (-16)*(pureLeft M (b*d) (X*Y))*(mixedCenter M b X d Y)*(mixedCenter M b X d Y)*(X^4 * pureRight M d Y)*(b-1)^3*(b*d-1)^2*b^2 +
    (4)*(pureCenter M b X)*(pureCenter M (b*d) (X*Y))*(mixedRight M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)^3*(b*d-1)^2*(d-1)^2*b^2 +
    (-2)*(pureCenter M (b*d) (X*Y))*(pureCenter M (b*d) (X*Y))*(pureRight M b X)*(X^4 * pureCenter M d Y)*(b-1)^4*(b*d-1)*(d-1)^4*b^2 +
    (-4)*(pureCenter M (b*d) (X*Y))*(pureCenter M (b*d) (X*Y))*(mixedCenter M b X d Y)*(X^4 * pureLeft M d Y)*(b-1)^5*(d-1)^2*b^2 +
    (16)*(mixedLeft M b X d Y)*(pureCenter M (b*d) (X*Y))*(mixedRight M b X d Y)*(X^4 * pureLeft M d Y)*(b-1)^4*(d-1)*b +
    (-8)*(mixedLeft M b X d Y)*(pureCenter M (b*d) (X*Y))*(mixedCenter M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)^3*(b*d-1)*(d-1)*b +
    (-16)*(mixedLeft M b X d Y)*(mixedLeft M b X d Y)*(pureRight M (b*d) (X*Y))*(X^4 * pureLeft M d Y)*(b-1)^3*(d-1)^2) +
  ((X*Y)^2*(b*d-1))*(
    (8)*(pureLeft M b X)*(pureRight M b X)*(pureRight M (b*d) (X*Y))*(X^4 * pureCenter M d Y)*(b-1)*(b*d-1)^4*(d-1)^4*b^2 +
    (16)*(pureLeft M b X)*(pureRight M b X)*(mixedRight M b X d Y)*(X^4 * pureRight M d Y)*(b*d-1)^5*(d-1)^2*b^2 +
    (16)*(pureLeft M b X)*(mixedCenter M b X d Y)*(pureRight M (b*d) (X*Y))*(X^4 * pureLeft M d Y)*(b-1)^2*(b*d-1)^3*(d-1)^2*b^2 +
    (16)*(pureLeft M b X)*(mixedLeft M b X d Y)*(X^4 * pureLeft M d Y)*(X^4 * pureRight M d Y)*(b-1)^2*(b*d-1)^5*b +
    (16)*(pureLeft M (b*d) (X*Y))*(pureRight M b X)*(mixedCenter M b X d Y)*(X^4 * pureRight M d Y)*(b-1)^2*(b*d-1)^3*(d-1)^2*b^2 +
    (8)*(pureLeft M (b*d) (X*Y))*(pureCenter M b X)*(X^4 * pureLeft M d Y)*(X^4 * pureRight M d Y)*(b-1)^4*(b*d-1)^4*(d-1)*b^2 +
    (-16)*(pureLeft M b X)*(mixedRight M b X d Y)*(mixedRight M b X d Y)*(X^4 * pureLeft M d Y)*(b-1)^2*(b*d-1)^3*b^2 +
    (-4)*(pureLeft M b X)*(mixedLeft M b X d Y)*(X^4 * pureCenter M d Y)*(X^4 * pureCenter M d Y)*(b-1)^2*(b*d-1)^5*b +
    (-2)*(pureLeft M (b*d) (X*Y))*(pureCenter M b X)*(X^4 * pureCenter M d Y)*(X^4 * pureCenter M d Y)*(b-1)^4*(b*d-1)^4*(d-1)*b^2 +
    (16)*(pureLeft M b X)*(mixedCenter M b X d Y)*(mixedRight M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)*(b*d-1)^4*b^2 +
    (-16)*(pureLeft M b X)*(mixedCenter M b X d Y)*(mixedCenter M b X d Y)*(X^4 * pureRight M d Y)*(b*d-1)^5*b^2 +
    (-2)*(pureCenter M b X)*(pureCenter M b X)*(pureRight M (b*d) (X*Y))*(X^4 * pureCenter M d Y)*(b-1)*(b*d-1)^4*(d-1)^4*b^2 +
    (-4)*(pureCenter M b X)*(pureCenter M b X)*(mixedRight M b X d Y)*(X^4 * pureRight M d Y)*(b*d-1)^5*(d-1)^2*b^2 +
    (4)*(pureCenter M b X)*(pureCenter M (b*d) (X*Y))*(mixedCenter M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)^2*(b*d-1)^3*(d-1)^2*b^2 +
    (-8)*(pureCenter M b X)*(mixedLeft M b X d Y)*(mixedRight M b X d Y)*(X^4 * pureCenter M d Y)*(b-1)*(b*d-1)^3*(d-1)*b +
    (16)*(pureCenter M b X)*(mixedLeft M b X d Y)*(mixedCenter M b X d Y)*(X^4 * pureRight M d Y)*(b*d-1)^4*(d-1)*b +
    (-16)*(mixedLeft M b X d Y)*(mixedLeft M b X d Y)*(pureRight M b X)*(X^4 * pureRight M d Y)*(b*d-1)^3*(d-1)^2) = _
  rw [← a.w0001, ← a.w0002, ← a.w0011, ← a.w0012, ← a.w0022, ← a.w0111, ← a.w0112, ← a.w0122, ← a.w0222, ← a.w1112, ← a.w1122, ← a.w1222]
  generalize b-1 = p, b*d-1 = q, d-1 = r
  unfold q122 q212
  ring

end
end RefinedBMV.Phase5R5.Kronecker
