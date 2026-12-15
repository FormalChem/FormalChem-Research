import BivariateExpPoly

import InteriorForm

namespace RefinedBMV.AllNCubic.Interior.Phase4ASource

noncomputable section

set_option linter.unusedVariables false

set_option maxHeartbeats 0

set_option maxRecDepth 10000

def ua (X Y U V b q e : ℝ) : ℝ :=
  -2*X^3*Y^3*U*V
    - 2*X^3*Y^3*U*V*b
    - 2*X^3*Y^3*U*V*b*e
    - 2*X^3*Y^3*U^2*V*q
    - 2*X^3*Y^3*U^2*V*q*e
    - X^2*Y^2*b^2
    - 3*X^2*Y^2*b^2*e
    - 2*X^2*Y^2*b^2*e^2
    - 2*X^2*Y^2*U*b*q
    - 6*X^2*Y^2*U*b*q*e
    - 4*X^2*Y^2*U*b*q*e^2
    - X^2*Y^2*U^2*q^2
    - 3*X^2*Y^2*U^2*q^2*e
    - 2*X^2*Y^2*U^2*q^2*e^2
    + 2

def ub (X Y U V b q e : ℝ) : ℝ :=
  -2*X^3*U
    - 2*X^3*U*b
    - 2*X^3*U*b*e
    - X^2*b^2
    - 3*X^2*b^2*e
    - 2*X^2*b^2*e^2
    + 2

def dua (X Y U V b q e : ℝ) : ℝ :=
  2*X^3*Y^3*U*V
    + 2*X^3*Y^3*U*V*e
    + 2*X^3*Y^3*U*V*b
    + 4*X^3*Y^3*U*V*b*e
    + 2*X^3*Y^3*U*V*b*e^2
    + 2*X^3*Y^3*U^2*V*q
    + 4*X^3*Y^3*U^2*V*q*e
    + 2*X^3*Y^3*U^2*V*q*e^2
    - 2*X^3*Y^3*U^2*V^2
    - 2*X^3*Y^3*U^2*V^2*e
    + (2/3)*X^2*Y^2*b^2
    + 2*X^2*Y^2*b^2*e
    + (4/3)*X^2*Y^2*b^2*e^2
    + (4/3)*X^2*Y^2*U*b*q
    + 4*X^2*Y^2*U*b*q*e
    + (8/3)*X^2*Y^2*U*b*q*e^2
    - 2*X^2*Y^2*U*V*b
    - 6*X^2*Y^2*U*V*b*e
    - 4*X^2*Y^2*U*V*b*e^2
    + (2/3)*X^2*Y^2*U^2*q^2
    + 2*X^2*Y^2*U^2*q^2*e
    + (4/3)*X^2*Y^2*U^2*q^2*e^2
    - 2*X^2*Y^2*U^2*V*q
    - 6*X^2*Y^2*U^2*V*q*e
    - 4*X^2*Y^2*U^2*V*q*e^2

def dub (X Y U V b q e : ℝ) : ℝ :=
  2*X^3*U
    + 2*X^3*U*e
    + 2*X^3*U*b
    + 4*X^3*U*b*e
    + 2*X^3*U*b*e^2
    - 2*X^3*U^2
    - 2*X^3*U^2*e
    + (2/3)*X^2*b^2
    + 2*X^2*b^2*e
    + (4/3)*X^2*b^2*e^2
    - 2*X^2*U*b
    - 6*X^2*U*b*e
    - 4*X^2*U*b*e^2

def ddub (X Y U V b q e : ℝ) : ℝ :=
  -2*X^3*U
    - 4*X^3*U*e
    - 2*X^3*U*e^2
    - 2*X^3*U*b
    - 6*X^3*U*b*e
    - 6*X^3*U*b*e^2
    - 2*X^3*U*b*e^3
    + 4*X^3*U^2
    + 10*X^3*U^2*e
    + 6*X^3*U^2*e^2
    - (4/9)*X^2*b^2
    - (4/3)*X^2*b^2*e
    - (8/9)*X^2*b^2*e^2
    + (8/3)*X^2*U*b
    + 10*X^2*U*b*e
    + (34/3)*X^2*U*b*e^2
    + 4*X^2*U*b*e^3
    - 2*X^2*U^2
    - 6*X^2*U^2*e
    - 4*X^2*U^2*e^2

def z4 (X Y U V b q e : ℝ) : ℝ :=
  -18*X^3*Y^3*U*V^2*b^4*q
    - 72*X^3*Y^3*U*V^2*b^4*q*e
    - 72*X^3*Y^3*U*V^2*b^4*q*e^2
    - 36*X^3*Y^3*U*V^3*b^4
    - 72*X^3*Y^3*U*V^3*b^4*e
    - 18*X^3*Y^3*U^2*V^2*b^3*q^2
    - 72*X^3*Y^3*U^2*V^2*b^3*q^2*e
    - 72*X^3*Y^3*U^2*V^2*b^3*q^2*e^2
    - 72*X^3*Y^3*U^2*V^3*b^3*q
    - 144*X^3*Y^3*U^2*V^3*b^3*q*e
    - 72*X^3*Y^3*U^2*V^4*b^3
    - 18*X^3*U*b^4*q
    - 72*X^3*U*b^4*q*e
    - 72*X^3*U*b^4*q*e^2
    + 36*X^3*U*V*b^4
    + 72*X^3*U*V*b^4*e
    - 72*X^3*U^2*b^3*q
    - 216*X^3*U^2*b^3*q*e
    - 36*X^3*U^2*b^3*q^2
    - 144*X^3*U^2*b^3*q^2*e
    - 144*X^3*U^2*b^3*q^2*e^2
    + 72*X^3*U^2*V*b^3
    + 72*X^3*U^2*V*b^3*q
    + 144*X^3*U^2*V*b^3*q*e
    - 144*X^3*U^3*b^2*q
    - 144*X^3*U^3*b^2*q^2
    - 432*X^3*U^3*b^2*q^2*e
    - 18*X^3*U^3*b^2*q^3
    - 72*X^3*U^3*b^2*q^3*e
    - 72*X^3*U^3*b^2*q^3*e^2
    + 144*X^3*U^3*V*b^2*q
    + 36*X^3*U^3*V*b^2*q^2
    + 72*X^3*U^3*V*b^2*q^2*e
    - 288*X^3*U^4*b*q^2
    - 72*X^3*U^4*b*q^3
    - 216*X^3*U^4*b*q^3*e
    + 72*X^3*U^4*V*b*q^2
    - 144*X^3*U^5*q^3
    + X^2*Y*b^5*q^2
    + 3*X^2*Y*b^5*q^2*e
    + 2*X^2*Y*b^5*q^2*e^2
    + 2*X^2*Y*U*b^4*q^3
    + 6*X^2*Y*U*b^4*q^3*e
    + 4*X^2*Y*U*b^4*q^3*e^2
    + X^2*Y*U^2*b^3*q^4
    + 3*X^2*Y*U^2*b^3*q^4*e
    + 2*X^2*Y*U^2*b^3*q^4*e^2
    + 18*b^3*q^2
    - 72*U*b^2*q^2
    + 72*U*b^2*q^2*e
    + 18*U*b^2*q^3
    - 36*U*V*b^2*q^2
    + 144*U^2*b*q^2
    - 72*U^2*b*q^3
    + 72*U^2*b*q^3*e
    + 72*U^2*V*b*q^2
    + 144*U^3*q^3

end

end RefinedBMV.AllNCubic.Interior.Phase4ASource
