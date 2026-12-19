import Stage8Universal.Core.IntegerDefs

namespace Stage8Universal.Core

/-- Recombine the four signed products of the split Taylor and Bernstein factors. -/
def store (hi lo lh ll : Int) :=
  (hi + lo / 2^40 + (lh + ll / 2^40) / 2^32) / 2^43

def numerator (hi lo lh ll : Int) :=
  hi * 2^72 + lo * 2^32 + lh * 2^40 + ll

theorem store_error (hi lo lh ll : Int) :
    0 ≤ numerator hi lo lh ll - store hi lo lh ll * 2^115 ∧
    numerator hi lo lh ll - store hi lo lh ll * 2^115 < 2 * 2^115 := by
  unfold numerator store
  omega

def radialCoeff (c h a b prev : Int) :=
  (c*b + h*prev) / (gridScale:Int) - a

def angleCoeff (c h j k x prev y : Int) :=
  (4*(gridScale:Int)*h*j*y - 2*c*h*k*x - h*h*(k-1)*prev).tdiv
    ((4*(gridScale:Int)^2 + c^2)*(k+1))

def radialCharge (n h : Nat) (bn : Int) :=
  n+1 + (h * bn.natAbs + gridScale - 1) / gridScale

def angleCharge (j n residual : Nat) :=
  2*j + 2*n*(n+1) + (residual + 4*gridScale^2 - 1) / (4*gridScale^2)

end Stage8Universal.Core
