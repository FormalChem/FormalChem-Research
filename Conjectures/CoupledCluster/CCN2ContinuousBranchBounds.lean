import Conjectures.CoupledCluster.CCN2ContinuousBranchModel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

/- All integral enclosures use one denominator. The middle component contains
the correlated variations of the eight powers. The final component encloses
the independent MO approximation errors. -/
def D : ℤ := 2^72 * 10^12 * 308^7
def Jscale : ℤ := D*C*S
def Fscale : ℤ := D*2*C^2*S
def Qscale : ℤ := D*S

structure Enclosure where
  v : Idx → ℤ
  a : Idx → Fin 8 → ℤ
  err : Idx → ℤ

def Enclosure.rad (m : Enclosure) (j : Idx) :=
  (sumZ fun k => |m.a j k|) + m.err j

def Enclosure.qrad (m : Enclosure) (r : Key) :=
  |m.v (idx r)| + m.rad (idx r)

noncomputable def Enclosure.Holds (m : Enclosure) (x : Idx → ℝ) : Prop :=
  ∃ z : Fin 8 → ℝ, (∀ k, |z k| ≤ 1) ∧
    ∀ j, |((D:ℝ)*x j - m.v j) - ∑ k, (m.a j k:ℝ)*z k| ≤ m.err j

def quadratic {n} (G : ZMat n n) (x : Fin n → ℤ) :=
  sumZ fun a => sumZ fun b => G a b * x a * x b

def envelope {n} (G : ZMat n n) (x : Fin n → ℤ) :=
  quadratic (fun a b => |G a b|) x

namespace Cert

def defect (d : Cert) (m : Enclosure) :=
  51*Jscale^2 - 2*Jscale*(sumZ fun a => d.tr a * m.v a) + quadratic d.G m.v

def resBound (d : Cert) (m : Enclosure) (i : Idx) :=
  |sumZ fun j => d.B i j * m.v j| +
  (sumZ fun k => |sumZ fun j => d.B i j * m.a j k|) +
  sumZ fun j => |d.B i j| * m.err j

/-- The allowed loss 0.44 consists of 0.0001 at the nominal integrals
and 0.4399 for their variation. The Hessian includes both input orders. -/
def Bounds (d : Cert) (m : Enclosure) (b : ℤ) : Prop :=
  d.defect m * 10000^2 ≤ Jscale^2 ∧
  envelope d.G m.rad * 10000^2 ≤ (4399 * Jscale)^2 ∧
  envelope d.H m.qrad * 100^2 ≤ (1134 * Qscale)^2 ∧
  (sumZ fun i => (d.resBound m i)^2) * 10000000000^2 ≤ (56*b*Fscale)^2

instance (d : Cert) (m : Enclosure) (b : ℤ) : Decidable (d.Bounds m b) := by
  unfold Bounds
  infer_instance

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch
