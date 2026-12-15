import Conjectures.CoupledCluster.CCRealSlaterCondonBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

abbrev Idx := Fin 51
abbrev Key := Fin 15
abbrev Patch := Fin 20
def C : ℤ := 1000000000
def S : ℤ := 1000000
def Rj : ℤ := 2^148
def Rq : ℤ := 2^84
def idx (a : Key) : Idx := Fin.natAdd 6 (n2QuadERIIndex a)

abbrev Row (n : ℕ) := List (Fin n × ℤ)

def Row.eval {n} (l : Row n) (x : Fin n → ℤ) :=
  l.foldr (fun p v => p.2 * x p.1 + v) 0

def Row.get {n} (l : Row n) (a : Fin n) :=
  l.foldr (fun p v => if p.1 = a then p.2 + v else v) 0

structure Cert where
  c : Idx → ℤ
  P : ZMat 51 51
  W : ZMat 51 51
  G : ZMat 51 51
  H : ZMat 15 15
  tr : Idx → ℤ
  B : ZMat 51 51

end W4_CoupledCluster.CCN2ContinuousBranch
