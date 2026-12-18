import Conjectures.CoupledCluster.CCN2ContinuousBranchActions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix
open CCN2ActiveBridge (step)

def pack2 {n} (r : ℤ) (M : ZMat n n) := packRow (r^n) fun i => packRow r (M i)
def dotZ (x y : Idx → ℤ) := sumZ fun j => x j * y j

def lin (x : Idx → ℤ) (i k : Idx) := Row.eval (linear i k) x
def src (x : Key → ℤ) (i : Idx) := Row.eval (source i) x
def link (x : Key → ℤ) (i q : Idx) := Row.eval (connect i q) x

def jump (j k : Idx) (v : Idx → ℤ) : ℤ :=
  match step j k with
  | none => 0
  | some (s,q) => s * v q

def pick (x : Idx → ℤ) (a : Key) := x (idx a)
def powers {n : ℕ} (r : ℤ) (i : Fin n) := r^i.val

def jumps {n} (f : Fin n → Option (ℤ × Idx)) :=
  Fin.foldr n (fun j (l : List (Fin n × ℤ × Idx)) =>
    match f j with
    | none => l
    | some sq => (j,sq) :: l) []

def actSum (k : Idx) (c v : Idx → ℤ) :=
  (jumps fun j => step j k).foldr (fun p z => p.2.1 * (c p.1 * v p.2.2) + z) 0

def support (q : Idx) := Fin.foldr 51 (fun i (l : List Idx) =>
  if (connect i q).isEmpty then l else i::l) []

def contract (q : Idx) (x : Key → ℤ) (v : Idx → ℤ) :=
  (columns q).foldr (fun p z => Row.eval p.2 x * v p.1 + z) 0

def fastAct (i k : Idx) (x : Key → ℤ) (c : Idx → ℤ) :=
  (actions i k).foldr (fun p z => p.2.1 * (c p.1 * Row.eval p.2.2 x) + z) 0

namespace Cert

def jac (d : Cert) (x : Idx → ℤ) (i k : Idx) : ℤ :=
  C * lin x i k +
  fastAct i k (pick x) d.c -
  d.c i * src (pick x) k - if i = k then dotZ d.c (src (pick x)) else 0

def value (d : Cert) (x : Idx → ℤ) (i : Idx) : ℤ :=
  2*C^2*src (pick x) i + dotZ (fun k => C*lin x i k + d.jac x i k) d.c

def big (d : Cert) (i k : Idx) := d.jac (powers (Rj^51)) i k
def small (d : Cert) (i k : Idx) := d.jac (powers Rj) i k

def jacPart (d : Cert) (u : Fin 6) :=
  sumZ fun k : Idx => if k.val / 9 = u.val then
    sumZ fun i => d.big i k * dotZ (d.W i) (fun j => d.small j k)
  else 0

def jacGram (d : Cert) := sumZ d.jacPart

def jacTrace (d : Cert) :=
  sumZ fun i => dotZ (d.P i) (fun j => d.small j i)

def wLink (d : Cert) (x : Key → ℤ) (i q : Idx) :=
  contract q x (d.W i)

def wQuad (d : Cert) (x : Key → ℤ) (i j k : Idx) :=
  jump j k (d.wLink x i) - d.W i j * src x k - d.W i k * src x j

def quadGram (d : Cert) :=
  let x := powers (n := 15) (Rq^15)
  let y := powers (n := 15) Rq
  sumZ fun j => sumZ fun k =>
    jump j k (fun q => contract q x (fun i => d.wQuad y i j k)) -
    src x k * d.wQuad y j j k - src x j * d.wQuad y k j k

def Basic (d : Cert) : Prop :=
  (∀ i, |d.c i| ≤ C) ∧ (∀ i j, |d.P i j| ≤ 3000000) ∧
  (∀ a b, |d.G a b| ≤ 2^142) ∧ (∀ a b, |d.H a b| ≤ 2^78) ∧
  (∀ a, |d.tr a| ≤ 2^90) ∧ (∀ i a, |d.B i a| ≤ 2^118) ∧
  checkMul d.W d.Pᵀ d.P = true

instance (d : Cert) : Decidable d.Basic := by unfold Basic; infer_instance

def Projection (d : Cert) : Prop :=
  packRow Rj d.tr = d.jacTrace ∧
  ∀ i, packRow Rj (d.B i) = dotZ (d.P i) (d.value (powers Rj))

instance (d : Cert) : Decidable d.Projection := by unfold Projection; infer_instance

def Algebra (d : Cert) : Prop := d.Basic ∧ d.Projection ∧
  pack2 Rj d.G = d.jacGram ∧ pack2 Rq d.H = d.quadGram

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch

namespace W4_CoupledCluster.CCN2ContinuousBranch
theorem sum6 (f : Fin 6 → ℤ) : CCBeH2N2TensorCert.sumZ f =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) := rfl
end W4_CoupledCluster.CCN2ContinuousBranch
