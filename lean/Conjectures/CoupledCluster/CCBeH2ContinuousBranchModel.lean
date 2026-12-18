import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesData
import Conjectures.CoupledCluster.CCBeH2ActiveBridge

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCBeH2N2TensorCert
open CCBeH2N2TensorCert.Insertion CCBeH2RHFBranch.MO

/- A common expression for evaluation over the reals and over the packed
Taylor models. The indices of u concatenate hKeys and gKeys, in that order.
The indices of c follow the excited determinants in sd. -/
inductive Term where
  | zero
  | u (i : Fin 27)
  | c (i : Fin 6)
  | plus (x y : Term)
  | minus (x : Term)
  | times (x y : Term)

namespace Term

instance : Zero Term := ⟨zero⟩
instance : Add Term := ⟨plus⟩
instance : Neg Term := ⟨minus⟩
instance : Sub Term := ⟨fun a b => plus a (minus b)⟩
instance : Mul Term := ⟨times⟩

noncomputable def eval (v : Fin 27 → ℝ) (t : E 6) : Term → ℝ
  | zero => 0
  | u i => v i
  | c i => t i
  | plus a b => eval v t a + eval v t b
  | minus a => -eval v t a
  | times a b => eval v t a * eval v t b

def model (v : Fin 27 → TM) (t : Fin 6 → TM) : Term → TM
  | zero => .exact 0
  | u i => v i
  | c i => t i
  | plus a b => (model v t a).add (model v t b)
  | minus a => (model v t a).neg
  | times a b => (model v t a).mul (model v t b)

end Term

open Term (u c)

/- Unscaled symmetric derivatives at c, one column per sorted tuple.
slots lists all distinct ordered inputs and cols identifies their columns.
The diagonal contraction and all multiplicities are proved in Lean. -/
-- BEGIN JET
def jet : Fin 6 → Fin 34 → Term := ![
  ![u 1 + u 6 - u 11 + u 13 + u 13 - (u 0 - u 3 + u 5 + u 7 + u 7 - u 8 - u 10 - u 19 - u 19 + u 21) * c 0 + u 12 * c 1 + (u 1 - u 11 + u 13 + u 13 + u 14) * c 2 + u 17 * c 3 - u 11 * c 4 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 0 * c 0 - (u 6 - u 14) * c 0 * c 1 - u 12 * c 0 * c 2 - u 16 * c 0 * c 3 - u 21 * c 0 * c 4 - u 12 * c 0 * c 0 * c 1,
    - (u 0 - u 3 + u 5 + u 7 + u 7 - u 8 - u 10 - u 19 - u 19 + u 21) - (u 1 + u 1 + u 6 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13) * c 0 - (u 6 - u 14) * c 1 - u 12 * c 2 - u 16 * c 3 - u 21 * c 4 - (u 12 + u 12) * c 0 * c 1,
    u 12 - (u 6 - u 14) * c 0 - u 12 * c 0 * c 0,
    u 1 - u 11 + u 13 + u 13 + u 14 - u 12 * c 0,
    u 17 - u 16 * c 0,
    - u 11 - u 21 * c 0,
    0,
    - (u 1 + u 1 + u 6 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13) - (u 12 + u 12) * c 1,
    - (u 6 - u 14) - (u 12 + u 12) * c 0,
    - u 12,
    - u 16,
    - u 21,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    - (u 12 + u 12),
    0,
    0,
    0,
    0,
    0],
  ![u 1 + u 6 - u 11 + u 13 + u 13 + u 12 * c 0 - (u 0 - u 3 + u 5 + u 7 + u 7 - u 8 - u 10 - u 19 - u 19 + u 21) * c 1 + (u 1 - u 11 + u 13 + u 13 + u 14) * c 2 + u 17 * c 3 - u 11 * c 4 - (u 6 - u 14) * c 0 * c 1 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 1 * c 1 - u 12 * c 1 * c 2 - u 16 * c 1 * c 3 - u 21 * c 1 * c 4 - u 12 * c 0 * c 1 * c 1,
    u 12 - (u 6 - u 14) * c 1 - u 12 * c 1 * c 1,
    - (u 0 - u 3 + u 5 + u 7 + u 7 - u 8 - u 10 - u 19 - u 19 + u 21) - (u 6 - u 14) * c 0 - (u 1 + u 1 + u 6 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13) * c 1 - u 12 * c 2 - u 16 * c 3 - u 21 * c 4 - (u 12 + u 12) * c 0 * c 1,
    u 1 - u 11 + u 13 + u 13 + u 14 - u 12 * c 1,
    u 17 - u 16 * c 1,
    - u 11 - u 21 * c 1,
    0,
    0,
    - (u 6 - u 14) - (u 12 + u 12) * c 1,
    0,
    0,
    0,
    0,
    - (u 1 + u 1 + u 6 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13) - (u 12 + u 12) * c 0,
    - u 12,
    - u 16,
    - u 21,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    - (u 12 + u 12),
    0,
    0,
    0,
    0],
  ![u 12 - (u 6 - u 14) * c 0 - (u 6 - u 14) * c 1 - (u 0 + u 0 - u 3 - u 3 + u 5 + u 7 + u 7 + u 7 + u 7 - u 10 - u 10 - u 19 - u 19 - u 19 - u 19 + u 21 + u 21 - u 23) * c 2 + u 25 * c 3 + u 10 * c 4 - u 12 * c 0 * c 0 + (u 5 - u 8 - u 8 + u 23) * c 0 * c 1 - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 0 * c 2 - u 17 * c 0 * c 3 + u 11 * c 0 * c 4 - u 12 * c 1 * c 1 - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 1 * c 2 - u 17 * c 1 * c 3 + u 11 * c 1 * c 4 - u 12 * c 2 * c 2 - u 16 * c 2 * c 3 - u 21 * c 2 * c 4 + u 22 * c 3 * c 4 + (u 6 - u 14) * c 0 * c 0 * c 1 + (u 6 - u 14) * c 0 * c 1 * c 1 + u 16 * c 0 * c 1 * c 3 + u 21 * c 0 * c 1 * c 4 + u 12 * c 0 * c 0 * c 1 * c 1,
    - (u 6 - u 14) - (u 12 + u 12) * c 0 + (u 5 - u 8 - u 8 + u 23) * c 1 - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 2 - u 17 * c 3 + u 11 * c 4 + (u 6 + u 6 - u 14 - u 14) * c 0 * c 1 + (u 6 - u 14) * c 1 * c 1 + u 16 * c 1 * c 3 + u 21 * c 1 * c 4 + (u 12 + u 12) * c 0 * c 1 * c 1,
    - (u 6 - u 14) + (u 5 - u 8 - u 8 + u 23) * c 0 - (u 12 + u 12) * c 1 - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 2 - u 17 * c 3 + u 11 * c 4 + (u 6 - u 14) * c 0 * c 0 + (u 6 + u 6 - u 14 - u 14) * c 0 * c 1 + u 16 * c 0 * c 3 + u 21 * c 0 * c 4 + (u 12 + u 12) * c 0 * c 0 * c 1,
    - (u 0 + u 0 - u 3 - u 3 + u 5 + u 7 + u 7 + u 7 + u 7 - u 10 - u 10 - u 19 - u 19 - u 19 - u 19 + u 21 + u 21 - u 23) - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 0 - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14) * c 1 - (u 12 + u 12) * c 2 - u 16 * c 3 - u 21 * c 4,
    u 25 - u 17 * c 0 - u 17 * c 1 - u 16 * c 2 + u 22 * c 4 + u 16 * c 0 * c 1,
    u 10 + u 11 * c 0 + u 11 * c 1 - u 21 * c 2 + u 22 * c 3 + u 21 * c 0 * c 1,
    0,
    - (u 12 + u 12) + (u 6 + u 6 - u 14 - u 14) * c 1 + (u 12 + u 12) * c 1 * c 1,
    u 5 - u 8 - u 8 + u 23 + (u 6 + u 6 - u 14 - u 14) * c 0 + (u 6 + u 6 - u 14 - u 14) * c 1 + u 16 * c 3 + u 21 * c 4 + (u 12 + u 12 + u 12 + u 12) * c 0 * c 1,
    - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14),
    - u 17 + u 16 * c 1,
    u 11 + u 21 * c 1,
    0,
    - (u 12 + u 12) + (u 6 + u 6 - u 14 - u 14) * c 0 + (u 12 + u 12) * c 0 * c 0,
    - (u 1 + u 1 + u 6 - u 11 - u 11 + u 13 + u 13 + u 13 + u 13 + u 14),
    - u 17 + u 16 * c 0,
    u 11 + u 21 * c 0,
    0,
    - (u 12 + u 12),
    - u 16,
    - u 21,
    0,
    0,
    u 22,
    0,
    0,
    0,
    0,
    u 6 + u 6 - u 14 - u 14 + (u 12 + u 12 + u 12 + u 12) * c 1,
    u 6 + u 6 - u 14 - u 14 + (u 12 + u 12 + u 12 + u 12) * c 0,
    u 16,
    u 21,
    0,
    u 12 + u 12 + u 12 + u 12],
  ![u 16 + u 17 * c 0 + u 17 * c 1 + u 25 * c 2 - (u 0 + u 0 - u 4 - u 4 + u 5 + u 7 + u 7 + u 7 + u 7 - u 10 - u 10 - u 20 - u 20 - u 20 - u 20 + u 22 + u 22 - u 26) * c 3 + u 10 * c 5 + u 25 * c 0 * c 1 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 0 * c 3 + u 11 * c 0 * c 5 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 1 * c 3 + u 11 * c 1 * c 5 - u 12 * c 2 * c 3 + u 21 * c 2 * c 5 - u 16 * c 3 * c 3 - u 22 * c 3 * c 5 - u 12 * c 0 * c 1 * c 3 + u 21 * c 0 * c 1 * c 5,
    u 17 + u 25 * c 1 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 3 + u 11 * c 5 - u 12 * c 1 * c 3 + u 21 * c 1 * c 5,
    u 17 + u 25 * c 0 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 3 + u 11 * c 5 - u 12 * c 0 * c 3 + u 21 * c 0 * c 5,
    u 25 - u 12 * c 3 + u 21 * c 5,
    - (u 0 + u 0 - u 4 - u 4 + u 5 + u 7 + u 7 + u 7 + u 7 - u 10 - u 10 - u 20 - u 20 - u 20 - u 20 + u 22 + u 22 - u 26) - (u 1 + u 6 - u 11 + u 13 + u 13) * c 0 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 1 - u 12 * c 2 - (u 16 + u 16) * c 3 - u 22 * c 5 - u 12 * c 0 * c 1,
    0,
    u 10 + u 11 * c 0 + u 11 * c 1 + u 21 * c 2 - u 22 * c 3 + u 21 * c 0 * c 1,
    0,
    u 25 - u 12 * c 3 + u 21 * c 5,
    0,
    - (u 1 + u 6 - u 11 + u 13 + u 13) - u 12 * c 1,
    0,
    u 11 + u 21 * c 1,
    0,
    0,
    - (u 1 + u 6 - u 11 + u 13 + u 13) - u 12 * c 0,
    0,
    u 11 + u 21 * c 0,
    0,
    - u 12,
    0,
    u 21,
    - (u 16 + u 16),
    0,
    - u 22,
    0,
    0,
    0,
    0,
    0,
    - u 12,
    0,
    u 21,
    0],
  ![u 21 - u 11 * c 0 - u 11 * c 1 + u 10 * c 2 - (u 2 + u 2 - u 3 - u 3 + u 7 + u 7 + u 7 + u 7 - u 8 - u 8 - u 8 - u 8 - u 10 - u 10 + u 12 + u 12 + u 18 - u 23) * c 4 + u 25 * c 5 + u 10 * c 0 * c 1 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 0 * c 4 - u 17 * c 0 * c 5 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 1 * c 4 - u 17 * c 1 * c 5 - u 12 * c 2 * c 4 + u 16 * c 2 * c 5 - u 21 * c 4 * c 4 - u 22 * c 4 * c 5 - u 12 * c 0 * c 1 * c 4 + u 16 * c 0 * c 1 * c 5,
    - u 11 + u 10 * c 1 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 4 - u 17 * c 5 - u 12 * c 1 * c 4 + u 16 * c 1 * c 5,
    - u 11 + u 10 * c 0 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 4 - u 17 * c 5 - u 12 * c 0 * c 4 + u 16 * c 0 * c 5,
    u 10 - u 12 * c 4 + u 16 * c 5,
    0,
    - (u 2 + u 2 - u 3 - u 3 + u 7 + u 7 + u 7 + u 7 - u 8 - u 8 - u 8 - u 8 - u 10 - u 10 + u 12 + u 12 + u 18 - u 23) - (u 1 + u 6 - u 11 + u 13 + u 13) * c 0 - (u 1 + u 6 - u 11 + u 13 + u 13) * c 1 - u 12 * c 2 - (u 21 + u 21) * c 4 - u 22 * c 5 - u 12 * c 0 * c 1,
    u 25 - u 17 * c 0 - u 17 * c 1 + u 16 * c 2 - u 22 * c 4 + u 16 * c 0 * c 1,
    0,
    u 10 - u 12 * c 4 + u 16 * c 5,
    0,
    0,
    - (u 1 + u 6 - u 11 + u 13 + u 13) - u 12 * c 1,
    - u 17 + u 16 * c 1,
    0,
    0,
    0,
    - (u 1 + u 6 - u 11 + u 13 + u 13) - u 12 * c 0,
    - u 17 + u 16 * c 0,
    0,
    0,
    - u 12,
    u 16,
    0,
    0,
    0,
    - (u 21 + u 21),
    - u 22,
    0,
    0,
    0,
    0,
    - u 12,
    u 16,
    0],
  ![u 22 + u 10 * c 3 + u 25 * c 4 - (u 2 + u 2 - u 4 - u 4 + u 7 + u 7 + u 7 + u 7 - u 9 - u 9 - u 9 - u 9 - u 10 - u 10 + u 16 + u 16 + u 18 - u 26) * c 5 + (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 0 * c 5 + (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 1 * c 5 + u 12 * c 3 * c 4 - u 16 * c 3 * c 5 - u 21 * c 4 * c 5 - u 22 * c 5 * c 5,
    (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 5,
    (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 5,
    0,
    u 10 + u 12 * c 4 - u 16 * c 5,
    u 25 + u 12 * c 3 - u 21 * c 5,
    - (u 2 + u 2 - u 4 - u 4 + u 7 + u 7 + u 7 + u 7 - u 9 - u 9 - u 9 - u 9 - u 10 - u 10 + u 16 + u 16 + u 18 - u 26) + (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 0 + (u 11 - u 13 - u 13 + u 15 + u 15 - u 17) * c 1 - u 16 * c 3 - u 21 * c 4 - (u 22 + u 22) * c 5,
    0,
    0,
    0,
    0,
    0,
    u 11 - u 13 - u 13 + u 15 + u 15 - u 17,
    0,
    0,
    0,
    0,
    u 11 - u 13 - u 13 + u 15 + u 15 - u 17,
    0,
    0,
    0,
    0,
    0,
    u 12,
    - u 16,
    0,
    - u 21,
    - (u 22 + u 22),
    0,
    0,
    0,
    0,
    0,
    0]]
def slots2 : Fin 36 → Fin 2 → Fin 6 :=
  ![![0, 0], ![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![1, 0], ![1, 1], ![1, 2], ![1, 3], ![1, 4], ![1, 5], ![2, 0], ![2, 1], ![2, 2], ![2, 3], ![2, 4], ![2, 5], ![3, 0], ![3, 1], ![3, 2], ![3, 3], ![3, 4], ![3, 5], ![4, 0], ![4, 1], ![4, 2], ![4, 3], ![4, 4], ![4, 5], ![5, 0], ![5, 1], ![5, 2], ![5, 3], ![5, 4], ![5, 5]]
def cols2 : Fin 36 → Fin 34 :=
  ![7, 8, 9, 10, 11, 12, 8, 13, 14, 15, 16, 17, 9, 14, 18, 19, 20, 21, 10, 15, 19, 22, 23, 24, 11, 16, 20, 23, 25, 26, 12, 17, 21, 24, 26, 27]
def slots3 : Fin 24 → Fin 3 → Fin 6 :=
  ![![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 3], ![0, 1, 4], ![0, 1, 5], ![0, 3, 1], ![0, 4, 1], ![0, 5, 1], ![1, 0, 0], ![1, 0, 1], ![1, 0, 3], ![1, 0, 4], ![1, 0, 5], ![1, 1, 0], ![1, 3, 0], ![1, 4, 0], ![1, 5, 0], ![3, 0, 1], ![3, 1, 0], ![4, 0, 1], ![4, 1, 0], ![5, 0, 1], ![5, 1, 0]]
def cols3 : Fin 24 → Fin 34 :=
  ![28, 28, 29, 30, 31, 32, 30, 31, 32, 28, 29, 30, 31, 32, 29, 30, 31, 32, 30, 30, 31, 31, 32, 32]
def slots4 : Fin 6 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]]
def cols4 : Fin 6 → Fin 34 :=
  ![33, 33, 33, 33, 33, 33]
-- END JET

-- BEGIN PRE
def preNum : Fin 30 → ZMat 6 6 := ![
  unpack 36 ![0x204a79002627308000f2f84b003d39513002964d6702ad3ff1c, 0x204a79002627308000f2f84b003d3951302ad3ff1c002964d67, 0x1e2a48e009134b7f000c0408b00ea84034003efd61f003efd61f, 0x452f6f3001ce51ca00c6906f4000cea00f000f4049f000f4049f, 0xe52ff2104be359d0001ce5eae00969933f002553688002553688, 0x2872c16600dac39fb004255b2d001ddda6a0000e73ff0000e73ff],
  unpack 36 ![0x930ca1003ebe0c2000d9aad9003c7b3930023be83b0298db9a2, 0x930ca1003ebe0c2000d9aad9003c7b3930298db9a20023be83b, 0x2d6b3ea00ba9f617000cbfe9300e70a22e003c23603003c23603, 0x4a22b4f002903f6600bf99aa8000e451d3000cff0af000cff0af, 0x1870649706b1253880028ca58200c9e11b5004591f92004591f92, 0x2fa706120164e99cd00442a27d002d3ab5e000b27bc5000b27bc5],
  unpack 36 ![0xf910ab0050c8692000c91539003c1a26f001fb1097028942b84, 0xf910ab0050c8692000c91539003c1a26f028942b84001fb1097, 0x39834fc00d67ad47000d160c700e4fd9c0003a4766b003a4766b, 0x4dad4fd0031e161000bb9de68000f52f8f000b42839000b42839, 0x2162c877082e24f6e0031330d400f2269d500636201a00636201a, 0x34a1c4d601d2d71fd004455cc9003992db00015ce5110015ce511],
  unpack 36 ![0x151481b005dfd264000bd4411003bafed9001c4fd0d027bc8d80, 0x151481b005dfd264000bd4411003bafed9027bc8d80001c4fd0d, 0x431edca00e87eefd000d2162900e312e6a0038abdd90038abdd9, 0x505e9e900383b5ea00b8b959a00102801d0009c85290009c8529, 0x294bc94909527ff1a0036da7a0011251f27007f73216007f73216, 0x3881770202285480f0043609e900437f1a4002065a45002065a45],
  unpack 36 ![0x19876d70066b15dc000b4eed7003b139e1001967a37026f7b474, 0x19876d70066b15dc000b4eed7003b139e1026f7b474001967a37, 0x4a29c0600f1b3b77000cec24300e0e0d48003705623003705623, 0x52420bd003c2f46200b6636d60010c3b190008841e10008841e1, 0x2fea8cdb0a203ec600039e0eaa012a42c2f0098be4620098be462, 0x3b842672026463acf004173233004adec42002a5783f002a5783f],
  unpack 36 ![0x1c4f615006aca46e000b02467003a65fe5001756595026602698, 0x1c4f615006aca46e000b02467003a65fe5026602698001756595, 0x4e0c19200f396c05000c99cd900decc3a200358c4f100358c4f1, 0x53385af003dcb5a600b4bb956001119a690007a18110007a1811, 0x344139870a8bd1cf4003a96ec20137cef3100aaa732800aaa7328, 0x3d68e608028341acf003f46cbd004f0273e0031a7dc10031a7dc1],
  unpack 36 ![0x1ea2c65006cb92ee000ac47430039697b300153c241025b69110, 0x1ea2c65006cb92ee000ac47430039697b3025b6911000153c241, 0x50ae82c00f0b4c49000c191f100dc0f0160033a675f0033a675f, 0x53be1a1003e2351800b2fd07e0011549ab0006c197b0006c197b, 0x3820e57b0acdfcbc60039c44800141782f500bc1a92c00bc1a92c, 0x3f0fba76029540993003c35f890051e7986003918937003918937],
  unpack 36 ![0x203f92b006c06e76000a9782100381022b00132dadb024fa92ce, 0x203f92b006c06e76000a9782100381022b024fa92ce00132dadb, 0x519ee4e00e87674d000b68c6500d8946fa00313cd4d00313cd4d, 0x53a9083003cf674600b12789a00116b6f70005f0aa30005f0aa3, 0x3b2a6e4d0adad8b860037272ec0145bcaeb00cba285c00cba285c, 0x4056bfae0296b40fb00382eea500531441e0040276cf0040276cf],
  unpack 36 ![0x20e337b0069bc8b4000a8022d0036cebb90011b716f02462247a, 0x20e337b0069bc8b4000a8022d0036cebb902462247a0011b716f, 0x511399800deeab7b000ac90a700d57e8de002f118b9002f118b9, 0x532334d003b11bfa00afb9b5c001162581000564f3b000564f3b, 0x3cb97dd70abeda9780034066bc0144e449300d52d48400d52d484, 0x40fe3ce2028c2905700349016f0052ac90a0044e1b3f0044e1b3f],
  unpack 36 ![0x2108357006772718000a747c70035dd2330010cb089023f7ad76, 0x2108357006772718000a747c70035dd233023f7ad760010cb089, 0x50214c400d732ac3000a5477f00d33c9be002d75829002d75829, 0x529044500395fcf800aec05aa00115030f0005120eb0005120eb, 0x3d63f2b70a9b3933e00317350801426770300da49fc400da49fc4, 0x414669d0027feb75f0031e74e10051cb82a0047a996b0047a996b],
  unpack 36 ![0x20f61950064a385a000a6b18f0034d8855000feb9ad02389dc28, 0x20f61950064a385a000a6b18f0034d885502389dc28000feb9ad, 0x4ec16ae00ce9ed9b0009da33500d0d8376002bbb70b002bbb70b, 0x51d0e4900376324400adc376a0011354910004c82e50004c82e5, 0x3dc27d7d0a6b8c790002e8d954013e7bab700de5119e00de5119e, 0x416f73f4027001e9b002f156fd005076caa004a1a8fb004a1a8fb],
  unpack 36 ![0x20b1a6f006168afc000a631f50033c403b000f199ed023193890, 0x20b1a6f006168afc000a631f50033c403b023193890000f199ed, 0x4d011b400c567b7300095c67900ce5832a0029e79df0029e79df, 0x50e83ad00352a72000acc3d34001112c630004879f10004879f1, 0x3dd92bf30a319f954002b6764401394797500e13d93000e13d930, 0x417b064e025cffbf7002c23b1f004ebb116004c2f857004c2f857],
  unpack 36 ![0x2041099005ddc280000a5bb9f0032a3085000e55635022a65438, 0x2041099005ddc280000a5bb9f0032a3085022a65438000e55635, 0x4aefc1c00bbc5e030008dd2a900cbc3b5c0027ff1110027ff111, 0x4fda6190032c52f000abc23ec0010e9f910004505ad0004505ad, 0x3dae3c7d09ef6e47e002813afa0132f9ccb00e314bde00e314bde, 0x416b8e62024786f0500291b96d004ca7842004de6dbb004de6dbb],
  unpack 36 ![0x1fab8bf005a186e0000a54209003179271000d9ec5702231ca5c, 0x1fab8bf005a186e0000a5420900317927102231ca5c000d9ec57, 0x489e47200b1efe6100085e6c500c921fc2002607673002607673, 0x4eac3d7003042eb400aabf80a0010bc49d000422131000422131, 0x3d49d71f09a7101cc0024a55c6012bc698d00e3e5a3400e3e5a34, 0x41442cee0230412e9002606b03004a4d15a004f4235b004f4235b],
  unpack 36 ![0x1ef88a90056355d0000a4ba8f003049b4f000cf5467021bc2c48, 0x1ef88a90056355d0000a4ba8f003049b4f021bc2c48000cf5467, 0x461d06400a81501b0007e1ca100c67990a00240627b00240627b, 0x4d62cb1002db1adc00a9bc43c00108b1010003fc42d0003fc42d, 0x3cb4b15b095a789d200212d63c0123e16ad00e3c557400e3c5574, 0x4108302a0217cbfc30022eda3f0047bc63e00504597d00504597d],
  unpack 36 ![0x1e2f2f3005247e02000a41ca5002f17c0b000c582d3021460520, 0x1e2f2f3005247e02000a41ca5002f17c0b021460520000c582d3, 0x437b550009e5ce6300076893700c3d0488002200abb002200abb, 0x4c02fb1002b1dc2200a8b91c20010578850003de40f0003de40f, 0x3bf7ad51090b6da20001dba964011b7b36d00e2cd1dc00e2cd1dc, 0x40baf79201feb5969001fd82f90045053480050f6bb70050f6bb7],
  unpack 36 ![0x1d55e25004e60ef6000a36219002de5ebf000bc6a2f020cfd324, 0x1d55e25004e60ef6000a36219002de5ebf020cfd324000bc6a2f, 0x40c694a0094e66c10006f3c1b00c12b08e001ffbcd5001ffbcd5, 0x4a915890028912d000a7b687e001022c310003c75230003c7523, 0x3b1b0a3908bb6d3f4001a590520112bf58900e11781e00e11781e, 0x405fa3e401e575097001cccd7500423577a00515c3a300515c3a3],
  unpack 36 ![0x1c72743004a8e676000a2869f002cb6809000b3fc250205a0cba, 0x1c72743004a8e676000a2869f002cb68090205a0cba000b3fc25, 0x3e0a81c008bc95870006840b100be8df20001dfbf91001dfbf91, 0x491221100261416e00a6b4eea000feda8b0003b6b1d0003b6b1d, 0x3a26925d086bbcdc80017127080109d46d300debfe7e00debfe7e, 0x3ff9329001cc6ed410019d12b5003f598ec00517d48900517d489],
  unpack 36 ![0x1b89a110046da32a000a187e1002b8b441000ac2a3101fe51260, 0x1b89a110046da32a000a187e1002b8b44101fe51260000ac2a31, 0x3b506960083154b9000619d9f00bbfc166001c04d05001c04d05, 0x4788e630023ac5c800a5b4980000fb8eef0003ab9d90003ab9d9, 0x3920df05081d52bc40013edd1a0100d9a5500dbdfee600dbdfee6, 0x3f8a2e9c01b3ee42f0016e95df003c7b732005161075005161075],
  unpack 36 ![0x1a9f51700434b64a000a06503002a659d9000a4e67501f7137d2, 0x1a9f51700434b64a000a06503002a659d901f7137d2000a4e675, 0x389fbc0007ad41f30005b565700b977cb2001a195b7001a195b7, 0x45f8bc900215e2b600a4b5b80000f852250003a55b90003a55b9, 0x380f9f5d07d0eb32c0010f010600f7e877700d88f70c00d88f70c, 0x3f14d08a019c2c20b001418ae70039a343600510e5cb00510e5cb],
  unpack 36 ![0x19b6811003fe65880009f1e7300294695b0009e244301efec1fc, 0x19b6811003fe65880009f1e7300294695b01efec1fc0009e2443, 0x35fe01800730a81b000556b7500b702b2800183bfd100183bfd1, 0x446429b001f2c1d200a3b8766000f52a970003a33ed0003a33ed, 0x36f7602d0787081bc000e1c2d000ef145db00d4e37dc00d4e37dc, 0x3e9ae32801854ed150011616970036d72f400508ba5d00508ba5d],
  unpack 36 ![0x18d1a25003cadd760009db56d00282efbb00097d80501e8dee90, 0x18d1a25003cadd760009db56d00282efbb01e8dee9000097d805, 0x336f8d4006bba0fb0004fdbfb00b49dffc00166ea8d00166ea8d, 0x42cd623001d17d2800a2bcefa000f21cf30003a4a6f0003a4a6f, 0x35dc10390740096b4000b73ea400e66d08100d0ef57c00d0ef57c, 0x3e1dfe16016f71de5000ec54b700341c2cc004fdee07004fdee07],
  unpack 36 ![0x17f263f0039a2bae0009c2bd900271f4c700091f72901e1ee92c, 0x17f263f0039a2bae0009c2bd900271f4c701e1ee92c00091f729, 0x30f72ae0064e0edf0004aa50b00b24a4d20014b2b3d0014b2b3d, 0x413613d001b21c9e00a1c32d4000ef2c130003a902d0003a902d, 0x34c09e9106fc22bec0008f7aa800ddfd35900ccc32e400ccc32e4, 0x3d9f55c8015aa310b000c4540f0031759ac004f0d5d1004f0d5d1],
  unpack 36 ![0x171a0130036c4d780009a83ff002617d7d0008c784901db1d54e, 0x171a0130036c4d780009a83ff002617d7d01db1d54e0008c7849, 0x2e96bba005e7b81900045c2ef00b007e5400130911f00130911f, 0x3f9fa17001949e1800a0cb318000ec59a30003afcfd0003afcfd, 0x33a7640b06bb6f5160006a705200d5cca6d00c86d10e00c86d10e, 0x3d1fe8b40146e895d0009e1c7b002ee5e20004e1be89004e1be89],
  unpack 36 ![0x164939d00341309800098c081002518c2f00087532901d46cd5a, 0x164939d00341309800098c081002518c2f01d46cd5a000875329, 0x2c4f3d2005884b5f00041313f00add6cc200117257b00117257b, 0x3e0b1df00178f682009fd4fdc000e9a64f0003b89910003b8991, 0x32920b65067df1f70000480e3a00cde02c300c3f8a7000c3f8a70, 0x3ca0701601344130100079aefd002c6e790004d0eba9004d0eba9],
  unpack 36 ![0x1580a0100318beb600096e40f00242222500082807b01cdde93c, 0x1580a0100318beb600096e40f00242222501cdde93c00082807b, 0x2a2149a0052f71cb0003ceb8900abb6ea0000feee71000feee71, 0x3c797f90015f179c009ee090c000e7122d0003c2f530003c2f53, 0x3182038b0643a5d04000283e4800c63b42500bf7053a00bf7053a, 0x3c2194600122a9323000570a07002a1068a004be9b3f004be9b3f],
  unpack 36 ![0x14c0687002f2d72400094f159002333e2d0007df9a501c7734d0, 0x14c0687002f2d72400094f159002333e2d01c7734d00007df9a5, 0x280ccf6004dcc60b00038eceb00a9a7e3c000e7ecaf000e7ecaf, 0x3aeb70500146ed1c009deddf2000e49c9b0003ce8750003ce875, 0x30783017060c746280000ae32000bedf18900badc54200badc542, 0x3ba3c3e0011217b610003625e30027cbfd6004ab02b3004ab02b3],
  unpack 36 ![0x1408a2d002cf575000092eb0700224de4700079b8c701c12b87c, 0x1408a2d002cf575000092eb0700224de4701c12b87c00079b8c7, 0x26117720048fe2c100035309f00a7a94c0000d21e63000d21e63, 0x39617e3001306148009cfcdca000e244a70003dafcb0003dafcb, 0x2f753b3105d8422980001022af00b7cbe3b00b643ac200b643ac2, 0x3b2758120102825e300016f8df0025a13340049651f30049651f3],
  unpack 36 ![0x13048870029e48f80008fc26f002103fdf00073cf8f01b80309e, 0x13048870029e48f80008fc26f002103fdf01b80309e00073cf8f, 0x234630000426890500030086700a4c9286000b39fbd000b39fbd, 0x371b373001116674009b9670c000def5950003eeb8f0003eeb8f, 0x2dfe71b7058f4ab9e0003493cb00adb5faf00af6225600af62256, 0x3a6fcc4400ece077900014ad6e00229047c0047596c10047596c1],
  unpack 36 ![0x11c5b6500263f9020008b5eaf001f673290006cb6b901ac4aaa2, 0x11c5b6500263f9020008b5eaf001f6732901ac4aaa20006cb6b9, 0x1fddc70003aac19700029e6e100a1286be0008ef6eb0008ef6eb, 0x3424c03000eced8c0099be1bc000dae76b000409bb7000409bb7, 0x2c254faf05373bf8c0005e342f00a13788300a65354800a653548, 0x3981b64a00d308e05000495554001ecf08a00447872b00447872b]]
-- END PRE

def linearCols (k : Fin 6) : Fin 34 := ⟨k.val+1, by omega⟩

namespace Cert

def envelope : Fin 27 → PolyEnv := Fin.append hData gData

def mid (i : Fin 30) : ℚ :=
  (↑(mesh i.castSucc) + ↑(mesh i.succ) - 5650000) / 654000
def width (i : Fin 30) : ℚ :=
  (↑(mesh i.succ) - ↑(mesh i.castSucc) + 200) / 654000

def arg (i : Fin 30) : TM := (TM.rat (mid i)).add ((TM.rat (width i)).mul TM.var)

def horner (x : TM) : List ℤ → TM
  | [] => .exact 0
  | a::l => (TM.exact a).add (x.mul (horner x l))

def input (i : Fin 30) (j : Fin 27) : TM :=
  let v := horner (arg i) (envelope j).coeff
  { v with e := v.e + ((D : ℤ)*5/1000000+1) }

def point (n : ℤ) := TM.rat (n / 100000000)

def coeff (i : Fin 30) (j : Fin 6) (l : Fin 34) :=
  (jet j l).model (input i) (fun a => point (centerNum i a))

def applyP (i : Fin 30) (j : Fin 6) (l : Fin 34) :=
  Fin.foldr 6 (fun a t => ((point (preNum i j a)).mul (coeff i a l)).add t) (TM.exact 0)

def defect (i : Fin 30) (j k : Fin 6) :=
  (TM.exact (if j = k then D else 0)).sub (applyP i j (linearCols k))

def delta : Fin 30 → ℤ :=
  ![260,185,115,130,75,75,75,75,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40]

def Good {n : ℕ} (f : Fin 6 → Fin n → TM) (b : ℤ) : Prop :=
  (∀ j k, (f j k).tighten.ok = true) ∧ 0 ≤ b ∧
  sumZ (fun j => sumZ fun k => (f j k).rad ^ 2) * 100000^2 ≤ (b * D)^2

def Checks (i : Fin 30) : Prop :=
  0 ≤ delta i ∧ delta i < 1000 ∧
  Good (defect i) (delta i * 100) ∧
  Good (fun j (_ : Fin 1) => applyP i j 0) ((1000 - delta i)*8) ∧
  Good (fun j k => applyP i j (cols2 k)) ((1000 - delta i)*360) ∧
  Good (fun j k => applyP i j (cols3 k)) ((1000 - delta i)*220) ∧
  Good (fun j k => applyP i j (cols4 k)) ((1000 - delta i)*100)

instance {n : ℕ} (f : Fin 6 → Fin n → TM) (b : ℤ) : Decidable (Good f b) := by
  unfold Good
  infer_instance

instance (i : Fin 30) : Decidable (Checks i) := by
  unfold Checks
  infer_instance

end Cert
end W4_CoupledCluster.CCBeH2ContinuousBranch
