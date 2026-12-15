import Conjectures.CoupledCluster.CCN2ContinuousBranchInputs

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

def side (i : Patch) : Fin 2 := if i.val < 10 then 0 else 1
def mid (i : Patch) : ℤ :=
  2 * (1915 + 30 * (i.val : ℤ) - if i.val < 10 then 2052 else 2348)

def model (i : Patch) : Enclosure where
  v j := sumZ fun k => coeff (side i) j k * (10^12 * mid i ^ k.val * 308^(7-k.val))
  a j k := coeff (side i) j k * (10^12 * 308^6 * k.val * 31)
  err _ := 2^72 * 5000 * 308^7

def refNum : Idx → ℤ :=
  Fin.append CCN2ActiveBridge.mo.h fun k =>
    let p := n2ERIKey k
    CCN2ActiveBridge.mo.g p.1 p.2.1 p.2.2.1 p.2.2.2

def point : Enclosure where
  v j := refNum j * (2^72 * 308^7)
  a _ _ := 0
  err := Fin.append (fun _ : Fin 6 => 2^72 * 4000 * 308^7)
    (fun _ : Fin 45 => 2^72 * 1000 * 308^7)

end W4_CoupledCluster.CCN2ContinuousBranch
