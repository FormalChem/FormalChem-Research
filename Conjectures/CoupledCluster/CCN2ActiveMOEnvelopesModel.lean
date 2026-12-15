import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesData
import Conjectures.CoupledCluster.CCRealSlaterCondonBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace W4_CoupledCluster

/-- Stage 7 calls the quantized table `mo`. -/
abbrev CCN2ActiveBridge.n2068Integrals := CCN2ActiveBridge.mo

namespace CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed CCRealSlaterCondonBridge
open CCBeH2Integrals (PolyEnv)
noncomputable section

abbrev Orb := Fin 6
def piIndex : Orb → AO := ![6,7,0,8,9,3]
def xy : Orb → Orb := ![1,0,2,4,3,5]

def orbit (p : Orb) (f : AO → Expr) : Expr :=
  if p = 2 ∨ p = 5 then
    let b := if p = 2 then (0 : Pair) else 1
    (sum3 fun i => axis b i * f (sigma b i)).keep
  else f (piIndex p)

def activeH (p : Orb) := orbit p fun i => orbit p (coreField i)
def activeG (p q r t : Orb) :=
  orbit p fun i => orbit q fun j => orbit r fun k => orbit t (Expr.g i j k)

def keyG (k : Fin 45) :=
  let (p,q,r,t) := n2ERIKey k
  activeG p q r t

def approx (s : SubInt) (p : Expr) :=
  (p.jet s (fun b i => Jet.fixed (near s b i (acc b))) (hint s)).val

def phase (b : Pair) := (sum3 fun j => Expr.x (sigma b 1) (sigma b j) * axis b j).keep

def half (b : Pair) := if b = 1 then (-(D:ℤ)) else (D:ℤ)/2
def phaseTest (s b : Pair) := bounded ((approx s (phase b)).sub (TM.exact (half b)))
  (if b = 1 then 3 else 1) 4

def epsH : ℤ := D / 200000000
def epsG : ℤ := D / 1000000000

def checkH (s : SubInt) (p : Orb) :=
  N2TM.forceTM (approx s (activeH p)) fun t =>
    checkTol epsH (hEnv s p) t && (s != 0 || (hFine p).check t)

def checkG (s : SubInt) (k : Fin 45) :=
  N2TM.forceTM (approx s (keyG k)) fun t =>
    checkTol epsG (gEnv s k) t && (s != 0 || (gFine k).check t)

-- The rational chart coordinate of 2068/1000 on the left patch is 8/77.
def ptNum : List ℤ → ℤ
  | [] => 0
  | a::l => a * (77:ℤ)^l.length + 8 * ptNum l

def ptOK (w : Witness) (n : ℤ) (tol : ℕ) : Bool :=
  let d := (77:ℤ)^w.coeff.length
  decide ((|ptNum w.coeff * 77 * scale - n * D * d| + w.error * d * scale) * tol ≤
    (D : ℤ) * d * scale)

def ptG (k : Fin 45) :=
  let (p,q,r,t) := n2ERIKey k
  ptOK (gFine k) (CCN2ActiveBridge.mo.g p q r t) 1000000000

theorem pointH_checked :
    ∀ p : Orb, ptOK (hFine p) (CCN2ActiveBridge.mo.h p) 250000000 = true :=
  by decide +kernel

theorem pointG_checked : ∀ k, ptG k = true := by decide +kernel
theorem phase_checked : ∀ s b, phaseTest s b = true := by decide +kernel

end
end CCN2RHFBranch
end W4_CoupledCluster
