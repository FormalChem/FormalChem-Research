import Conjectures.CoupledCluster.CCN2RHFBranchBank
import Conjectures.CoupledCluster.CCBeH2RHFContraction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (compact compact_mem zero_mem one_mem)
noncomputable section

def store (t : TM) : TM := N2TM.forceTM (compact t) id

theorem stored {t : TM} {x y : ℝ} (h : t.Mem x y) : (store t).Mem x y := by
  rw [store, N2TM.forceTM_eq]
  exact compact_mem h

def raw (s : SubInt) (a b c d : AO) : TM :=
  let k := (aoLut >>> (9 * (((a.val * 10 + b.val) * 10 + c.val) * 10 + d.val))) &&& 511
  let i := Fin.ofNat 199 ((k &&& 255) - 1)
  if k = 0 then TM.exact 0 else
    let v := (eriW s i).model
    if k < 256 then v else v.neg

def selectTM (i : AO) (f : AO → TM) :=
  let a := Sym.saoDef i
  if a.2.2 then (f a.1).add (f a.2.1) else (f a.1).sub (f a.2.1)

def sao (s : SubInt) (i j k l : AO) :=
  store (selectTM i fun a => selectTM j fun b => selectTM k fun c => selectTM l (raw s a b c))

def sum10 (f : AO → TM) :=
  (((((((((f 0).add (f 1)).add (f 2)).add (f 3)).add (f 4)).add
    (f 5)).add (f 6)).add (f 7)).add (f 8)).add (f 9)

def col (s : SubInt) (i : AO) (f : AO → TM) :=
  store (sum10 fun j => if i < j ∨ Sym.irrep j ≠ Sym.irrep i then TM.exact 0
    else (invW s j i).model.mul (f j))

def ht (s : SubInt) (i j : AO) :=
  col s i fun a => col s j fun b => (coreW s (min a b) (max a b)).model

def directGT (s : SubInt) (i j k l : AO) :=
  col s i fun a => col s j fun b => col s k fun c => col s l (sao s a b c)

def orthCheck (s : SubInt) (n : Fin 292) : Bool :=
  let ((i,j),(k,l)) := orthKeys n
  (orthRows s n).check (directGT s i j k l)

def orthIndex (q : Sym.Quartet) : Fin 292 :=
  Fin.ofNat 292 ((orthLut >>> (9 * (((q.1.1.val * 10 + q.1.2.val) * 10 + q.2.1.val)
    * 10 + q.2.2.val))) &&& 511)

def gt (s : SubInt) (i j k l : AO) :=
  let q := Sym.sort4 i j k l
  let n := orthIndex q
  if orthKeys n = q then (orthRows s n).model else directGT s i j k l

abbrev V := CCIntervalNorm.E 2
abbrev Pair := Fin 2
abbrev Three := Fin 3
def sigma (b : Pair) : Three → AO := ![![0,1,2], ![3,4,5]] b

/-- The entries of a scalar expression depend on two stereographic coordinates in
each block. `recip` is only used on a positive Cayley denominator. -/
inductive Expr where
  | unit
  | zero
  | x (i j : AO)
  | h (i j : AO)
  | g (i j k l : AO)
  | var (b i : Pair)
  | add (p q : Expr)
  | sub (p q : Expr)
  | mul (p q : Expr)
  | keep (p : Expr)
  | recip (b : Pair)

instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩

def sum3 (f : Three → Expr) := f 0 + f 1 + f 2
def axis (b : Pair) (i : Three) : Expr :=
  let z := Expr.recip b
  if i = 2 then (Expr.unit - (z+z)).keep
  else
    let a := Expr.var b (if i = 0 then 0 else 1)
    ((a+a)*z).keep

def projector (b : Pair) (k l : Three) : Expr :=
  ((if k = l then Expr.unit else Expr.zero) - axis b k * axis b l).keep

def kernel (i j k l : AO) : Expr :=
  let a := Expr.g i j k l
  (a+a-Expr.g i k l j).keep

def splitField (b : Pair) (i j : AO) : Expr :=
  sum3 fun k => sum3 fun l => projector b k l * kernel i j (sigma b k) (sigma b l)

def field (i j : AO) : Expr :=
  let a := (Expr.h i j + (sum3 fun k => kernel i j (sigma 0 k) (sigma 0 k))
    + kernel i j 6 6 + kernel i j 7 7).keep
  (a + splitField 1 i j).keep

def coreField (i j : AO) : Expr :=
  (Expr.h i j + splitField 0 i j + splitField 1 i j).keep

def fv (b : Pair) (i : Three) : Expr :=
  (sum3 fun j => field (sigma b i) (sigma b j) * axis b j).keep

def equation (b i : Pair) : Expr :=
  let a := (Expr.var b 0 * fv b 0 + Expr.var b 1 * fv b 1 - fv b 2).keep
  fv b i.castSucc - axis b i.castSucc * a

structure Jet where
  val : TM
  slope : TM

namespace Jet
def fixed (v : TM) : Jet := ⟨v, TM.exact 0⟩
def add (p q : Jet) : Jet := ⟨p.val.add q.val,p.slope.add q.slope⟩
def sub (p q : Jet) : Jet := ⟨p.val.sub q.val,p.slope.sub q.slope⟩
def mul (p q : Jet) : Jet :=
  ⟨p.val.mul q.val, (p.slope.mul q.val).add (p.val.mul q.slope)⟩
def keep (p : Jet) : Jet := ⟨store p.val,store p.slope⟩
def recip (p : Jet) (hint : List ℤ) : Jet :=
  let v := store (N2TM.invTM1 p.val hint)
  ⟨v, store ((p.slope.mul (v.mul v)).neg)⟩
end Jet

def denJet (a b : Jet) : Jet :=
  (((Jet.fixed (TM.exact D)).add (a.mul a)).add (b.mul b))

def Expr.jet (s : SubInt) (z : Pair → Pair → Jet) (hint : Pair → List ℤ) : Expr → Jet
  | .unit => .fixed (TM.exact D)
  | .zero => .fixed (TM.exact 0)
  | .x i j => .fixed (invW s i j).model
  | .h i j => .fixed (ht s i j)
  | .g i j k l => .fixed (gt s i j k l)
  | .var b i => z b i
  | .add p q => (jet s z hint p).add (jet s z hint q)
  | .sub p q => (jet s z hint p).sub (jet s z hint q)
  | .mul p q => (jet s z hint p).mul (jet s z hint q)
  | .keep p => (jet s z hint p).keep
  | .recip b => (denJet (z b 0) (z b 1)).recip (hint b)

end
end W4_CoupledCluster.CCN2RHFBranch
