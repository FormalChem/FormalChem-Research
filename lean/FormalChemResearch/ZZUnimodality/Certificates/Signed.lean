module

public import FormalChemResearch.ZZUnimodality.Certificates.Assembly
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace FormalChemResearch.ZZ.Enclosure

/-- Signed working bounds allow negative excess, sentinel node counts for
mixed subtrees, and subtraction before conversion to a fraction. -/
structure Bounds where
  nodes : ℤ
  pBin : ℤ
  chiBin : ℤ
  large : ℤ
  pLo : ℤ
  pHi : ℤ
  chiLo : ℤ
  chiHi : ℤ
  fLo : ℤ
  hLo : ℤ
  deriving Inhabited

structure Sheet where
  tail : Bool
  lo : ℤ
  hi : ℤ
  a : ℤ
  nodeCap : ℤ
  pBins : ℤ
  chiBins : ℤ
  cells : List Bounds

def boundsOf (b : Certificate.Box) : Bounds :=
  ⟨b.nodes,b.column,b.row,if b.merged then 1 else 0,b.pLo,b.pHi,b.xLo,b.xHi,b.full,b.exposed⟩

def sheetOf (p : Certificate.Panel) : Sheet :=
  ⟨p.tail,p.lo,p.hi,p.cap,p.cutoff,p.columns,p.rows,p.cells.map boundsOf⟩

def sheets := Certificate.panels.map sheetOf

structure Sample where
  row : Bounds
  p : ℝ
  chi : ℝ

noncomputable section

def scaled (v : ℤ) : ℝ := (v:ℝ) / 100000

def member (s : Sheet) (x : Sample) : Prop :=
  x.row ∈ s.cells ∧ scaled x.row.pLo ≤ x.p ∧ x.p ≤ scaled x.row.pHi ∧
    scaled x.row.chiLo ≤ x.chi ∧ x.chi ≤ scaled x.row.chiHi

def straightPart (length : ℕ) (activity occupancy : ℝ) :=
  let z := length * activity * (1 - occupancy)
  z / (1 + z)

def cliqueCost (size : ℕ) : ℝ := (size : ℝ) / (1 + 2 * (size : ℝ))

end
end FormalChemResearch.ZZ.Enclosure
