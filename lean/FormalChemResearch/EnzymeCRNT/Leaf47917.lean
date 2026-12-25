module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem leaf47917 {p : Params} (hp : CorePositive p) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h6 : p.f7 = 0) (h7 : p.f10 = 0) (h10 : p.v5 = 0) (h14 : p.y11 = 0)
    (hb : Band p) (check : 0 ≤ value (inputs p) formula47917) : Upper p := by
  have hs : tuple47917.read (inputs p) = coefficients p := by
    simp only [Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀]
    congr 1 <;> norm_num [tuple47917,value,inputs,h1,h4,h6,h7,h10,h14] <;> ring
  rw [formula47917,Tuple.evalLeafD,hs] at check
  apply core_D hp _ check
  unfold Band at hb
  linarith [(core_coefficients hp).2.2.2.2]
