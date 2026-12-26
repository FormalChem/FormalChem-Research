module

public import FormalChemResearch.EnzymeCRNT.RayValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem leaf43885 {p : Params} (hp : CorePositive p) (h1 : p.b4 = 0) (h4 : p.e1 = 0) (h7 : p.f10 = 0) (h10 : p.v5 = 0) (h12 : p.x8 = 0) (h14 : p.y11 = 0)
    (hb : Band p) (check : 0 ≤ value (inputs p) formula43885) : Upper p := by
  have hs : tuple43885.read (inputs p) = coefficients p := by
    simp only [Tuple.read,coefficients,leftBranch,rightBranch,Branch.A,Branch.B,Branch.C,Branch.E,Branch.F,Branch.ell,Branch.T₀]
    congr 1 <;> norm_num [tuple43885,value,inputs,h1,h4,h7,h10,h12,h14] <;> ring
  have hn : value (inputs p) tuple43885.n = N₆ p := by
    norm_num [tuple43885,value,inputs,N₆,L₁,L₂,h1,h4,h7,h10,h12,h14]; ring
  rw [formula43885,Tuple.evalLeafH,hs,hn] at check
  exact core_H hp hb check
