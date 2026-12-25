module

public import FormalChemResearch.FancherHorowitz.ExposedPoints
public import FormalChemResearch.FancherHorowitz.Certificates.Chart

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Certificates.Five

def endpoint (e : ℕ × ℕ) : V × V := (Fin.ofNat 5 e.1,Fin.ofNat 5 e.2)
def frame (c : Certificates.Five.Chart) : Chart :=
  ⟨fun i => Fin.ofNat 5 (c.base[i.val]?.getD 0), fun k => endpoint (c.free[k.val]?.getD (0,0))⟩
def normalRows (c : Certificates.Five.Chart) : List Witness :=
  c.points.map fun t => ⟨fun i => t.fst[i.val]?.getD 0,fun k => t.snd[k.val]?.getD 0⟩

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
