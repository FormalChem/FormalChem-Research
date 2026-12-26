module

public import FormalChemResearch.FancherHorowitz.Certificates.Census
public import FormalChemResearch.FancherHorowitz.Certificates.Orthants
public import FormalChemResearch.FancherHorowitz.Certificates.Weights0
public import FormalChemResearch.FancherHorowitz.Certificates.Weights1
public import FormalChemResearch.FancherHorowitz.Certificates.Weights2
public import FormalChemResearch.FancherHorowitz.Certificates.Weights3
public import FormalChemResearch.FancherHorowitz.Certificates.Weights4
public import FormalChemResearch.FancherHorowitz.Certificates.Weights5

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Five

def charts := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7

def label (p : List Nat) (c : Chart) := (c.edges.map fun (i,j) =>
  let a := p[i]?.getD i
  let b := p[j]?.getD j
  2^(4*a + if b < a then b else b-1)).sum

def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun i => (orders n (xs.erase i)).map (i :: ·)

def representative (c : Chart) :=
  ((orders 5 Census.vertices).map fun p => label p c).foldl max 0

def eligible := Census.sparse &&& Census.large &&& (Census.allGraphs ^^^ Census.singular)

set_option maxHeartbeats 8000000 in
theorem chart_coverage :
    charts.length = 62 ∧ (charts.map representative).eraseDups.length = 62 ∧
    charts.all (fun c => eligible.testBit (label Census.vertices c)) = true ∧
    (charts.map fun c => c.points.length).sum = 584 := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.Five
