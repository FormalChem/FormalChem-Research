module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.PolynomialFlow
public import FormalChemResearch.FancherHorowitz.Certificates.Convolution

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
def readMon (n : ℕ) : Mon := ⟨n%8,n/8%8,n/64%8,n/512%8⟩
def readRays (l : Certificates.Five.Rays) := l.map fun a =>
  Ray.mk (readMon a.1) (a.2.map endpoint)
def readTerms (l : Certificates.Five.Terms) := l.map fun a => Term.mk (readMon a.1) a.2

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
