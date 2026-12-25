module

public import FormalChemResearch.FancherHorowitz.Certificates.Exposure
public import FormalChemResearch.FancherHorowitz.Rows

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates

def adjacency (H : Network) (i j : Fin H.length) := j.val ∈ H[i.val]

def Benchmark (H : Network) (n : ℕ) :=
  Exposed H n ∧ ∀ A : FiniteGraph.Profile (adjacency H),
    FiniteGraph.Identifiable (adjacency H) A ↔ FiniteGraph.Strict (adjacency H) A

theorem benchmarks_si1 :
    Benchmark G5.graph 12 ∧ Benchmark H58.graph 12 ∧ Benchmark K4.graph 346 ∧
    Benchmark Cycle6.graph 8 ∧ Benchmark K23.graph 264 := by
  obtain ⟨a,b,c,d,e⟩ := per_root_642
  exact ⟨⟨a,FiniteGraph.profile_si1⟩,⟨b,FiniteGraph.profile_si1⟩,⟨c,FiniteGraph.profile_si1⟩,
    ⟨d,FiniteGraph.profile_si1⟩,⟨e,FiniteGraph.profile_si1⟩⟩

end FormalChemResearch.FancherHorowitz.Certificates

namespace FormalChemResearch.FancherHorowitz.Certificates

def familyCount (H : Network) := ((List.range H.length).map (fun i => (rows H i).length)).prod

private theorem count_from_check {H : Network} {ns ws : List ℕ} {k : ℕ}
    (h : check H ns k ws) : familyCount H = ns.prod := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1.1,List.map_map]
  rfl

theorem benchmark_totals :
    familyCount G5.graph + familyCount H58.graph + familyCount K4.graph +
      familyCount Cycle6.graph + familyCount K23.graph = 319464 ∧
    (12 + 12 + 346 + 8 + 264 : ℕ) = 642 := by
  rw [count_from_check G5.per_root,count_from_check H58.per_root,count_from_check K4.per_root,
    count_from_check Cycle6.per_root,count_from_check K23.per_root]
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates
