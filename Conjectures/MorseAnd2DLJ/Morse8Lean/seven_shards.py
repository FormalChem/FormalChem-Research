"""Translate the seven-point census and the exact candidate split tree."""
from collections import Counter
import gzip
from itertools import combinations
import json

from generate_shards import census_layers, envelope_masks, rat, unique
from projection_data import coefficients


def candidate(path):
    edges = list(combinations(range(7),2))
    with gzip.open(path, 'rt') as stream:
        header = json.loads(next(stream), object_pairs_hook=unique)
        nodes = {}
        for line in stream:
            row = json.loads(line, object_pairs_hook=unique)
            idx = row['node']['node_id']
            if idx in nodes:
                raise ValueError('repeated candidate node')
            nodes[idx] = row
    names = {('farkas','excluded_farkas'): 'farkas',
             ('dual','excluded_distance'): 'distance',
             ('localized','rigidity_ball'): 'localBox'}
    counts = Counter()

    def emit(idx):
        row = nodes.pop(idx)
        node = row['node']
        if node['kind'] == 'split':
            a,b = node['children']
            e = edges[node['split_edge']]
            return f"(.branch {e} {rat(node['split_value'])}\n{emit(a)}\n{emit(b)})"
        kind = names[node['kind'],row['receipt']['closure']]
        counts[kind] += 1
        code = ("farkas", "distance", "localBox").index(kind)
        return f"(.leaf {idx} {code})"

    tree = emit(header['archive']['root'])
    if nodes:
        raise ValueError("unreachable candidate node")
    print(f"seven candidate routing terminals={dict(counts)}",flush=True)
    return tree,sum(counts.values())


def emit_seven(source,out):
    from cell_data import emit_septet_cells
    from orbit_data import groups, emit_orbits
    shards = emit_septet_cells(out) + emit_orbits(out,7)
    branches = [g['mask'] for g in groups(7) if 'tree' in g]
    archive = source/'results_m7_rho3/archives'
    layers,tables = census_layers(archive/'setup.json.gz',7,5,'septetLayer')
    all_masks = set().union(*layers)
    direct = envelope_masks('Seven.lean','sevenRoots') | {31,198} | set(branches)
    projected = {row['mask'] for row in coefficients() if row['n']==7}
    remaining = sorted(all_masks-direct-projected-{2380})
    print(f"seven census={len(all_masks)} excluded={len((direct|projected)&all_masks)} "
          f"other={remaining} candidate=2380",flush=True)
    tree,leaves = candidate(archive/'candidate.json.gz')
    text = ''.join(f"import Orbit7_{m}\n" for m in branches)
    text += """import ProjectedRoots
import Orbit7_2380
import SeparationData
import Conjectures.MorseAnd2DLJ.Morse8Lean.SevenChart
import Conjectures.MorseAnd2DLJ.Morse8Lean.SevenAnchor
import SeptetCells
import Cluster7
import Conjectures.MorseAnd2DLJ.Morse8Lean.SevenTree

namespace Morse8
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

""" + '\n'.join(tables)
    text += """theorem septetCovered0 : CoversGraphs 7 0 septetLayer0 :=
  start_graphs _ _ (by decide +kernel)
"""
    for i in range(5):
        text += f"""theorem septetCovered{i+1} : CoversGraphs 7 {i+1} septetLayer{i+1} :=
  extend_graphs _ septetCovered{i} (by decide +kernel)
"""
    text += 'def septetTable : ℕ → Layer\n'
    text += ''.join(f'  | {i} => septetLayer{i}\n' for i in range(6))
    text += """  | _ => []

theorem septet_covered (n : ℕ) (h : n ≤ 5) : CoversGraphs 7 n (septetTable n) := by
  interval_cases n
"""
    text += ''.join(f'  · exact septetCovered{i}\n' for i in range(6))
    cases = '|'.join('rfl' for _ in branches)
    proofs = ''.join(f'    · exact (septet_{m} X hx).elim\n' for m in branches)
    text += f"""
def sevenOpen : List ℕ := {remaining}
def sevenCandidate : SevenTree :=
{tree}

theorem sevenCandidate_complete : sevenCandidate.complete = true := by decide +kernel

theorem candidate_route7 (X : Septet) (h : SevenCase 2380 X) :
    ∃ Y, SevenCase 2380 Y ∧ E7 Y = E7 X ∧ SevenOrdered Y ∧
      ∃ i k, SevenRoute Y sevenCandidate i k := by
  obtain ⟨Y,hy,he,ho⟩ := seven_ordered X h
  exact ⟨Y,hy,he,ho,seven_route sevenCandidate sevenCandidate_complete Y⟩

theorem candidate_tube (X : Septet) (h : SevenCase 2380 X) : Tube anchor X :=
  anchor.localize anchor_valid anchor_rows h ((candidate_inside X h).weaken (by decide +kernel))

theorem candidate_leaves : SevenLeaves sevenCandidate chart7 := by
  intro X h _ i k hr
  have hx := candidate_tube X h
  exact ⟨anchor.routed hx hr (by decide +kernel),anchor.into_chart (by decide +kernel) hx⟩

theorem candidate_floor7 (X : Septet) (h : SevenCase 2380 X) : (retainedFloor 1:ℝ) ≤ E7 X :=
  seven_candidate sevenCandidate_complete critical_floor7 candidate_leaves X h

theorem seven_floor_from_leaves (hc : fineBox.covered fineCheck)
    (other : SevenRemaining sevenOpen) (leaves : SevenLeaves sevenCandidate chart7) :
    SevenFloor := by
  apply seven_restrict
  refine seven_reduction hc septetTable septet_covered
    (31 :: 198 :: 2380 :: {''.join(f'{m} :: ' for m in branches)}(sevenProjected ++ sevenOpen)) ?_ ?_
  · intro n hn
    interval_cases n <;> decide +kernel
  · intro m hm X hx
    simp only [List.mem_cons,List.mem_append] at hm
    rcases hm with rfl|rfl|rfl|{cases}|hm|hm
    · exact (seven_star31 X hx).elim
    · exact (septet_198 X hx).elim
    · exact seven_candidate sevenCandidate_complete critical_floor7 leaves X hx
{proofs}    · exact (sevenProjected_excluded hm hx).elim
    · exact other m hm X hx

theorem seven_floor_from_graphs (other : SevenRemaining sevenOpen) : SevenFloor :=
  seven_floor_from_leaves fineCovered other candidate_leaves

theorem seven_floor : SevenFloor := by
  apply seven_floor_from_graphs
  intro m hm
  simp [sevenOpen] at hm

end Morse8
"""
    (out/'SeptetCatalogue.lean').write_text(text)
    return shards + [dict(module='SeptetCatalogue',records=leaves,scope='seven_routing')]


def candidate_replay():
    return """set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem candidate_only (n : ℕ) (hn : n ≤ 8) (row : ℕ × ℕ) (hr : row ∈ catalogue n)
    (ht : row.1 ∉ rankRows.map Prod.fst)
    (hd : row.1 ∉ highDegreeRows.map Prod.fst)
    (hw : row.1 ∉ stressRoots.map Stress.mask)
    (hg : row.1 ∉ gramRoots.map GramStress.mask)
    (hf : row.1 ∉ fineRoots.map Envelope.mask)
    (hp : row.1 ∉ eightProjected) (hc : row.1 ∉ eightCells) :
    row.1 = 390 := by
  have cover : (catalogue n).all (fun r => decide (r.1 = 390 ∨
      r.1 ∈ rankRows.map Prod.fst ∨ r.1 ∈ highDegreeRows.map Prod.fst ∨
      r.1 ∈ stressRoots.map Stress.mask ∨ r.1 ∈ gramRoots.map GramStress.mask ∨
      r.1 ∈ fineRoots.map Envelope.mask ∨ r.1 ∈ eightProjected ∨ r.1 ∈ eightCells)) = true := by
    interval_cases n <;> decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp cover row hr) with h|h|h|h|h|h|h|h
  · exact h
  · exact (ht h).elim
  · exact (hd h).elim
  · exact (hw h).elim
  · exact (hg h).elim
  · exact (hf h).elim
  · exact (hp h).elim
  · exact (hc h).elim

theorem remaining_of_graph_390 {B : Shape} {d : ℝ}
    {issued : ℕ → Shape → Prop} {excluded : Shape → Prop}
    (candidate : ∀ X, Physical 390 X → Localized X B d) : RemainingFor issued excluded B d := by
  intro X hf hs hu hx p row hr he ht hd hw hg hfin hp hc _
  have hm := candidate_only _ (weak_budget X hf hu) row hr ht hd hw hg hfin hp hc
  rw [hm] at he
  exact Or.inr ⟨hm,(candidate _ (physical_of_rename hf hs hu hx p he)).of_relabel⟩

"""


def candidate_result():
    return """theorem graph_390 (X : Shape) (h : Physical 390 X) :
    Localized X (reference centreLarger) limitsLarger.distance :=
  graph_390_from_floor seven_floor X h

theorem candidate_closed {issued : ℕ → Shape → Prop} {excluded : Shape → Prop} :
    RemainingFor issued excluded (reference centreLarger) limitsLarger.distance :=
  remaining_of_graph_390 graph_390

theorem unique_unconditional :
    GlobalMinimizer E criticalPoint ∧ ∀ X, GlobalMinimizer E X ↔ congruent X criticalPoint :=
  unique_if_closed (candidate_closed (issued := Issued) (excluded := Excluded))

"""


def joint_result(out, stars):
    from orbit_data import excluded_octets
    cases = [(m, f"degree_excluded seven_floor (m := {m}) (i := {i}) (by decide +kernel)") for m,i in stars]
    cases.extend((g['mask'],f"graph_{g['mask']}_from_floor seven_floor")
                 for g in excluded_octets() if g.get('retained'))
    proofs = ''.join(f"""theorem graph_{m} (X : Shape) (h : Physical {m} X) : False :=
  {proof} X h

""" for m,proof in cases)
    (out/'CombinedResult.lean').write_text("""import Orbit8_390
import Result
import Conjectures.MorseAnd2DLJ.Morse8Lean.LocalizedBox
import SeptetCatalogue
namespace Morse8
open GeneralRigidityUniqueness

""" + proofs + candidate_replay() + """theorem unique_if_closed
    (replay : Remaining (reference centreLarger) limitsLarger.distance) :
    GlobalMinimizer E criticalPoint ∧ ∀ X, GlobalMinimizer E X ↔ congruent X criticalPoint :=
  unique_with_floor seven_floor replay

theorem unique_from_seven_cases (other : SevenRemaining sevenOpen)
    (leaves : SevenLeaves sevenCandidate chart7)
    (replay : Remaining (reference centreLarger) limitsLarger.distance) :
    GlobalMinimizer E criticalPoint ∧ ∀ X, GlobalMinimizer E X ↔ congruent X criticalPoint :=
  unique_with_floor (seven_floor_from_leaves fineCovered other leaves) replay

theorem unique_from_remaining_graphs (other : SevenRemaining sevenOpen)
    (replay : Remaining (reference centreLarger) limitsLarger.distance) :
    GlobalMinimizer E criticalPoint ∧ ∀ X, GlobalMinimizer E X ↔ congruent X criticalPoint :=
  unique_with_floor (seven_floor_from_graphs other) replay

""" + candidate_result() + """end Morse8
""")
    return dict(module="CombinedResult",records=0,scope='assembly')
