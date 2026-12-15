import Conjectures.FancherHorowitz.FixedWDAndSI1.PairCoverage

namespace FancherHorowitz.FixedWDAndSI1.H58

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def graph (u v : Fin 5) : Prop :=
  (u, v) ∈ ([(0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (3, 0), (3, 4), (4, 0)] : List (Fin 5 × Fin 5))

instance : DecidableRel graph := fun u v => by unfold graph; infer_instance

def rows : Rows 5 := fun r =>
  (#v[
    [#v[0, 2, 3, 0, 0], #v[0, 2, 3, 4, 0], #v[0, 4, 3, 0, 0], #v[0, 4, 3, 4, 0]],
    [#v[1, 1, 3, 0, 0], #v[1, 1, 3, 4, 0]],
    [#v[1, 2, 2, 0, 0], #v[1, 2, 2, 4, 0], #v[2, 2, 2, 0, 0], #v[2, 2, 2, 4, 0], #v[2, 4, 2, 0, 0], #v[2, 4, 2, 4, 0]],
    [#v[1, 2, 3, 3, 0], #v[2, 2, 3, 3, 0], #v[2, 4, 3, 3, 0]],
    [#v[1, 2, 3, 4, 4], #v[1, 4, 3, 0, 4], #v[1, 4, 3, 4, 4], #v[2, 2, 3, 4, 4], #v[2, 4, 3, 4, 4]]]).get r

theorem valid : rows.Valid graph := by decide +kernel

theorem exhaustive : ∀ r, Rows.search graph r = rows r := by decide +kernel

theorem distinct : rows.Distinct := by decide +kernel

private theorem positive : ∀ r, 0 < (rows r).length := by decide +kernel

-- Root indices and signed normals are ordered lexicographically by the family.
private def indices : Vector ℕ 5 :=
  #v[0x333222110000, 0x111000110000, 0x551440312200, 0x220220101100, 0x422411303110]

private def normals : Vector (Vector ℕ 5) 5 :=
  #v[
    #v[0x333333333333, 0x245135242244, 0x333333333333, 0x333333333333, 0x333333333333],
    #v[0x333333333333, 0x333333333333, 0x212222444445, 0x333333333333, 0x333333333333],
    #v[0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333],
    #v[0x222444224654, 0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333],
    #v[0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333]]

def index (k : Fin 12) : rows.Index := rows.indexAt positive indices k.val

def normal (k : Fin 12) := normalAt normals k.val

def family (k : Fin 12) := rows.family valid (index k)

theorem increasing : StrictMono (fun k => rows.rank (index k)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

theorem margins : ∀ r, rows.Margins index normal r := by
  intro r
  fin_cases r <;> decide +kernel

theorem certified (k : Fin 12) : IntegerDominates (family k) (normal k) :=
  rows.integerDominates index normal valid exhaustive margins k

theorem dominant (k : Fin 12) : IsDominant graph (family k) :=
  (certified k).isDominant

-- Every pair rejected in the count has a verified replacement.
private def replacements : Replacements 5 :=
  #v[
    #v[0, 0, 0, 0, 0],
    #v[0x1303110112021000, 0, 0, 0, 0],
    #v[0x534333235242232251233121324030201303110112021000, 0x514150403121302011011000, 0, 0, 0],
    #v[0x232213122120111003020100, 0x212011100100, 0x252415140504232213120302212011100100, 0, 0],
    #v[0x4342333241403130231303022212021021110100, 0x41403130211120100100, 0x454435340504434233320302251505042111241404122010231331300100, 0x423202413101220220121110213000, 0]]

private theorem pairChecks : ∀ r, rows.PairChecks positive replacements r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem count : (rows.candidates positive replacements).length = 12 := by
  decide +kernel

theorem injective : Function.Injective family := by
  intro i j h
  exact increasing.injective (congrArg rows.rank (rows.family_injective valid distinct h))

theorem cover (σ : TreeFamily graph) :
    IsUniquelyConstructable graph σ ↔ ∃ k, family k = σ :=
  rows.cover positive replacements valid exhaustive distinct pairChecks index increasing
    dominant count σ

theorem si1 : CertifiedSI1 graph 12 :=
  certifiedSI1_of_cover injective certified cover

end FancherHorowitz.FixedWDAndSI1.H58
