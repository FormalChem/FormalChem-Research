import Conjectures.FancherHorowitz.FixedWDAndSI1.PairCoverage

namespace FancherHorowitz.FixedWDAndSI1.Cycle6

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def graph (u v : Fin 6) : Prop :=
  (u, v) ∈ ([(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (4, 0), (4, 5), (5, 0)] : List (Fin 6 × Fin 6))

instance : DecidableRel graph := fun u v => by unfold graph; infer_instance

def rows : Rows 6 := fun r =>
  (#v[
    [#v[0, 2, 3, 4, 0, 0], #v[0, 2, 3, 4, 5, 0], #v[0, 2, 4, 4, 0, 0], #v[0, 2, 4, 4, 5, 0]],
    [#v[1, 1, 3, 4, 0, 0], #v[1, 1, 3, 4, 5, 0], #v[1, 1, 4, 4, 0, 0], #v[1, 1, 4, 4, 5, 0]],
    [#v[1, 2, 2, 4, 0, 0], #v[1, 2, 2, 4, 5, 0], #v[2, 2, 2, 4, 0, 0], #v[2, 2, 2, 4, 5, 0]],
    [#v[1, 2, 3, 3, 0, 0], #v[1, 2, 3, 3, 5, 0], #v[2, 2, 3, 3, 0, 0], #v[2, 2, 3, 3, 5, 0]],
    [#v[1, 2, 3, 4, 4, 0], #v[1, 2, 4, 4, 4, 0], #v[2, 2, 3, 4, 4, 0], #v[2, 2, 4, 4, 4, 0]],
    [#v[1, 2, 3, 4, 5, 5], #v[1, 2, 4, 4, 5, 5], #v[2, 2, 3, 4, 5, 5], #v[2, 2, 4, 4, 5, 5]]]).get r

theorem valid : rows.Valid graph := by decide +kernel

theorem exhaustive : ∀ r, Rows.search graph r = rows r := by decide +kernel

theorem distinct : rows.Distinct := by decide +kernel

private theorem positive : ∀ r, 0 < (rows r).length := by decide +kernel

-- Root indices and signed normals are ordered lexicographically by the family.
private def indices : Vector ℕ 6 :=
  #v[0x33221100, 0x33221100, 0x31203120, 0x31203120, 0x31312020, 0x31312020]

private def normals : Vector (Vector ℕ 6) 6 :=
  #v[
    #v[0x33333333, 0x24242424, 0x33333333, 0x33333333, 0x33333333, 0x33333333],
    #v[0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333],
    #v[0x33333333, 0x33333333, 0x33333333, 0x22224444, 0x33333333, 0x33333333],
    #v[0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333],
    #v[0x22442244, 0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333],
    #v[0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333, 0x33333333]]

def index (k : Fin 8) : rows.Index := rows.indexAt positive indices k.val

def normal (k : Fin 8) := normalAt normals k.val

def family (k : Fin 8) := rows.family valid (index k)

theorem increasing : StrictMono (fun k => rows.rank (index k)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

theorem margins : ∀ r, rows.Margins index normal r := by
  intro r
  fin_cases r <;> decide +kernel

theorem certified (k : Fin 8) : IntegerDominates (family k) (normal k) :=
  rows.integerDominates index normal valid exhaustive margins k

theorem dominant (k : Fin 8) : IsDominant graph (family k) :=
  (certified k).isDominant

-- Every pair rejected in the count has a verified replacement.
private def replacements : Replacements 6 :=
  #v[
    #v[0, 0, 0, 0, 0, 0],
    #v[0x33231303322203023103110112201000, 0, 0, 0, 0, 0],
    #v[0x33233121322230201303110112021000, 0x33233121322230201303110112021000, 0, 0, 0, 0],
    #v[0x33233121322230201303110112021000, 0x33233121322230201303110112021000, 0x33231303322203023103110112201000, 0, 0, 0],
    #v[0x33322322313021201312030211100100, 0x33322322313021201312030211100100, 0x33321312232203023130111021200100, 0x33321312232203023130111021200100, 0, 0],
    #v[0x33322322313021201312030211100100, 0x33322322313021201312030211100100, 0x33321312232203023130111021200100, 0x33321312232203023130111021200100, 0x33231303322203023103110112201000, 0]]

private theorem pairChecks : ∀ r, rows.PairChecks positive replacements r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem count : (rows.candidates positive replacements).length = 8 := by
  decide +kernel

theorem injective : Function.Injective family := by
  intro i j h
  exact increasing.injective (congrArg rows.rank (rows.family_injective valid distinct h))

theorem cover (σ : TreeFamily graph) :
    IsUniquelyConstructable graph σ ↔ ∃ k, family k = σ :=
  rows.cover positive replacements valid exhaustive distinct pairChecks index increasing
    dominant count σ

theorem si1 : CertifiedSI1 graph 8 :=
  certifiedSI1_of_cover injective certified cover

end FancherHorowitz.FixedWDAndSI1.Cycle6
