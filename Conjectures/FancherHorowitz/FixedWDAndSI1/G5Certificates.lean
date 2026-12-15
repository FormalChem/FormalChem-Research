import Conjectures.FancherHorowitz.FixedWDAndSI1.PairCoverage

namespace FancherHorowitz.FixedWDAndSI1.G5

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def rows : Rows 5 := fun r =>
  (#v[
    [#v[0, 3, 4, 0, 1]],
    [#v[1, 1, 4, 0, 1], #v[1, 1, 4, 4, 1], #v[2, 1, 4, 0, 1], #v[2, 1, 4, 4, 1]],
    [#v[1, 2, 2, 0, 1], #v[1, 2, 2, 4, 1], #v[2, 2, 2, 0, 1], #v[2, 2, 2, 4, 1], #v[2, 3, 2, 0, 1]],
    [#v[1, 3, 4, 3, 1], #v[2, 3, 4, 3, 1]],
    [#v[1, 2, 4, 0, 4], #v[1, 2, 4, 4, 4], #v[1, 3, 4, 4, 4], #v[2, 2, 4, 0, 4], #v[2, 2, 4, 4, 4], #v[2, 3, 4, 0, 4], #v[2, 3, 4, 4, 4]]]).get r

theorem valid : rows.Valid G_n5 := by decide +kernel

theorem exhaustive : ∀ r, Rows.search G_n5 r = rows r := by decide +kernel

theorem distinct : rows.Distinct := by decide +kernel

private theorem positive : ∀ r, 0 < (rows r).length := by decide +kernel

-- Root indices and signed normals are ordered lexicographically by the family.
private def indices : Vector ℕ 5 :=
  #v[0x0, 0x333221110000, 0x433424114400, 0x111110000000, 0x664532215220]

private def normals : Vector (Vector ℕ 5) 5 :=
  #v[
    #v[0x333333333333, 0x222224444564, 0x333333333333, 0x333333333333, 0x333333333333],
    #v[0x333333333333, 0x333333333333, 0x124240241013, 0x333333333333, 0x333333333333],
    #v[0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333],
    #v[0x212442225444, 0x333333333333, 0x333333333333, 0x333333333333, 0x333333333333],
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

theorem dominant (k : Fin 12) : IsDominant G_n5 (family k) :=
  (certified k).isDominant

-- Every pair rejected in the count has a verified replacement.
private def replacements : Replacements 5 :=
  #v[
    #v[0, 0, 0, 0, 0],
    #v[0x30201000, 0, 0, 0, 0],
    #v[0x4030201000, 0x4342414033231303322203023103110112201000, 0, 0, 0],
    #v[0x1000, 0x1312030211100100, 0x14131203020411100100, 0, 0],
    #v[0x60504030201000, 0x63532322625222504333130342320302615121204103110112301000, 0x6463442314544434140453433313035242320302246114212022410311015012301000, 0x6121515041113101602040103000, 0]]

private theorem pairChecks : ∀ r, rows.PairChecks positive replacements r := by
  intro r
  fin_cases r <;> decide +kernel

private theorem count : (rows.candidates positive replacements).length = 12 := by
  decide +kernel

theorem injective : Function.Injective family := by
  intro i j h
  exact increasing.injective (congrArg rows.rank (rows.family_injective valid distinct h))

theorem cover (σ : TreeFamily G_n5) :
    IsUniquelyConstructable G_n5 σ ↔ ∃ k, family k = σ :=
  rows.cover positive replacements valid exhaustive distinct pairChecks index increasing
    dominant count σ

theorem si1 : CertifiedSI1 G_n5 12 :=
  certifiedSI1_of_cover injective certified cover

end FancherHorowitz.FixedWDAndSI1.G5
