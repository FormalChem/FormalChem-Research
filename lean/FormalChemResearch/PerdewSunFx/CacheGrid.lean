module

public import FormalChemResearch.PerdewSunFx.GridTransfer

public import FormalChemResearch.PerdewSunFx.Mid0
public import FormalChemResearch.PerdewSunFx.Mid1
public import FormalChemResearch.PerdewSunFx.RCache

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

@[expose] def rowsAt (j : ℕ) (inv : Bool) := ((if inv then middle1 else middle0)[j]?).getD []

@[expose] def cached (i j : ℕ) (inv : Bool) : Table :=
  blockGrid (radialCache[i]?.getD []) (rowsAt j inv)

theorem rows_correct {j : ℕ} {q : Edge} (hq : angle[j]? = some q) (inv : Bool) :
    Correct 130 true (pre (columns inv q)) (rowsAt j inv) := by
  cases inv
  · obtain ⟨ys,hy,h⟩ := middle0_correct hq
    simpa only [rowsAt,Bool.false_eq_true,↓reduceIte,hy,Option.getD_some] using
      (show Correct 130 true (pre (columns false q)) ys from h)
  · obtain ⟨ys,hy,h⟩ := middle1_correct hq
    simpa only [rowsAt,↓reduceIte,hy,Option.getD_some] using
      (show Correct 130 true (pre (columns true q)) ys from h)

theorem x_correct {i : ℕ} {p : Edge} (hp : radial[i]? = some p) :
    Correct 130 false (radialPanel p) (radialCache[i]?.getD []) := by
  obtain ⟨xs,hx,h⟩ := radialCache_correct hp
  rw [hx,Option.getD_some]
  exact h

theorem cached_eq {i j : ℕ} {p q : Edge} (hp : radial[i]? = some p)
    (hq : angle[j]? = some q) (inv : Bool) {a b : ℕ} (ha : a < 61) (hb : b < 61) :
    cached i j inv a b = gridEntry p q inv a b :=
  block_eq (x_correct hp) (rows_correct hq inv) ha hb

theorem cached_base {i j : ℕ} {p q : Edge} (hp : radial[i]? = some p)
    (hq : angle[j]? = some q) (inv : Bool) :
    Same (baseGrid p q inv (cached i j inv)) (baseGrid p q inv (gridEntry p q inv)) :=
  residual_eq (x_correct hp) (rows_correct hq inv)

theorem cached_tree {i j : ℕ} {p q : Edge} (hp : radial[i]? = some p)
    (hq : angle[j]? = some q) (inv : Bool) (t : Tree) :
    signs inv t (root p q) (baseGrid p q inv (cached i j inv)) ↔
    signs inv t (root p q) (baseGrid p q inv (gridEntry p q inv)) := by
  have e := cached_base hp hq inv
  exact ⟨signs_transfer e,signs_transfer (fun a ha b hb => (e a ha b hb).symm)⟩

end Blocks

end FormalChemResearch.PerdewSunFx.D128
