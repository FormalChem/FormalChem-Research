module

public import FormalChemResearch.RefinedBMV.Tail.Scale
public import FormalChemResearch.RefinedBMV.Tail.Uniqueness
public import FormalChemResearch.RefinedBMV.Tail.Closed0
public import FormalChemResearch.RefinedBMV.Tail.Closed1
public import FormalChemResearch.RefinedBMV.Tail.Closed2
public import FormalChemResearch.RefinedBMV.Tail.Closed3
public import FormalChemResearch.RefinedBMV.Tail.Closed4
public import FormalChemResearch.RefinedBMV.Tail.Closed5
public import FormalChemResearch.RefinedBMV.Tail.Support00
public import FormalChemResearch.RefinedBMV.Tail.Support01
public import FormalChemResearch.RefinedBMV.Tail.Support02
public import FormalChemResearch.RefinedBMV.Tail.Support03
public import FormalChemResearch.RefinedBMV.Tail.Support04
public import FormalChemResearch.RefinedBMV.Tail.Support05
public import FormalChemResearch.RefinedBMV.Tail.Support10
public import FormalChemResearch.RefinedBMV.Tail.Support11
public import FormalChemResearch.RefinedBMV.Tail.Support12
public import FormalChemResearch.RefinedBMV.Tail.Support13
public import FormalChemResearch.RefinedBMV.Tail.Support14
public import FormalChemResearch.RefinedBMV.Tail.Support15
public import FormalChemResearch.RefinedBMV.Tail.Support20
public import FormalChemResearch.RefinedBMV.Tail.Support21
public import FormalChemResearch.RefinedBMV.Tail.Support22
public import FormalChemResearch.RefinedBMV.Tail.Support23
public import FormalChemResearch.RefinedBMV.Tail.Support24
public import FormalChemResearch.RefinedBMV.Tail.Support25
public import FormalChemResearch.RefinedBMV.Tail.Support30
public import FormalChemResearch.RefinedBMV.Tail.Support31
public import FormalChemResearch.RefinedBMV.Tail.Support32
public import FormalChemResearch.RefinedBMV.Tail.Support33
public import FormalChemResearch.RefinedBMV.Tail.Support34
public import FormalChemResearch.RefinedBMV.Tail.Support35

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

theorem units {n : ℕ} (hn : 51 ≤ n) {q : Fin 7} (hq : 4 ≤ q) (i : Fin 6) :
    ClearedBound n q i := by
  fin_cases q <;> norm_num at hq
  · fin_cases i
    · exact Unit.Row0.close5 hn
    · exact Unit.Row1.close5 hn
    · exact Unit.Row2.close5 hn
    · exact Unit.Row3.close5 hn
    · exact Unit.Row4.close5 hn
    · exact Unit.Row5.close5 hn
  · fin_cases i
    · exact Unit.Row0.close6 hn
    · exact Unit.Row1.close6 hn
    · exact Unit.Row2.close6 hn
    · exact Unit.Row3.close6 hn
    · exact Unit.Row4.close6 hn
    · exact Unit.Row5.close6 hn
  · fin_cases i
    · exact Unit.Row0.close7 hn
    · exact Unit.Row1.close7 hn
    · exact Unit.Row2.close7 hn
    · exact Unit.Row3.close7 hn
    · exact Unit.Row4.close7 hn
    · exact Unit.Row5.close7 hn

structure InnerBounds : Prop where
  bound00 : Inside rates0 panel00Y panel00 (tailMoves (moves 0 0))
  bound01 : Inside rates0 panel01Y panel01 (tailMoves (moves 0 1))
  bound02 : Inside rates0 panel02Y panel02 (tailMoves (moves 0 2))
  bound03 : Inside rates4 panel03Y panel03 (tailMoves (moves 0 3))
  bound04 : Inside rates4 panel04Y panel04 (tailMoves (moves 0 4))
  bound05 : Inside rates5 panel05Y panel05 (tailMoves (moves 0 5))
  bound10 : Inside rates0 panel10Y panel10 (tailMoves (moves 1 0))
  bound11 : Inside rates0 panel11Y panel11 (tailMoves (moves 1 1))
  bound12 : Inside rates0 panel12Y panel12 (tailMoves (moves 1 2))
  bound13 : Inside rates4 panel13Y panel13 (tailMoves (moves 1 3))
  bound14 : Inside rates4 panel14Y panel14 (tailMoves (moves 1 4))
  bound15 : Inside rates5 panel15Y panel15 (tailMoves (moves 1 5))
  bound20 : Inside rates6 panel20Y panel20 (tailMoves (moves 2 0))
  bound21 : Inside rates6 panel21Y panel21 (tailMoves (moves 2 1))
  bound22 : Inside rates6 panel22Y panel22 (tailMoves (moves 2 2))
  bound23 : Inside rates10 panel23Y panel23 (tailMoves (moves 2 3))
  bound24 : Inside rates10 panel24Y panel24 (tailMoves (moves 2 4))
  bound25 : Inside rates11 panel25Y panel25 (tailMoves (moves 2 5))
  bound30 : Inside rates6 panel30Y panel30 (tailMoves (moves 3 0))
  bound31 : Inside rates6 panel31Y panel31 (tailMoves (moves 3 1))
  bound32 : Inside rates6 panel32Y panel32 (tailMoves (moves 3 2))
  bound33 : Inside rates10 panel33Y panel33 (tailMoves (moves 3 3))
  bound34 : Inside rates10 panel34Y panel34 (tailMoves (moves 3 4))
  bound35 : Inside rates11 panel35Y panel35 (tailMoves (moves 3 5))

theorem nonunit (h : InnerBounds) {n : ℕ} (hn : 51 ≤ n) {q : Fin 7} (hq : q < 4) (i : Fin 6) :
    ClearedBound n q i := by
  fin_cases q <;> norm_num at hq
  · fin_cases i
    · exact panel00_sound (with_boundary panel00_matches panel00_covered h.bound00) hn
    · exact panel01_sound (with_boundary panel01_matches panel01_covered h.bound01) hn
    · exact panel02_sound (with_boundary panel02_matches panel02_covered h.bound02) hn
    · exact panel03_sound (with_boundary panel03_matches panel03_covered h.bound03) hn
    · exact panel04_sound (with_boundary panel04_matches panel04_covered h.bound04) hn
    · exact panel05_sound (with_boundary panel05_matches panel05_covered h.bound05) hn
  · fin_cases i
    · exact panel10_sound (with_boundary panel10_matches panel10_covered h.bound10) hn
    · exact panel11_sound (with_boundary panel11_matches panel11_covered h.bound11) hn
    · exact panel12_sound (with_boundary panel12_matches panel12_covered h.bound12) hn
    · exact panel13_sound (with_boundary panel13_matches panel13_covered h.bound13) hn
    · exact panel14_sound (with_boundary panel14_matches panel14_covered h.bound14) hn
    · exact panel15_sound (with_boundary panel15_matches panel15_covered h.bound15) hn
  · fin_cases i
    · exact panel20_sound (with_boundary panel20_matches panel20_covered h.bound20) hn
    · exact panel21_sound (with_boundary panel21_matches panel21_covered h.bound21) hn
    · exact panel22_sound (with_boundary panel22_matches panel22_covered h.bound22) hn
    · exact panel23_sound (with_boundary panel23_matches panel23_covered h.bound23) hn
    · exact panel24_sound (with_boundary panel24_matches panel24_covered h.bound24) hn
    · exact panel25_sound (with_boundary panel25_matches panel25_covered h.bound25) hn
  · fin_cases i
    · exact panel30_sound (with_boundary panel30_matches panel30_covered h.bound30) hn
    · exact panel31_sound (with_boundary panel31_matches panel31_covered h.bound31) hn
    · exact panel32_sound (with_boundary panel32_matches panel32_covered h.bound32) hn
    · exact panel33_sound (with_boundary panel33_matches panel33_covered h.bound33) hn
    · exact panel34_sound (with_boundary panel34_matches panel34_covered h.bound34) hn
    · exact panel35_sound (with_boundary panel35_matches panel35_covered h.bound35) hn

theorem charts (h : InnerBounds) {n : ℕ} (hn : 51 ≤ n) (q : Fin 7) (i : Fin 6) :
    ClearedBound n q i := by
  rcases lt_or_ge q 4 with he|he
  · exact nonunit h hn he i
  · exact units hn he i

end FormalChemResearch.RefinedBMV.Sweep
