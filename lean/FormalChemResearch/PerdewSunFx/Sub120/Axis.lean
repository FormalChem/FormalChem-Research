module

public import FormalChemResearch.PerdewSunFx.Sub120.Secant

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Samples

/-- Four coordinates per row. Zero denotes a branching point without a bound. -/
@[expose] def p₀ (w : ℕ) := (w-1) / 2^120
@[expose] def p₁ (w : ℕ) := (w-1) / 2^80 % 2^40
@[expose] def z₀ (w : ℕ) : ℤ := ((w-1) / 2^40 % 2^40:ℕ) - (2:ℤ)^39
@[expose] def z₁ (w : ℕ) : ℤ := ((w-1) % 2^40:ℕ) - (2:ℤ)^39

inductive Axis where
  | empty
  | branch (word : ℕ) (lo hi : Axis)

@[expose] def readAxis : ℕ → List ℕ → Axis × List ℕ
  | 0, ws => (.empty,ws)
  | _+1, [] => (.empty,[])
  | n+1, w :: ws =>
    if w = 0 then (.empty,ws) else
      let a := readAxis n ws
      let b := readAxis n a.2
      (.branch (w-1) a.1 b.1,b.2)

@[expose] def parseAxis (ws : List ℕ) := (readAxis 20 ws).1

@[expose] def bounds (f : ℕ → ℕ → ℕ → Bool) : Axis → ℕ → ℕ → Bool
  | .empty, _, _ => true
  | .branch w a b, i, h =>
    (w == 0 || f w i h) && bounds f a i (h/2) && bounds f b (i+h/2) (h/2)

@[expose] def chords (ms : Modes) (ax : Axis) :=
  bounds (fun w i h => chordOK blocks.flatten i h ms (z₀ w) (z₁ w)) ax 0 262144

end FormalChemResearch.PerdewSunFx.Sub120
