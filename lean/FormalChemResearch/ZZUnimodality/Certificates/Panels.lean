module

public import Mathlib.Data.Rat.Defs

@[expose] public section
namespace FormalChemResearch.ZZ.Certificate

/-- Units are 1/100000. The two signed grid coordinates use offsets 12 and
100000 respectively. The low decimal digits store the full reserve first. -/
structure Box where
  nodes : Nat
  column : Nat
  row : Int
  merged : Bool
  pLo : Nat
  pHi : Nat
  xLo : Int
  xHi : Int
  full : Nat
  exposed : Nat

def unpack (n : Nat) : Box :=
  ⟨n / 10^41, n / 10^39 % 100, Int.ofNat (n / 10^37 % 100) - 12,
    n / 10^36 % 10 == 1, n / 10^30 % 1000000, n / 10^24 % 1000000,
    Int.ofNat (n / 10^18 % 1000000) - 100000, Int.ofNat (n / 10^12 % 1000000) - 100000,
    n % 1000000, n / 1000000 % 1000000⟩

structure Panel where
  tail : Bool
  lo : Nat
  hi : Nat
  cap : Nat
  cutoff : Nat
  columns : Nat
  rows : Nat
  data : List Nat

def Panel.cells (p : Panel) := p.data.map unpack

def valid (p : Panel) (b : Box) : Bool :=
  0 < b.nodes && b.nodes ≤ p.cutoff && b.column ≤ p.columns &&
  (!b.merged || p.tail) && b.pLo ≤ b.pHi && b.pHi ≤ 100000 &&
  b.xLo ≤ b.xHi && 0 < b.full

def checked (p : Panel) : Bool :=
  p.lo < p.hi && !p.data.isEmpty && p.data.all (fun n => valid p (unpack n))

theorem positive {p : Panel} (hp : checked p) {b : Box} (hb : b ∈ p.cells) :
    0 < b.full := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
  simp only [checked, Bool.and_eq_true, List.all_eq_true] at hp
  have h := hp.2 n hn
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end FormalChemResearch.ZZ.Certificate
