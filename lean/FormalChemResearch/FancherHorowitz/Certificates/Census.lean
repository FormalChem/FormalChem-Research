module

public import Mathlib.Data.List.Basic

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Census

/- Each bit position names one labelled loopless graph, indexed by
its twenty adjacency bits. A mask is a predicate on the entire census. -/
def vertices := List.range 5
def arcs := vertices.flatMap fun a => (vertices.erase a).map (a, ·)

def ones : Nat → Nat
  | 0 => 1
  | k+1 => let x := ones k; x + x * (x+1)

def allGraphs := ones 20

/-- Alternating zero and one blocks of width 2^i. -/
def bit (i : Nat) := allGraphs / (ones i + 2) * (ones i + 1)

def present (a b : Nat) := bit (arcs.idxOf (a,b))

def crosses (s : Nat) := arcs.foldl (fun m (a,b) =>
  if s.testBit a && !s.testBit b then m ||| present a b else m) 0

def strong := (List.range 30).foldl (fun m i => m &&& crosses (i+1)) allGraphs

/-- At least k of the first n arcs are selected. -/
def atLeast : Nat → Nat → Nat
  | _, 0 => allGraphs
  | 0, _+1 => 0
  | n+1, k+1 => atLeast n (k+1) ||| (bit n &&& atLeast n k)

def sparse := strong &&& (allGraphs ^^^ atLeast 20 9)

def fixed (p : List Nat) := arcs.foldl (fun m (a,b) =>
  m &&& (allGraphs ^^^ (present a b ^^^ present (p[a]?.getD a) (p[b]?.getD b)))) sparse

/-- Sum adjacent blocks in parallel, then sum the 64-bit lanes by reduction
modulo 2^64-1. The total number of bits is smaller than that modulus. -/
def count (x : Nat) :=
  ((List.range 6).foldl (fun y i =>
    let low := allGraphs ^^^ bit i
    (y &&& low) + ((y >>> (2^i)) &&& low)) x) % ones 6

def fixedCounts :=
  [count sparse, count (fixed [1,0,2,3,4]), count (fixed [1,0,3,2,4]),
   count (fixed [1,2,0,3,4]), count (fixed [1,2,0,4,3]),
   count (fixed [1,2,3,0,4]), count (fixed [1,2,3,4,0])]

def burnside (counts : List Nat) :=
  ((counts.zipWith (· * ·) [1,10,15,20,20,30,24]).sum / 120)

set_option maxHeartbeats 2000000 in
theorem labelled_and_orbits : fixedCounts = [34059,183,39,6,0,1,4] ∧
    burnside fixedCounts = 306 := by
  decide +kernel


def threshold : List Nat → Nat → Nat
  | _, 0 => allGraphs
  | [], _+1 => 0
  | x :: xs, k+1 => threshold xs (k+1) ||| (x &&& threshold xs k)

def large := threshold (vertices.map fun a =>
  threshold ((vertices.erase a).map fun b => present a b ||| present b a) 3) 4

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: xs => let t := subsets xs; t ++ t.map (a :: ·)

/-- Violation of the local rank bound for some nonempty B ⊆ A.
There may be at most |A|+|B|-2 arcs from B to A. -/
def singular := ((subsets vertices).erase []).foldl (fun acc A =>
  ((subsets A).erase []).foldl (fun m B =>
    let k := A.length + B.length - 1
    let tests := B.flatMap fun a => (A.erase a).map (present a)
    if k > 8 || k > tests.length then m else m ||| threshold tests k) acc) 0

def orbits (m : Nat) := burnside
  [count (sparse &&& m), count (fixed [1,0,2,3,4] &&& m), count (fixed [1,0,3,2,4] &&& m),
   count (fixed [1,2,0,3,4] &&& m), count (fixed [1,2,0,4,3] &&& m),
   count (fixed [1,2,3,0,4] &&& m), count (fixed [1,2,3,4,0] &&& m)]

set_option maxHeartbeats 5000000 in
theorem split_counts : orbits large = 72 ∧ orbits (large &&& singular) = 10 ∧
    orbits (large &&& (allGraphs ^^^ singular)) = 62 := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.Census
