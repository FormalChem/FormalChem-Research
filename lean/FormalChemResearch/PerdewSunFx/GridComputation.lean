module

public import FormalChemResearch.PerdewSunFx.GridBound

public import FormalChemResearch.PerdewSunFx.CompactDot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Axis Lanes

/-- Factorial quotients avoid expanding the Pascal recurrence when
evaluating the integer transform of a power series. -/
@[expose] def fastWeight (i k : ℕ) : ℤ :=
  let d := 60-i
  let v := ((List.range (k+1)).map fun r =>
    (comb i r:ℤ) * ((-1)^d * ((-1)^(d-(k-r)) * (comb d (k-r):ℤ)))).sum
  v * k.factorial * (60-k).factorial

private theorem range_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp

theorem fastWeight_eq (i k : ℕ) : fastWeight i k = weightNum i k := by
  simp only [fastWeight,comb_eq,weightNum,signedWeight,alternating]
  rw [range_eq]

@[expose] def projected (xs : List ℤ) (i : ℕ) :=
  contract 340 61 (read xs) (fastWeight i) / (2^21 * (60:ℕ).factorial : ℤ)

theorem projected_eq (xs : List ℤ) : projected xs = project xs := by
  funext i
  simp only [projected,contract_eq 340 61 (by decide) (by decide),fastWeight_eq,project,dotNum]

@[expose] def quickAngular (inv : Bool) (q : Edge) (k i : ℕ) :=
  (if inv then (-1:ℤ)^k else 1) * projected (imaginary q k) i

@[expose] def partialGrid (q : Edge) (inv : Bool) (j l : ℕ) :=
  contract 88 258 (fun k => read (storedColumn k) j) (fun k => quickAngular inv q k l) / 2^66

theorem partial_exact (q : Edge) (inv : Bool) {j : ℕ} (hj : j < 130) (l : ℕ) :
    partialGrid q inv j l = pre (columns inv q) j l := by
  rw [partialGrid,contract_eq 88 258 (by decide) (by decide),pre,shiftedDot]
  refine congrArg (fun z : ℤ => z / 2^66) ?_
  refine sum_congr rfl fun k hk => ?_
  simp only [Axis.read,matrix_read hj (mem_range.mp hk),Option.getD_some,quickAngular,
    projected_eq,columns]

@[expose] def gridEntry (p q : Edge) (inv : Bool) (i l : ℕ) :=
  contract 88 130 (fun j => projected (coefficients p j) i) (fun j => partialGrid q inv j l) / 2^62

theorem gridEntry_eq (p q : Edge) (inv : Bool) (i l : ℕ) :
    gridEntry p q inv i l = contractedGrid p q inv i l := by
  rw [gridEntry,contract_eq 88 130 (by decide) (by decide),contractedGrid,surface,shiftedDot]
  refine congrArg (fun z : ℤ => z / 2^62) ?_
  refine sum_congr rfl fun j hj => ?_
  rw [partial_exact q inv (mem_range.mp hj),projected_eq]
  rfl

end FormalChemResearch.PerdewSunFx.D128
