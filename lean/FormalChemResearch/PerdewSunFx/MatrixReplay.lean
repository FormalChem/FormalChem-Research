module

public import FormalChemResearch.PerdewSunFx.SlabCache
public import FormalChemResearch.PerdewSunFx.MatrixRows0
public import FormalChemResearch.PerdewSunFx.MatrixRows1
public import FormalChemResearch.PerdewSunFx.MatrixRows2
public import FormalChemResearch.PerdewSunFx.MatrixRows3

public section
namespace FormalChemResearch.PerdewSunFx.D128

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- The subsequent column checks bind every proposed integer to the
packed transform and independently check the magnitude limit. -/
@[expose] def table128 : List ℕ := matrixRows0 ++ matrixRows1 ++ matrixRows2 ++ matrixRows3

@[expose] def storedColumn (k : ℕ) :=
  let w := table128[k]?.getD 0
  (List.range 130).map fun j => (((w >>> (61*j)) % 2^61:ℕ):ℤ) - 2^60

@[expose] def testColumn (k : ℕ) :=
  (integerColumn k == storedColumn k) &&
    (storedColumn k).all fun z => decide (z.natAbs ≤ 10 * 2^56)

@[expose] def evaluateColumns (start count : ℕ) :=
  (List.range count).all fun k => testColumn (start+k)

theorem matrix_first : evaluateColumns 0 32 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128
