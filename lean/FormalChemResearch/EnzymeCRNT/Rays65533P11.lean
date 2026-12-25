module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65533_11000 : formula65533.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65533_11001 : formula65533.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65533_1100 : formula65533.high.high.low.low.nonneg = true :=
  Tree.join formula65533.high.high.low.low checked65533_11000 checked65533_11001
private theorem checked65533_11010 : formula65533.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65533_11011 : formula65533.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65533_1101 : formula65533.high.high.low.high.nonneg = true :=
  Tree.join formula65533.high.high.low.high checked65533_11010 checked65533_11011
private theorem checked65533_110 : formula65533.high.high.low.nonneg = true :=
  Tree.join formula65533.high.high.low checked65533_1100 checked65533_1101
private theorem checked65533_11100 : formula65533.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65533_11101 : formula65533.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65533_1110 : formula65533.high.high.high.low.nonneg = true :=
  Tree.join formula65533.high.high.high.low checked65533_11100 checked65533_11101
private theorem checked65533_11110 : formula65533.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65533_11111 : formula65533.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65533_1111 : formula65533.high.high.high.high.nonneg = true :=
  Tree.join formula65533.high.high.high.high checked65533_11110 checked65533_11111
private theorem checked65533_111 : formula65533.high.high.high.nonneg = true :=
  Tree.join formula65533.high.high.high checked65533_1110 checked65533_1111
theorem checked65533_11 : formula65533.high.high.nonneg = true :=
  Tree.join formula65533.high.high checked65533_110 checked65533_111
