module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65533_10000 : formula65533.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65533_10001 : formula65533.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65533_1000 : formula65533.high.low.low.low.nonneg = true :=
  Tree.join formula65533.high.low.low.low checked65533_10000 checked65533_10001
private theorem checked65533_10010 : formula65533.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65533_10011 : formula65533.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65533_1001 : formula65533.high.low.low.high.nonneg = true :=
  Tree.join formula65533.high.low.low.high checked65533_10010 checked65533_10011
private theorem checked65533_100 : formula65533.high.low.low.nonneg = true :=
  Tree.join formula65533.high.low.low checked65533_1000 checked65533_1001
private theorem checked65533_10100 : formula65533.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65533_10101 : formula65533.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65533_1010 : formula65533.high.low.high.low.nonneg = true :=
  Tree.join formula65533.high.low.high.low checked65533_10100 checked65533_10101
private theorem checked65533_10110 : formula65533.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65533_10111 : formula65533.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65533_1011 : formula65533.high.low.high.high.nonneg = true :=
  Tree.join formula65533.high.low.high.high checked65533_10110 checked65533_10111
private theorem checked65533_101 : formula65533.high.low.high.nonneg = true :=
  Tree.join formula65533.high.low.high checked65533_1010 checked65533_1011
theorem checked65533_10 : formula65533.high.low.nonneg = true :=
  Tree.join formula65533.high.low checked65533_100 checked65533_101
