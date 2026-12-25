module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65533_01000 : formula65533.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65533_01001 : formula65533.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65533_0100 : formula65533.low.high.low.low.nonneg = true :=
  Tree.join formula65533.low.high.low.low checked65533_01000 checked65533_01001
private theorem checked65533_01010 : formula65533.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65533_01011 : formula65533.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65533_0101 : formula65533.low.high.low.high.nonneg = true :=
  Tree.join formula65533.low.high.low.high checked65533_01010 checked65533_01011
private theorem checked65533_010 : formula65533.low.high.low.nonneg = true :=
  Tree.join formula65533.low.high.low checked65533_0100 checked65533_0101
private theorem checked65533_01100 : formula65533.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65533_01101 : formula65533.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65533_0110 : formula65533.low.high.high.low.nonneg = true :=
  Tree.join formula65533.low.high.high.low checked65533_01100 checked65533_01101
private theorem checked65533_01110 : formula65533.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65533_01111 : formula65533.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65533_0111 : formula65533.low.high.high.high.nonneg = true :=
  Tree.join formula65533.low.high.high.high checked65533_01110 checked65533_01111
private theorem checked65533_011 : formula65533.low.high.high.nonneg = true :=
  Tree.join formula65533.low.high.high checked65533_0110 checked65533_0111
theorem checked65533_01 : formula65533.low.high.nonneg = true :=
  Tree.join formula65533.low.high checked65533_010 checked65533_011
