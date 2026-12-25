module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65533_00000 : formula65533.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65533_00001 : formula65533.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65533_0000 : formula65533.low.low.low.low.nonneg = true :=
  Tree.join formula65533.low.low.low.low checked65533_00000 checked65533_00001
private theorem checked65533_00010 : formula65533.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65533_00011 : formula65533.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65533_0001 : formula65533.low.low.low.high.nonneg = true :=
  Tree.join formula65533.low.low.low.high checked65533_00010 checked65533_00011
private theorem checked65533_000 : formula65533.low.low.low.nonneg = true :=
  Tree.join formula65533.low.low.low checked65533_0000 checked65533_0001
private theorem checked65533_00100 : formula65533.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65533_00101 : formula65533.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65533_0010 : formula65533.low.low.high.low.nonneg = true :=
  Tree.join formula65533.low.low.high.low checked65533_00100 checked65533_00101
private theorem checked65533_00110 : formula65533.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65533_00111 : formula65533.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65533_0011 : formula65533.low.low.high.high.nonneg = true :=
  Tree.join formula65533.low.low.high.high checked65533_00110 checked65533_00111
private theorem checked65533_001 : formula65533.low.low.high.nonneg = true :=
  Tree.join formula65533.low.low.high checked65533_0010 checked65533_0011
theorem checked65533_00 : formula65533.low.low.nonneg = true :=
  Tree.join formula65533.low.low checked65533_000 checked65533_001
