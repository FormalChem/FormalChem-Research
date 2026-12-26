module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_000000 : formula65535.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_000001 : formula65535.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_00000 : formula65535.low.low.low.low.low.nonneg = true :=
  Tree.join formula65535.low.low.low.low.low checked65535_000000 checked65535_000001
private theorem checked65535_000010 : formula65535.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_000011 : formula65535.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_00001 : formula65535.low.low.low.low.high.nonneg = true :=
  Tree.join formula65535.low.low.low.low.high checked65535_000010 checked65535_000011
private theorem checked65535_0000 : formula65535.low.low.low.low.nonneg = true :=
  Tree.join formula65535.low.low.low.low checked65535_00000 checked65535_00001
private theorem checked65535_000100 : formula65535.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_000101 : formula65535.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_00010 : formula65535.low.low.low.high.low.nonneg = true :=
  Tree.join formula65535.low.low.low.high.low checked65535_000100 checked65535_000101
private theorem checked65535_000110 : formula65535.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_000111 : formula65535.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_00011 : formula65535.low.low.low.high.high.nonneg = true :=
  Tree.join formula65535.low.low.low.high.high checked65535_000110 checked65535_000111
private theorem checked65535_0001 : formula65535.low.low.low.high.nonneg = true :=
  Tree.join formula65535.low.low.low.high checked65535_00010 checked65535_00011
theorem checked65535_000 : formula65535.low.low.low.nonneg = true :=
  Tree.join formula65535.low.low.low checked65535_0000 checked65535_0001
