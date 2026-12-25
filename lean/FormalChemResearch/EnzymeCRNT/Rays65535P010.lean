module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_010000 : formula65535.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_010001 : formula65535.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_01000 : formula65535.low.high.low.low.low.nonneg = true :=
  Tree.join formula65535.low.high.low.low.low checked65535_010000 checked65535_010001
private theorem checked65535_010010 : formula65535.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_010011 : formula65535.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_01001 : formula65535.low.high.low.low.high.nonneg = true :=
  Tree.join formula65535.low.high.low.low.high checked65535_010010 checked65535_010011
private theorem checked65535_0100 : formula65535.low.high.low.low.nonneg = true :=
  Tree.join formula65535.low.high.low.low checked65535_01000 checked65535_01001
private theorem checked65535_010100 : formula65535.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_010101 : formula65535.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_01010 : formula65535.low.high.low.high.low.nonneg = true :=
  Tree.join formula65535.low.high.low.high.low checked65535_010100 checked65535_010101
private theorem checked65535_010110 : formula65535.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_010111 : formula65535.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_01011 : formula65535.low.high.low.high.high.nonneg = true :=
  Tree.join formula65535.low.high.low.high.high checked65535_010110 checked65535_010111
private theorem checked65535_0101 : formula65535.low.high.low.high.nonneg = true :=
  Tree.join formula65535.low.high.low.high checked65535_01010 checked65535_01011
theorem checked65535_010 : formula65535.low.high.low.nonneg = true :=
  Tree.join formula65535.low.high.low checked65535_0100 checked65535_0101
