module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_001000 : formula65535.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_001001 : formula65535.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_00100 : formula65535.low.low.high.low.low.nonneg = true :=
  Tree.join formula65535.low.low.high.low.low checked65535_001000 checked65535_001001
private theorem checked65535_001010 : formula65535.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_001011 : formula65535.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_00101 : formula65535.low.low.high.low.high.nonneg = true :=
  Tree.join formula65535.low.low.high.low.high checked65535_001010 checked65535_001011
private theorem checked65535_0010 : formula65535.low.low.high.low.nonneg = true :=
  Tree.join formula65535.low.low.high.low checked65535_00100 checked65535_00101
private theorem checked65535_001100 : formula65535.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_001101 : formula65535.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_00110 : formula65535.low.low.high.high.low.nonneg = true :=
  Tree.join formula65535.low.low.high.high.low checked65535_001100 checked65535_001101
private theorem checked65535_001110 : formula65535.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_001111 : formula65535.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_00111 : formula65535.low.low.high.high.high.nonneg = true :=
  Tree.join formula65535.low.low.high.high.high checked65535_001110 checked65535_001111
private theorem checked65535_0011 : formula65535.low.low.high.high.nonneg = true :=
  Tree.join formula65535.low.low.high.high checked65535_00110 checked65535_00111
theorem checked65535_001 : formula65535.low.low.high.nonneg = true :=
  Tree.join formula65535.low.low.high checked65535_0010 checked65535_0011
