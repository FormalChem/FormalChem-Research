module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_110000 : formula65535.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_110001 : formula65535.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_11000 : formula65535.high.high.low.low.low.nonneg = true :=
  Tree.join formula65535.high.high.low.low.low checked65535_110000 checked65535_110001
private theorem checked65535_110010 : formula65535.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_110011 : formula65535.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_11001 : formula65535.high.high.low.low.high.nonneg = true :=
  Tree.join formula65535.high.high.low.low.high checked65535_110010 checked65535_110011
private theorem checked65535_1100 : formula65535.high.high.low.low.nonneg = true :=
  Tree.join formula65535.high.high.low.low checked65535_11000 checked65535_11001
private theorem checked65535_110100 : formula65535.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_110101 : formula65535.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_11010 : formula65535.high.high.low.high.low.nonneg = true :=
  Tree.join formula65535.high.high.low.high.low checked65535_110100 checked65535_110101
private theorem checked65535_110110 : formula65535.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_110111 : formula65535.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_11011 : formula65535.high.high.low.high.high.nonneg = true :=
  Tree.join formula65535.high.high.low.high.high checked65535_110110 checked65535_110111
private theorem checked65535_1101 : formula65535.high.high.low.high.nonneg = true :=
  Tree.join formula65535.high.high.low.high checked65535_11010 checked65535_11011
theorem checked65535_110 : formula65535.high.high.low.nonneg = true :=
  Tree.join formula65535.high.high.low checked65535_1100 checked65535_1101
