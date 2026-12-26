module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_101000 : formula65535.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_101001 : formula65535.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_10100 : formula65535.high.low.high.low.low.nonneg = true :=
  Tree.join formula65535.high.low.high.low.low checked65535_101000 checked65535_101001
private theorem checked65535_101010 : formula65535.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_101011 : formula65535.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_10101 : formula65535.high.low.high.low.high.nonneg = true :=
  Tree.join formula65535.high.low.high.low.high checked65535_101010 checked65535_101011
private theorem checked65535_1010 : formula65535.high.low.high.low.nonneg = true :=
  Tree.join formula65535.high.low.high.low checked65535_10100 checked65535_10101
private theorem checked65535_101100 : formula65535.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_101101 : formula65535.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_10110 : formula65535.high.low.high.high.low.nonneg = true :=
  Tree.join formula65535.high.low.high.high.low checked65535_101100 checked65535_101101
private theorem checked65535_101110 : formula65535.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_101111 : formula65535.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_10111 : formula65535.high.low.high.high.high.nonneg = true :=
  Tree.join formula65535.high.low.high.high.high checked65535_101110 checked65535_101111
private theorem checked65535_1011 : formula65535.high.low.high.high.nonneg = true :=
  Tree.join formula65535.high.low.high.high checked65535_10110 checked65535_10111
theorem checked65535_101 : formula65535.high.low.high.nonneg = true :=
  Tree.join formula65535.high.low.high checked65535_1010 checked65535_1011
