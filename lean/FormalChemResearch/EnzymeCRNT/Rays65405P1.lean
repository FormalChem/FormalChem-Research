module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65405_1000 : formula65405.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65405_1001 : formula65405.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65405_100 : formula65405.high.low.low.nonneg = true :=
  Tree.join formula65405.high.low.low checked65405_1000 checked65405_1001
private theorem checked65405_1010 : formula65405.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65405_1011 : formula65405.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65405_101 : formula65405.high.low.high.nonneg = true :=
  Tree.join formula65405.high.low.high checked65405_1010 checked65405_1011
private theorem checked65405_10 : formula65405.high.low.nonneg = true :=
  Tree.join formula65405.high.low checked65405_100 checked65405_101
private theorem checked65405_1100 : formula65405.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65405_1101 : formula65405.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65405_110 : formula65405.high.high.low.nonneg = true :=
  Tree.join formula65405.high.high.low checked65405_1100 checked65405_1101
private theorem checked65405_1110 : formula65405.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65405_1111 : formula65405.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65405_111 : formula65405.high.high.high.nonneg = true :=
  Tree.join formula65405.high.high.high checked65405_1110 checked65405_1111
private theorem checked65405_11 : formula65405.high.high.nonneg = true :=
  Tree.join formula65405.high.high checked65405_110 checked65405_111
theorem checked65405_1 : formula65405.high.nonneg = true :=
  Tree.join formula65405.high checked65405_10 checked65405_11
