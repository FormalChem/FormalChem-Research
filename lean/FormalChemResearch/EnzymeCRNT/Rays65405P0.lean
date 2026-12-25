module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65405_0000 : formula65405.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked65405_0001 : formula65405.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked65405_000 : formula65405.low.low.low.nonneg = true :=
  Tree.join formula65405.low.low.low checked65405_0000 checked65405_0001
private theorem checked65405_0010 : formula65405.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked65405_0011 : formula65405.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked65405_001 : formula65405.low.low.high.nonneg = true :=
  Tree.join formula65405.low.low.high checked65405_0010 checked65405_0011
private theorem checked65405_00 : formula65405.low.low.nonneg = true :=
  Tree.join formula65405.low.low checked65405_000 checked65405_001
private theorem checked65405_0100 : formula65405.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked65405_0101 : formula65405.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked65405_010 : formula65405.low.high.low.nonneg = true :=
  Tree.join formula65405.low.high.low checked65405_0100 checked65405_0101
private theorem checked65405_0110 : formula65405.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked65405_0111 : formula65405.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked65405_011 : formula65405.low.high.high.nonneg = true :=
  Tree.join formula65405.low.high.high checked65405_0110 checked65405_0111
private theorem checked65405_01 : formula65405.low.high.nonneg = true :=
  Tree.join formula65405.low.high checked65405_010 checked65405_011
theorem checked65405_0 : formula65405.low.nonneg = true :=
  Tree.join formula65405.low checked65405_00 checked65405_01
