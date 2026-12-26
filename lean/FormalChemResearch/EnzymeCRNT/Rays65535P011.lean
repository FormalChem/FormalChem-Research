module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_011000 : formula65535.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_011001 : formula65535.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_01100 : formula65535.low.high.high.low.low.nonneg = true :=
  Tree.join formula65535.low.high.high.low.low checked65535_011000 checked65535_011001
private theorem checked65535_011010 : formula65535.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_011011 : formula65535.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_01101 : formula65535.low.high.high.low.high.nonneg = true :=
  Tree.join formula65535.low.high.high.low.high checked65535_011010 checked65535_011011
private theorem checked65535_0110 : formula65535.low.high.high.low.nonneg = true :=
  Tree.join formula65535.low.high.high.low checked65535_01100 checked65535_01101
private theorem checked65535_011100 : formula65535.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_011101 : formula65535.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_01110 : formula65535.low.high.high.high.low.nonneg = true :=
  Tree.join formula65535.low.high.high.high.low checked65535_011100 checked65535_011101
private theorem checked65535_011110 : formula65535.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_011111 : formula65535.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_01111 : formula65535.low.high.high.high.high.nonneg = true :=
  Tree.join formula65535.low.high.high.high.high checked65535_011110 checked65535_011111
private theorem checked65535_0111 : formula65535.low.high.high.high.nonneg = true :=
  Tree.join formula65535.low.high.high.high checked65535_01110 checked65535_01111
theorem checked65535_011 : formula65535.low.high.high.nonneg = true :=
  Tree.join formula65535.low.high.high checked65535_0110 checked65535_0111
