module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked65535_111000 : formula65535.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked65535_111001 : formula65535.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked65535_11100 : formula65535.high.high.high.low.low.nonneg = true :=
  Tree.join formula65535.high.high.high.low.low checked65535_111000 checked65535_111001
private theorem checked65535_111010 : formula65535.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked65535_111011 : formula65535.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked65535_11101 : formula65535.high.high.high.low.high.nonneg = true :=
  Tree.join formula65535.high.high.high.low.high checked65535_111010 checked65535_111011
private theorem checked65535_1110 : formula65535.high.high.high.low.nonneg = true :=
  Tree.join formula65535.high.high.high.low checked65535_11100 checked65535_11101
private theorem checked65535_111100 : formula65535.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked65535_111101 : formula65535.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked65535_11110 : formula65535.high.high.high.high.low.nonneg = true :=
  Tree.join formula65535.high.high.high.high.low checked65535_111100 checked65535_111101
private theorem checked65535_111110 : formula65535.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked65535_111111 : formula65535.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked65535_11111 : formula65535.high.high.high.high.high.nonneg = true :=
  Tree.join formula65535.high.high.high.high.high checked65535_111110 checked65535_111111
private theorem checked65535_1111 : formula65535.high.high.high.high.nonneg = true :=
  Tree.join formula65535.high.high.high.high checked65535_11110 checked65535_11111
theorem checked65535_111 : formula65535.high.high.high.nonneg = true :=
  Tree.join formula65535.high.high.high checked65535_1110 checked65535_1111
