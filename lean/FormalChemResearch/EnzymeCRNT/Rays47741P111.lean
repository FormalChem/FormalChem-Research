module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_1110000 : formula47741.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1110001 : formula47741.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_111000 : formula47741.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula47741.high.high.high.low.low.low checked47741_1110000 checked47741_1110001
private theorem checked47741_1110010 : formula47741.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1110011 : formula47741.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_111001 : formula47741.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula47741.high.high.high.low.low.high checked47741_1110010 checked47741_1110011
private theorem checked47741_11100 : formula47741.high.high.high.low.low.nonneg = true :=
  Tree.join formula47741.high.high.high.low.low checked47741_111000 checked47741_111001
private theorem checked47741_1110100 : formula47741.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1110101 : formula47741.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_111010 : formula47741.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula47741.high.high.high.low.high.low checked47741_1110100 checked47741_1110101
private theorem checked47741_1110110 : formula47741.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1110111 : formula47741.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_111011 : formula47741.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula47741.high.high.high.low.high.high checked47741_1110110 checked47741_1110111
private theorem checked47741_11101 : formula47741.high.high.high.low.high.nonneg = true :=
  Tree.join formula47741.high.high.high.low.high checked47741_111010 checked47741_111011
private theorem checked47741_1110 : formula47741.high.high.high.low.nonneg = true :=
  Tree.join formula47741.high.high.high.low checked47741_11100 checked47741_11101
private theorem checked47741_1111000 : formula47741.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1111001 : formula47741.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_111100 : formula47741.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula47741.high.high.high.high.low.low checked47741_1111000 checked47741_1111001
private theorem checked47741_1111010 : formula47741.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1111011 : formula47741.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_111101 : formula47741.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula47741.high.high.high.high.low.high checked47741_1111010 checked47741_1111011
private theorem checked47741_11110 : formula47741.high.high.high.high.low.nonneg = true :=
  Tree.join formula47741.high.high.high.high.low checked47741_111100 checked47741_111101
private theorem checked47741_1111100 : formula47741.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1111101 : formula47741.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_111110 : formula47741.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula47741.high.high.high.high.high.low checked47741_1111100 checked47741_1111101
private theorem checked47741_1111110 : formula47741.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1111111 : formula47741.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_111111 : formula47741.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula47741.high.high.high.high.high.high checked47741_1111110 checked47741_1111111
private theorem checked47741_11111 : formula47741.high.high.high.high.high.nonneg = true :=
  Tree.join formula47741.high.high.high.high.high checked47741_111110 checked47741_111111
private theorem checked47741_1111 : formula47741.high.high.high.high.nonneg = true :=
  Tree.join formula47741.high.high.high.high checked47741_11110 checked47741_11111
theorem checked47741_111 : formula47741.high.high.high.nonneg = true :=
  Tree.join formula47741.high.high.high checked47741_1110 checked47741_1111
