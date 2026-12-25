module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_0110000 : formula47741.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0110001 : formula47741.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_011000 : formula47741.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula47741.low.high.high.low.low.low checked47741_0110000 checked47741_0110001
private theorem checked47741_0110010 : formula47741.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0110011 : formula47741.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_011001 : formula47741.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula47741.low.high.high.low.low.high checked47741_0110010 checked47741_0110011
private theorem checked47741_01100 : formula47741.low.high.high.low.low.nonneg = true :=
  Tree.join formula47741.low.high.high.low.low checked47741_011000 checked47741_011001
private theorem checked47741_0110100 : formula47741.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0110101 : formula47741.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_011010 : formula47741.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula47741.low.high.high.low.high.low checked47741_0110100 checked47741_0110101
private theorem checked47741_0110110 : formula47741.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0110111 : formula47741.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_011011 : formula47741.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula47741.low.high.high.low.high.high checked47741_0110110 checked47741_0110111
private theorem checked47741_01101 : formula47741.low.high.high.low.high.nonneg = true :=
  Tree.join formula47741.low.high.high.low.high checked47741_011010 checked47741_011011
private theorem checked47741_0110 : formula47741.low.high.high.low.nonneg = true :=
  Tree.join formula47741.low.high.high.low checked47741_01100 checked47741_01101
private theorem checked47741_0111000 : formula47741.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0111001 : formula47741.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_011100 : formula47741.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula47741.low.high.high.high.low.low checked47741_0111000 checked47741_0111001
private theorem checked47741_0111010 : formula47741.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0111011 : formula47741.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_011101 : formula47741.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula47741.low.high.high.high.low.high checked47741_0111010 checked47741_0111011
private theorem checked47741_01110 : formula47741.low.high.high.high.low.nonneg = true :=
  Tree.join formula47741.low.high.high.high.low checked47741_011100 checked47741_011101
private theorem checked47741_0111100 : formula47741.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0111101 : formula47741.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_011110 : formula47741.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula47741.low.high.high.high.high.low checked47741_0111100 checked47741_0111101
private theorem checked47741_0111110 : formula47741.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0111111 : formula47741.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_011111 : formula47741.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula47741.low.high.high.high.high.high checked47741_0111110 checked47741_0111111
private theorem checked47741_01111 : formula47741.low.high.high.high.high.nonneg = true :=
  Tree.join formula47741.low.high.high.high.high checked47741_011110 checked47741_011111
private theorem checked47741_0111 : formula47741.low.high.high.high.nonneg = true :=
  Tree.join formula47741.low.high.high.high checked47741_01110 checked47741_01111
theorem checked47741_011 : formula47741.low.high.high.nonneg = true :=
  Tree.join formula47741.low.high.high checked47741_0110 checked47741_0111
