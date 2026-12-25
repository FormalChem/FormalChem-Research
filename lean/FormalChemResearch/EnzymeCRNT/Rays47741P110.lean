module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_1100000 : formula47741.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1100001 : formula47741.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_110000 : formula47741.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula47741.high.high.low.low.low.low checked47741_1100000 checked47741_1100001
private theorem checked47741_1100010 : formula47741.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1100011 : formula47741.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_110001 : formula47741.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula47741.high.high.low.low.low.high checked47741_1100010 checked47741_1100011
private theorem checked47741_11000 : formula47741.high.high.low.low.low.nonneg = true :=
  Tree.join formula47741.high.high.low.low.low checked47741_110000 checked47741_110001
private theorem checked47741_1100100 : formula47741.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1100101 : formula47741.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_110010 : formula47741.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula47741.high.high.low.low.high.low checked47741_1100100 checked47741_1100101
private theorem checked47741_1100110 : formula47741.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1100111 : formula47741.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_110011 : formula47741.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula47741.high.high.low.low.high.high checked47741_1100110 checked47741_1100111
private theorem checked47741_11001 : formula47741.high.high.low.low.high.nonneg = true :=
  Tree.join formula47741.high.high.low.low.high checked47741_110010 checked47741_110011
private theorem checked47741_1100 : formula47741.high.high.low.low.nonneg = true :=
  Tree.join formula47741.high.high.low.low checked47741_11000 checked47741_11001
private theorem checked47741_1101000 : formula47741.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1101001 : formula47741.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_110100 : formula47741.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula47741.high.high.low.high.low.low checked47741_1101000 checked47741_1101001
private theorem checked47741_1101010 : formula47741.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1101011 : formula47741.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_110101 : formula47741.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula47741.high.high.low.high.low.high checked47741_1101010 checked47741_1101011
private theorem checked47741_11010 : formula47741.high.high.low.high.low.nonneg = true :=
  Tree.join formula47741.high.high.low.high.low checked47741_110100 checked47741_110101
private theorem checked47741_1101100 : formula47741.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1101101 : formula47741.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_110110 : formula47741.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula47741.high.high.low.high.high.low checked47741_1101100 checked47741_1101101
private theorem checked47741_1101110 : formula47741.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1101111 : formula47741.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_110111 : formula47741.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula47741.high.high.low.high.high.high checked47741_1101110 checked47741_1101111
private theorem checked47741_11011 : formula47741.high.high.low.high.high.nonneg = true :=
  Tree.join formula47741.high.high.low.high.high checked47741_110110 checked47741_110111
private theorem checked47741_1101 : formula47741.high.high.low.high.nonneg = true :=
  Tree.join formula47741.high.high.low.high checked47741_11010 checked47741_11011
theorem checked47741_110 : formula47741.high.high.low.nonneg = true :=
  Tree.join formula47741.high.high.low checked47741_1100 checked47741_1101
