module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_1000000 : formula47741.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1000001 : formula47741.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_100000 : formula47741.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula47741.high.low.low.low.low.low checked47741_1000000 checked47741_1000001
private theorem checked47741_1000010 : formula47741.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1000011 : formula47741.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_100001 : formula47741.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula47741.high.low.low.low.low.high checked47741_1000010 checked47741_1000011
private theorem checked47741_10000 : formula47741.high.low.low.low.low.nonneg = true :=
  Tree.join formula47741.high.low.low.low.low checked47741_100000 checked47741_100001
private theorem checked47741_1000100 : formula47741.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1000101 : formula47741.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_100010 : formula47741.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula47741.high.low.low.low.high.low checked47741_1000100 checked47741_1000101
private theorem checked47741_1000110 : formula47741.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1000111 : formula47741.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_100011 : formula47741.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula47741.high.low.low.low.high.high checked47741_1000110 checked47741_1000111
private theorem checked47741_10001 : formula47741.high.low.low.low.high.nonneg = true :=
  Tree.join formula47741.high.low.low.low.high checked47741_100010 checked47741_100011
private theorem checked47741_1000 : formula47741.high.low.low.low.nonneg = true :=
  Tree.join formula47741.high.low.low.low checked47741_10000 checked47741_10001
private theorem checked47741_1001000 : formula47741.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1001001 : formula47741.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_100100 : formula47741.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula47741.high.low.low.high.low.low checked47741_1001000 checked47741_1001001
private theorem checked47741_1001010 : formula47741.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1001011 : formula47741.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_100101 : formula47741.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula47741.high.low.low.high.low.high checked47741_1001010 checked47741_1001011
private theorem checked47741_10010 : formula47741.high.low.low.high.low.nonneg = true :=
  Tree.join formula47741.high.low.low.high.low checked47741_100100 checked47741_100101
private theorem checked47741_1001100 : formula47741.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_1001101 : formula47741.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_100110 : formula47741.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula47741.high.low.low.high.high.low checked47741_1001100 checked47741_1001101
private theorem checked47741_1001110 : formula47741.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_1001111 : formula47741.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_100111 : formula47741.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula47741.high.low.low.high.high.high checked47741_1001110 checked47741_1001111
private theorem checked47741_10011 : formula47741.high.low.low.high.high.nonneg = true :=
  Tree.join formula47741.high.low.low.high.high checked47741_100110 checked47741_100111
private theorem checked47741_1001 : formula47741.high.low.low.high.nonneg = true :=
  Tree.join formula47741.high.low.low.high checked47741_10010 checked47741_10011
theorem checked47741_100 : formula47741.high.low.low.nonneg = true :=
  Tree.join formula47741.high.low.low checked47741_1000 checked47741_1001
