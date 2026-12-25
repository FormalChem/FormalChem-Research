module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47981_1000000 : formula47981.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1000001 : formula47981.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_100000 : formula47981.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula47981.high.low.low.low.low.low checked47981_1000000 checked47981_1000001
private theorem checked47981_1000010 : formula47981.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1000011 : formula47981.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_100001 : formula47981.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula47981.high.low.low.low.low.high checked47981_1000010 checked47981_1000011
private theorem checked47981_10000 : formula47981.high.low.low.low.low.nonneg = true :=
  Tree.join formula47981.high.low.low.low.low checked47981_100000 checked47981_100001
private theorem checked47981_1000100 : formula47981.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1000101 : formula47981.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_100010 : formula47981.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula47981.high.low.low.low.high.low checked47981_1000100 checked47981_1000101
private theorem checked47981_1000110 : formula47981.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1000111 : formula47981.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_100011 : formula47981.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula47981.high.low.low.low.high.high checked47981_1000110 checked47981_1000111
private theorem checked47981_10001 : formula47981.high.low.low.low.high.nonneg = true :=
  Tree.join formula47981.high.low.low.low.high checked47981_100010 checked47981_100011
private theorem checked47981_1000 : formula47981.high.low.low.low.nonneg = true :=
  Tree.join formula47981.high.low.low.low checked47981_10000 checked47981_10001
private theorem checked47981_1001000 : formula47981.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1001001 : formula47981.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_100100 : formula47981.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula47981.high.low.low.high.low.low checked47981_1001000 checked47981_1001001
private theorem checked47981_1001010 : formula47981.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1001011 : formula47981.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_100101 : formula47981.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula47981.high.low.low.high.low.high checked47981_1001010 checked47981_1001011
private theorem checked47981_10010 : formula47981.high.low.low.high.low.nonneg = true :=
  Tree.join formula47981.high.low.low.high.low checked47981_100100 checked47981_100101
private theorem checked47981_1001100 : formula47981.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1001101 : formula47981.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_100110 : formula47981.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula47981.high.low.low.high.high.low checked47981_1001100 checked47981_1001101
private theorem checked47981_1001110 : formula47981.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1001111 : formula47981.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_100111 : formula47981.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula47981.high.low.low.high.high.high checked47981_1001110 checked47981_1001111
private theorem checked47981_10011 : formula47981.high.low.low.high.high.nonneg = true :=
  Tree.join formula47981.high.low.low.high.high checked47981_100110 checked47981_100111
private theorem checked47981_1001 : formula47981.high.low.low.high.nonneg = true :=
  Tree.join formula47981.high.low.low.high checked47981_10010 checked47981_10011
theorem checked47981_100 : formula47981.high.low.low.nonneg = true :=
  Tree.join formula47981.high.low.low checked47981_1000 checked47981_1001
