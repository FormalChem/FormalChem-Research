module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1000000 : formula47917.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1000001 : formula47917.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_100000 : formula47917.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula47917.high.low.low.low.low.low checked47917_1000000 checked47917_1000001
private theorem checked47917_1000010 : formula47917.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1000011 : formula47917.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_100001 : formula47917.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula47917.high.low.low.low.low.high checked47917_1000010 checked47917_1000011
private theorem checked47917_10000 : formula47917.high.low.low.low.low.nonneg = true :=
  Tree.join formula47917.high.low.low.low.low checked47917_100000 checked47917_100001
private theorem checked47917_1000100 : formula47917.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1000101 : formula47917.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_100010 : formula47917.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula47917.high.low.low.low.high.low checked47917_1000100 checked47917_1000101
private theorem checked47917_1000110 : formula47917.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1000111 : formula47917.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_100011 : formula47917.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula47917.high.low.low.low.high.high checked47917_1000110 checked47917_1000111
private theorem checked47917_10001 : formula47917.high.low.low.low.high.nonneg = true :=
  Tree.join formula47917.high.low.low.low.high checked47917_100010 checked47917_100011
theorem checked47917_1000 : formula47917.high.low.low.low.nonneg = true :=
  Tree.join formula47917.high.low.low.low checked47917_10000 checked47917_10001
