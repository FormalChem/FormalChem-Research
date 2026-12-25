module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1100000 : formula47917.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1100001 : formula47917.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_110000 : formula47917.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula47917.high.high.low.low.low.low checked47917_1100000 checked47917_1100001
private theorem checked47917_1100010 : formula47917.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1100011 : formula47917.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_110001 : formula47917.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula47917.high.high.low.low.low.high checked47917_1100010 checked47917_1100011
private theorem checked47917_11000 : formula47917.high.high.low.low.low.nonneg = true :=
  Tree.join formula47917.high.high.low.low.low checked47917_110000 checked47917_110001
private theorem checked47917_1100100 : formula47917.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1100101 : formula47917.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_110010 : formula47917.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula47917.high.high.low.low.high.low checked47917_1100100 checked47917_1100101
private theorem checked47917_1100110 : formula47917.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1100111 : formula47917.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_110011 : formula47917.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula47917.high.high.low.low.high.high checked47917_1100110 checked47917_1100111
private theorem checked47917_11001 : formula47917.high.high.low.low.high.nonneg = true :=
  Tree.join formula47917.high.high.low.low.high checked47917_110010 checked47917_110011
theorem checked47917_1100 : formula47917.high.high.low.low.nonneg = true :=
  Tree.join formula47917.high.high.low.low checked47917_11000 checked47917_11001
