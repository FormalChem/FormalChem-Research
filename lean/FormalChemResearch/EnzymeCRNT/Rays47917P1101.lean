module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1101000 : formula47917.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1101001 : formula47917.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_110100 : formula47917.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula47917.high.high.low.high.low.low checked47917_1101000 checked47917_1101001
private theorem checked47917_1101010 : formula47917.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1101011 : formula47917.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_110101 : formula47917.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula47917.high.high.low.high.low.high checked47917_1101010 checked47917_1101011
private theorem checked47917_11010 : formula47917.high.high.low.high.low.nonneg = true :=
  Tree.join formula47917.high.high.low.high.low checked47917_110100 checked47917_110101
private theorem checked47917_1101100 : formula47917.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1101101 : formula47917.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_110110 : formula47917.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula47917.high.high.low.high.high.low checked47917_1101100 checked47917_1101101
private theorem checked47917_1101110 : formula47917.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1101111 : formula47917.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_110111 : formula47917.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula47917.high.high.low.high.high.high checked47917_1101110 checked47917_1101111
private theorem checked47917_11011 : formula47917.high.high.low.high.high.nonneg = true :=
  Tree.join formula47917.high.high.low.high.high checked47917_110110 checked47917_110111
theorem checked47917_1101 : formula47917.high.high.low.high.nonneg = true :=
  Tree.join formula47917.high.high.low.high checked47917_11010 checked47917_11011
