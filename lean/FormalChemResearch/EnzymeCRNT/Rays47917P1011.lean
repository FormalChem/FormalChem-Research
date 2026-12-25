module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1011000 : formula47917.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1011001 : formula47917.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_101100 : formula47917.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula47917.high.low.high.high.low.low checked47917_1011000 checked47917_1011001
private theorem checked47917_1011010 : formula47917.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1011011 : formula47917.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_101101 : formula47917.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula47917.high.low.high.high.low.high checked47917_1011010 checked47917_1011011
private theorem checked47917_10110 : formula47917.high.low.high.high.low.nonneg = true :=
  Tree.join formula47917.high.low.high.high.low checked47917_101100 checked47917_101101
private theorem checked47917_1011100 : formula47917.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1011101 : formula47917.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_101110 : formula47917.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula47917.high.low.high.high.high.low checked47917_1011100 checked47917_1011101
private theorem checked47917_1011110 : formula47917.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1011111 : formula47917.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_101111 : formula47917.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula47917.high.low.high.high.high.high checked47917_1011110 checked47917_1011111
private theorem checked47917_10111 : formula47917.high.low.high.high.high.nonneg = true :=
  Tree.join formula47917.high.low.high.high.high checked47917_101110 checked47917_101111
theorem checked47917_1011 : formula47917.high.low.high.high.nonneg = true :=
  Tree.join formula47917.high.low.high.high checked47917_10110 checked47917_10111
