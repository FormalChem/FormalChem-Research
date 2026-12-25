module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1010000 : formula47917.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1010001 : formula47917.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_101000 : formula47917.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula47917.high.low.high.low.low.low checked47917_1010000 checked47917_1010001
private theorem checked47917_1010010 : formula47917.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1010011 : formula47917.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_101001 : formula47917.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula47917.high.low.high.low.low.high checked47917_1010010 checked47917_1010011
private theorem checked47917_10100 : formula47917.high.low.high.low.low.nonneg = true :=
  Tree.join formula47917.high.low.high.low.low checked47917_101000 checked47917_101001
private theorem checked47917_1010100 : formula47917.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1010101 : formula47917.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_101010 : formula47917.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula47917.high.low.high.low.high.low checked47917_1010100 checked47917_1010101
private theorem checked47917_1010110 : formula47917.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1010111 : formula47917.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_101011 : formula47917.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula47917.high.low.high.low.high.high checked47917_1010110 checked47917_1010111
private theorem checked47917_10101 : formula47917.high.low.high.low.high.nonneg = true :=
  Tree.join formula47917.high.low.high.low.high checked47917_101010 checked47917_101011
theorem checked47917_1010 : formula47917.high.low.high.low.nonneg = true :=
  Tree.join formula47917.high.low.high.low checked47917_10100 checked47917_10101
