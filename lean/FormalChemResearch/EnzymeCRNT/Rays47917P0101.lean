module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0101000 : formula47917.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0101001 : formula47917.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_010100 : formula47917.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula47917.low.high.low.high.low.low checked47917_0101000 checked47917_0101001
private theorem checked47917_0101010 : formula47917.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0101011 : formula47917.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_010101 : formula47917.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula47917.low.high.low.high.low.high checked47917_0101010 checked47917_0101011
private theorem checked47917_01010 : formula47917.low.high.low.high.low.nonneg = true :=
  Tree.join formula47917.low.high.low.high.low checked47917_010100 checked47917_010101
private theorem checked47917_0101100 : formula47917.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0101101 : formula47917.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_010110 : formula47917.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula47917.low.high.low.high.high.low checked47917_0101100 checked47917_0101101
private theorem checked47917_0101110 : formula47917.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0101111 : formula47917.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_010111 : formula47917.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula47917.low.high.low.high.high.high checked47917_0101110 checked47917_0101111
private theorem checked47917_01011 : formula47917.low.high.low.high.high.nonneg = true :=
  Tree.join formula47917.low.high.low.high.high checked47917_010110 checked47917_010111
theorem checked47917_0101 : formula47917.low.high.low.high.nonneg = true :=
  Tree.join formula47917.low.high.low.high checked47917_01010 checked47917_01011
