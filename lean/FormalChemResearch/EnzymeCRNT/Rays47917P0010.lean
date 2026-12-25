module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0010000 : formula47917.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0010001 : formula47917.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_001000 : formula47917.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula47917.low.low.high.low.low.low checked47917_0010000 checked47917_0010001
private theorem checked47917_0010010 : formula47917.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0010011 : formula47917.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_001001 : formula47917.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula47917.low.low.high.low.low.high checked47917_0010010 checked47917_0010011
private theorem checked47917_00100 : formula47917.low.low.high.low.low.nonneg = true :=
  Tree.join formula47917.low.low.high.low.low checked47917_001000 checked47917_001001
private theorem checked47917_0010100 : formula47917.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0010101 : formula47917.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_001010 : formula47917.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula47917.low.low.high.low.high.low checked47917_0010100 checked47917_0010101
private theorem checked47917_0010110 : formula47917.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0010111 : formula47917.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_001011 : formula47917.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula47917.low.low.high.low.high.high checked47917_0010110 checked47917_0010111
private theorem checked47917_00101 : formula47917.low.low.high.low.high.nonneg = true :=
  Tree.join formula47917.low.low.high.low.high checked47917_001010 checked47917_001011
theorem checked47917_0010 : formula47917.low.low.high.low.nonneg = true :=
  Tree.join formula47917.low.low.high.low checked47917_00100 checked47917_00101
