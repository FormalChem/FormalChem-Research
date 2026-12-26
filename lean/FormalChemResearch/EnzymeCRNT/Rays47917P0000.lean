module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0000000 : formula47917.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0000001 : formula47917.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_000000 : formula47917.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula47917.low.low.low.low.low.low checked47917_0000000 checked47917_0000001
private theorem checked47917_0000010 : formula47917.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0000011 : formula47917.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_000001 : formula47917.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula47917.low.low.low.low.low.high checked47917_0000010 checked47917_0000011
private theorem checked47917_00000 : formula47917.low.low.low.low.low.nonneg = true :=
  Tree.join formula47917.low.low.low.low.low checked47917_000000 checked47917_000001
private theorem checked47917_0000100 : formula47917.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0000101 : formula47917.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_000010 : formula47917.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula47917.low.low.low.low.high.low checked47917_0000100 checked47917_0000101
private theorem checked47917_0000110 : formula47917.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0000111 : formula47917.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_000011 : formula47917.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula47917.low.low.low.low.high.high checked47917_0000110 checked47917_0000111
private theorem checked47917_00001 : formula47917.low.low.low.low.high.nonneg = true :=
  Tree.join formula47917.low.low.low.low.high checked47917_000010 checked47917_000011
theorem checked47917_0000 : formula47917.low.low.low.low.nonneg = true :=
  Tree.join formula47917.low.low.low.low checked47917_00000 checked47917_00001
