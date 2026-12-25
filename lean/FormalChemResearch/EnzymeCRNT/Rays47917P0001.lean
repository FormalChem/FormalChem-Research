module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0001000 : formula47917.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0001001 : formula47917.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_000100 : formula47917.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula47917.low.low.low.high.low.low checked47917_0001000 checked47917_0001001
private theorem checked47917_0001010 : formula47917.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0001011 : formula47917.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_000101 : formula47917.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula47917.low.low.low.high.low.high checked47917_0001010 checked47917_0001011
private theorem checked47917_00010 : formula47917.low.low.low.high.low.nonneg = true :=
  Tree.join formula47917.low.low.low.high.low checked47917_000100 checked47917_000101
private theorem checked47917_0001100 : formula47917.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0001101 : formula47917.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_000110 : formula47917.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula47917.low.low.low.high.high.low checked47917_0001100 checked47917_0001101
private theorem checked47917_0001110 : formula47917.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0001111 : formula47917.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_000111 : formula47917.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula47917.low.low.low.high.high.high checked47917_0001110 checked47917_0001111
private theorem checked47917_00011 : formula47917.low.low.low.high.high.nonneg = true :=
  Tree.join formula47917.low.low.low.high.high checked47917_000110 checked47917_000111
theorem checked47917_0001 : formula47917.low.low.low.high.nonneg = true :=
  Tree.join formula47917.low.low.low.high checked47917_00010 checked47917_00011
