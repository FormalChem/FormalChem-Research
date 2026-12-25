module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0100000 : formula47917.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0100001 : formula47917.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_010000 : formula47917.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula47917.low.high.low.low.low.low checked47917_0100000 checked47917_0100001
private theorem checked47917_0100010 : formula47917.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0100011 : formula47917.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_010001 : formula47917.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula47917.low.high.low.low.low.high checked47917_0100010 checked47917_0100011
private theorem checked47917_01000 : formula47917.low.high.low.low.low.nonneg = true :=
  Tree.join formula47917.low.high.low.low.low checked47917_010000 checked47917_010001
private theorem checked47917_0100100 : formula47917.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0100101 : formula47917.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_010010 : formula47917.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula47917.low.high.low.low.high.low checked47917_0100100 checked47917_0100101
private theorem checked47917_0100110 : formula47917.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0100111 : formula47917.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_010011 : formula47917.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula47917.low.high.low.low.high.high checked47917_0100110 checked47917_0100111
private theorem checked47917_01001 : formula47917.low.high.low.low.high.nonneg = true :=
  Tree.join formula47917.low.high.low.low.high checked47917_010010 checked47917_010011
theorem checked47917_0100 : formula47917.low.high.low.low.nonneg = true :=
  Tree.join formula47917.low.high.low.low checked47917_01000 checked47917_01001
