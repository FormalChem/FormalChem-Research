module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0110000 : formula47917.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0110001 : formula47917.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_011000 : formula47917.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula47917.low.high.high.low.low.low checked47917_0110000 checked47917_0110001
private theorem checked47917_0110010 : formula47917.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0110011 : formula47917.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_011001 : formula47917.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula47917.low.high.high.low.low.high checked47917_0110010 checked47917_0110011
private theorem checked47917_01100 : formula47917.low.high.high.low.low.nonneg = true :=
  Tree.join formula47917.low.high.high.low.low checked47917_011000 checked47917_011001
private theorem checked47917_0110100 : formula47917.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0110101 : formula47917.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_011010 : formula47917.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula47917.low.high.high.low.high.low checked47917_0110100 checked47917_0110101
private theorem checked47917_0110110 : formula47917.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0110111 : formula47917.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_011011 : formula47917.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula47917.low.high.high.low.high.high checked47917_0110110 checked47917_0110111
private theorem checked47917_01101 : formula47917.low.high.high.low.high.nonneg = true :=
  Tree.join formula47917.low.high.high.low.high checked47917_011010 checked47917_011011
theorem checked47917_0110 : formula47917.low.high.high.low.nonneg = true :=
  Tree.join formula47917.low.high.high.low checked47917_01100 checked47917_01101
