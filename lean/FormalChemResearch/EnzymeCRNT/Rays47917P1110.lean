module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1110000 : formula47917.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1110001 : formula47917.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_111000 : formula47917.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula47917.high.high.high.low.low.low checked47917_1110000 checked47917_1110001
private theorem checked47917_1110010 : formula47917.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1110011 : formula47917.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_111001 : formula47917.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula47917.high.high.high.low.low.high checked47917_1110010 checked47917_1110011
private theorem checked47917_11100 : formula47917.high.high.high.low.low.nonneg = true :=
  Tree.join formula47917.high.high.high.low.low checked47917_111000 checked47917_111001
private theorem checked47917_1110100 : formula47917.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1110101 : formula47917.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_111010 : formula47917.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula47917.high.high.high.low.high.low checked47917_1110100 checked47917_1110101
private theorem checked47917_1110110 : formula47917.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1110111 : formula47917.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_111011 : formula47917.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula47917.high.high.high.low.high.high checked47917_1110110 checked47917_1110111
private theorem checked47917_11101 : formula47917.high.high.high.low.high.nonneg = true :=
  Tree.join formula47917.high.high.high.low.high checked47917_111010 checked47917_111011
theorem checked47917_1110 : formula47917.high.high.high.low.nonneg = true :=
  Tree.join formula47917.high.high.high.low checked47917_11100 checked47917_11101
