module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1111000 : formula47917.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1111001 : formula47917.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_111100 : formula47917.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula47917.high.high.high.high.low.low checked47917_1111000 checked47917_1111001
private theorem checked47917_1111010 : formula47917.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1111011 : formula47917.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_111101 : formula47917.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula47917.high.high.high.high.low.high checked47917_1111010 checked47917_1111011
private theorem checked47917_11110 : formula47917.high.high.high.high.low.nonneg = true :=
  Tree.join formula47917.high.high.high.high.low checked47917_111100 checked47917_111101
private theorem checked47917_1111100 : formula47917.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1111101 : formula47917.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_111110 : formula47917.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula47917.high.high.high.high.high.low checked47917_1111100 checked47917_1111101
private theorem checked47917_1111110 : formula47917.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1111111 : formula47917.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_111111 : formula47917.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula47917.high.high.high.high.high.high checked47917_1111110 checked47917_1111111
private theorem checked47917_11111 : formula47917.high.high.high.high.high.nonneg = true :=
  Tree.join formula47917.high.high.high.high.high checked47917_111110 checked47917_111111
theorem checked47917_1111 : formula47917.high.high.high.high.nonneg = true :=
  Tree.join formula47917.high.high.high.high checked47917_11110 checked47917_11111
