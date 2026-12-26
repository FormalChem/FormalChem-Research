module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0011000 : formula47917.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0011001 : formula47917.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_001100 : formula47917.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula47917.low.low.high.high.low.low checked47917_0011000 checked47917_0011001
private theorem checked47917_0011010 : formula47917.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0011011 : formula47917.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_001101 : formula47917.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula47917.low.low.high.high.low.high checked47917_0011010 checked47917_0011011
private theorem checked47917_00110 : formula47917.low.low.high.high.low.nonneg = true :=
  Tree.join formula47917.low.low.high.high.low checked47917_001100 checked47917_001101
private theorem checked47917_0011100 : formula47917.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0011101 : formula47917.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_001110 : formula47917.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula47917.low.low.high.high.high.low checked47917_0011100 checked47917_0011101
private theorem checked47917_0011110 : formula47917.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0011111 : formula47917.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_001111 : formula47917.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula47917.low.low.high.high.high.high checked47917_0011110 checked47917_0011111
private theorem checked47917_00111 : formula47917.low.low.high.high.high.nonneg = true :=
  Tree.join formula47917.low.low.high.high.high checked47917_001110 checked47917_001111
theorem checked47917_0011 : formula47917.low.low.high.high.nonneg = true :=
  Tree.join formula47917.low.low.high.high checked47917_00110 checked47917_00111
