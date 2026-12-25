module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_0111000 : formula47917.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0111001 : formula47917.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_011100 : formula47917.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula47917.low.high.high.high.low.low checked47917_0111000 checked47917_0111001
private theorem checked47917_0111010 : formula47917.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0111011 : formula47917.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_011101 : formula47917.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula47917.low.high.high.high.low.high checked47917_0111010 checked47917_0111011
private theorem checked47917_01110 : formula47917.low.high.high.high.low.nonneg = true :=
  Tree.join formula47917.low.high.high.high.low checked47917_011100 checked47917_011101
private theorem checked47917_0111100 : formula47917.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_0111101 : formula47917.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_011110 : formula47917.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula47917.low.high.high.high.high.low checked47917_0111100 checked47917_0111101
private theorem checked47917_0111110 : formula47917.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_0111111 : formula47917.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_011111 : formula47917.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula47917.low.high.high.high.high.high checked47917_0111110 checked47917_0111111
private theorem checked47917_01111 : formula47917.low.high.high.high.high.nonneg = true :=
  Tree.join formula47917.low.high.high.high.high checked47917_011110 checked47917_011111
theorem checked47917_0111 : formula47917.low.high.high.high.nonneg = true :=
  Tree.join formula47917.low.high.high.high checked47917_01110 checked47917_01111
