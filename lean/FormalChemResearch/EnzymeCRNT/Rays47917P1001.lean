module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_1001000 : formula47917.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1001001 : formula47917.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47917_100100 : formula47917.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula47917.high.low.low.high.low.low checked47917_1001000 checked47917_1001001
private theorem checked47917_1001010 : formula47917.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1001011 : formula47917.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47917_100101 : formula47917.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula47917.high.low.low.high.low.high checked47917_1001010 checked47917_1001011
private theorem checked47917_10010 : formula47917.high.low.low.high.low.nonneg = true :=
  Tree.join formula47917.high.low.low.high.low checked47917_100100 checked47917_100101
private theorem checked47917_1001100 : formula47917.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47917_1001101 : formula47917.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47917_100110 : formula47917.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula47917.high.low.low.high.high.low checked47917_1001100 checked47917_1001101
private theorem checked47917_1001110 : formula47917.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47917_1001111 : formula47917.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47917_100111 : formula47917.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula47917.high.low.low.high.high.high checked47917_1001110 checked47917_1001111
private theorem checked47917_10011 : formula47917.high.low.low.high.high.nonneg = true :=
  Tree.join formula47917.high.low.low.high.high checked47917_100110 checked47917_100111
theorem checked47917_1001 : formula47917.high.low.low.high.nonneg = true :=
  Tree.join formula47917.high.low.low.high checked47917_10010 checked47917_10011
