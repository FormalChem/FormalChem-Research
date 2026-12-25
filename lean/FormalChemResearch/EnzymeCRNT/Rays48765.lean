module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked48765_0000 : formula48765.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked48765_0001 : formula48765.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked48765_000 : formula48765.low.low.low.nonneg = true :=
  Tree.join formula48765.low.low.low checked48765_0000 checked48765_0001
private theorem checked48765_0010 : formula48765.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked48765_0011 : formula48765.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked48765_001 : formula48765.low.low.high.nonneg = true :=
  Tree.join formula48765.low.low.high checked48765_0010 checked48765_0011
private theorem checked48765_00 : formula48765.low.low.nonneg = true :=
  Tree.join formula48765.low.low checked48765_000 checked48765_001
private theorem checked48765_0100 : formula48765.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked48765_0101 : formula48765.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked48765_010 : formula48765.low.high.low.nonneg = true :=
  Tree.join formula48765.low.high.low checked48765_0100 checked48765_0101
private theorem checked48765_0110 : formula48765.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked48765_0111 : formula48765.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked48765_011 : formula48765.low.high.high.nonneg = true :=
  Tree.join formula48765.low.high.high checked48765_0110 checked48765_0111
private theorem checked48765_01 : formula48765.low.high.nonneg = true :=
  Tree.join formula48765.low.high checked48765_010 checked48765_011
private theorem checked48765_0 : formula48765.low.nonneg = true :=
  Tree.join formula48765.low checked48765_00 checked48765_01
private theorem checked48765_1000 : formula48765.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked48765_1001 : formula48765.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked48765_100 : formula48765.high.low.low.nonneg = true :=
  Tree.join formula48765.high.low.low checked48765_1000 checked48765_1001
private theorem checked48765_1010 : formula48765.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked48765_1011 : formula48765.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked48765_101 : formula48765.high.low.high.nonneg = true :=
  Tree.join formula48765.high.low.high checked48765_1010 checked48765_1011
private theorem checked48765_10 : formula48765.high.low.nonneg = true :=
  Tree.join formula48765.high.low checked48765_100 checked48765_101
private theorem checked48765_1100 : formula48765.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked48765_1101 : formula48765.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked48765_110 : formula48765.high.high.low.nonneg = true :=
  Tree.join formula48765.high.high.low checked48765_1100 checked48765_1101
private theorem checked48765_1110 : formula48765.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked48765_1111 : formula48765.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked48765_111 : formula48765.high.high.high.nonneg = true :=
  Tree.join formula48765.high.high.high checked48765_1110 checked48765_1111
private theorem checked48765_11 : formula48765.high.high.nonneg = true :=
  Tree.join formula48765.high.high checked48765_110 checked48765_111
private theorem checked48765_1 : formula48765.high.nonneg = true :=
  Tree.join formula48765.high checked48765_10 checked48765_11
theorem checked48765_all : formula48765.nonneg = true :=
  Tree.join formula48765 checked48765_0 checked48765_1
