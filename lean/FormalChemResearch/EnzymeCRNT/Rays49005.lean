module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked49005_0000 : formula49005.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked49005_0001 : formula49005.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked49005_000 : formula49005.low.low.low.nonneg = true :=
  Tree.join formula49005.low.low.low checked49005_0000 checked49005_0001
private theorem checked49005_0010 : formula49005.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked49005_0011 : formula49005.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked49005_001 : formula49005.low.low.high.nonneg = true :=
  Tree.join formula49005.low.low.high checked49005_0010 checked49005_0011
private theorem checked49005_00 : formula49005.low.low.nonneg = true :=
  Tree.join formula49005.low.low checked49005_000 checked49005_001
private theorem checked49005_0100 : formula49005.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked49005_0101 : formula49005.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked49005_010 : formula49005.low.high.low.nonneg = true :=
  Tree.join formula49005.low.high.low checked49005_0100 checked49005_0101
private theorem checked49005_0110 : formula49005.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked49005_0111 : formula49005.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked49005_011 : formula49005.low.high.high.nonneg = true :=
  Tree.join formula49005.low.high.high checked49005_0110 checked49005_0111
private theorem checked49005_01 : formula49005.low.high.nonneg = true :=
  Tree.join formula49005.low.high checked49005_010 checked49005_011
private theorem checked49005_0 : formula49005.low.nonneg = true :=
  Tree.join formula49005.low checked49005_00 checked49005_01
private theorem checked49005_1000 : formula49005.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked49005_1001 : formula49005.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked49005_100 : formula49005.high.low.low.nonneg = true :=
  Tree.join formula49005.high.low.low checked49005_1000 checked49005_1001
private theorem checked49005_1010 : formula49005.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked49005_1011 : formula49005.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked49005_101 : formula49005.high.low.high.nonneg = true :=
  Tree.join formula49005.high.low.high checked49005_1010 checked49005_1011
private theorem checked49005_10 : formula49005.high.low.nonneg = true :=
  Tree.join formula49005.high.low checked49005_100 checked49005_101
private theorem checked49005_1100 : formula49005.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked49005_1101 : formula49005.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked49005_110 : formula49005.high.high.low.nonneg = true :=
  Tree.join formula49005.high.high.low checked49005_1100 checked49005_1101
private theorem checked49005_1110 : formula49005.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked49005_1111 : formula49005.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked49005_111 : formula49005.high.high.high.nonneg = true :=
  Tree.join formula49005.high.high.high checked49005_1110 checked49005_1111
private theorem checked49005_11 : formula49005.high.high.nonneg = true :=
  Tree.join formula49005.high.high checked49005_110 checked49005_111
private theorem checked49005_1 : formula49005.high.nonneg = true :=
  Tree.join formula49005.high checked49005_10 checked49005_11
theorem checked49005_all : formula49005.nonneg = true :=
  Tree.join formula49005 checked49005_0 checked49005_1
