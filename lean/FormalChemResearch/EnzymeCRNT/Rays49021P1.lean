module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked49021_1000 : formula49021.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked49021_1001 : formula49021.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked49021_100 : formula49021.high.low.low.nonneg = true :=
  Tree.join formula49021.high.low.low checked49021_1000 checked49021_1001
private theorem checked49021_1010 : formula49021.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked49021_1011 : formula49021.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked49021_101 : formula49021.high.low.high.nonneg = true :=
  Tree.join formula49021.high.low.high checked49021_1010 checked49021_1011
private theorem checked49021_10 : formula49021.high.low.nonneg = true :=
  Tree.join formula49021.high.low checked49021_100 checked49021_101
private theorem checked49021_1100 : formula49021.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked49021_1101 : formula49021.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked49021_110 : formula49021.high.high.low.nonneg = true :=
  Tree.join formula49021.high.high.low checked49021_1100 checked49021_1101
private theorem checked49021_1110 : formula49021.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked49021_1111 : formula49021.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked49021_111 : formula49021.high.high.high.nonneg = true :=
  Tree.join formula49021.high.high.high checked49021_1110 checked49021_1111
private theorem checked49021_11 : formula49021.high.high.nonneg = true :=
  Tree.join formula49021.high.high checked49021_110 checked49021_111
theorem checked49021_1 : formula49021.high.nonneg = true :=
  Tree.join formula49021.high checked49021_10 checked49021_11
