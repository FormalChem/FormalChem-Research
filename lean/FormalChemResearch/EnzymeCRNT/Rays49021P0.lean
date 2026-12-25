module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked49021_0000 : formula49021.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked49021_0001 : formula49021.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked49021_000 : formula49021.low.low.low.nonneg = true :=
  Tree.join formula49021.low.low.low checked49021_0000 checked49021_0001
private theorem checked49021_0010 : formula49021.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked49021_0011 : formula49021.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked49021_001 : formula49021.low.low.high.nonneg = true :=
  Tree.join formula49021.low.low.high checked49021_0010 checked49021_0011
private theorem checked49021_00 : formula49021.low.low.nonneg = true :=
  Tree.join formula49021.low.low checked49021_000 checked49021_001
private theorem checked49021_0100 : formula49021.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked49021_0101 : formula49021.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked49021_010 : formula49021.low.high.low.nonneg = true :=
  Tree.join formula49021.low.high.low checked49021_0100 checked49021_0101
private theorem checked49021_0110 : formula49021.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked49021_0111 : formula49021.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked49021_011 : formula49021.low.high.high.nonneg = true :=
  Tree.join formula49021.low.high.high checked49021_0110 checked49021_0111
private theorem checked49021_01 : formula49021.low.high.nonneg = true :=
  Tree.join formula49021.low.high checked49021_010 checked49021_011
theorem checked49021_0 : formula49021.low.nonneg = true :=
  Tree.join formula49021.low checked49021_00 checked49021_01
