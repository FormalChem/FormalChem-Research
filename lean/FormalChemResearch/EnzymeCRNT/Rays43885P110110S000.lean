module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11011000000 : formula43885.high.high.low.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11011000001 : formula43885.high.high.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101100000 : formula43885.high.high.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.low.low.low checked43885_11011000000 checked43885_11011000001
private theorem checked43885_11011000010 : formula43885.high.high.low.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11011000011 : formula43885.high.high.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101100001 : formula43885.high.high.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.low.low.high checked43885_11011000010 checked43885_11011000011
theorem checked43885_110110000 : formula43885.high.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.low.low.low.low checked43885_1101100000 checked43885_1101100001
