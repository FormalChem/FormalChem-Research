module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101011000 : formula43885.high.high.high.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101011001 : formula43885.high.high.high.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110101100 : formula43885.high.high.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.high.low.low checked43885_11101011000 checked43885_11101011001
private theorem checked43885_11101011010 : formula43885.high.high.high.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101011011 : formula43885.high.high.high.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110101101 : formula43885.high.high.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.high.low.high checked43885_11101011010 checked43885_11101011011
theorem checked43885_111010110 : formula43885.high.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.high.high.low checked43885_1110101100 checked43885_1110101101
