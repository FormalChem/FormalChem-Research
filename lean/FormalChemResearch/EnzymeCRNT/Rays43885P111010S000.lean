module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101000000 : formula43885.high.high.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101000001 : formula43885.high.high.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110100000 : formula43885.high.high.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low.low.low.low checked43885_11101000000 checked43885_11101000001
private theorem checked43885_11101000010 : formula43885.high.high.high.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101000011 : formula43885.high.high.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110100001 : formula43885.high.high.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low.low.low.high checked43885_11101000010 checked43885_11101000011
theorem checked43885_111010000 : formula43885.high.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.low.low.low.low checked43885_1110100000 checked43885_1110100001
