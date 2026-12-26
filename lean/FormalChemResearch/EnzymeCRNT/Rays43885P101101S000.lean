module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110100000 : formula43885.high.low.high.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110100001 : formula43885.high.low.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010000 : formula43885.high.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.low.low checked43885_10110100000 checked43885_10110100001
private theorem checked43885_10110100010 : formula43885.high.low.high.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110100011 : formula43885.high.low.high.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010001 : formula43885.high.low.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.low.high checked43885_10110100010 checked43885_10110100011
theorem checked43885_101101000 : formula43885.high.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.low checked43885_1011010000 checked43885_1011010001
