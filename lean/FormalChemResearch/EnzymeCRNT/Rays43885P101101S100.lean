module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110110000 : formula43885.high.low.high.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110110001 : formula43885.high.low.high.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011011000 : formula43885.high.low.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.low.low.low checked43885_10110110000 checked43885_10110110001
private theorem checked43885_10110110010 : formula43885.high.low.high.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110110011 : formula43885.high.low.high.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011011001 : formula43885.high.low.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.low.low.high checked43885_10110110010 checked43885_10110110011
theorem checked43885_101101100 : formula43885.high.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.low.low checked43885_1011011000 checked43885_1011011001
