module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10111010000 : formula43885.high.low.high.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111010001 : formula43885.high.low.high.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011101000 : formula43885.high.low.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high.low.low.low checked43885_10111010000 checked43885_10111010001
private theorem checked43885_10111010010 : formula43885.high.low.high.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111010011 : formula43885.high.low.high.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011101001 : formula43885.high.low.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high.low.low.high checked43885_10111010010 checked43885_10111010011
theorem checked43885_101110100 : formula43885.high.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.high.low.low checked43885_1011101000 checked43885_1011101001
