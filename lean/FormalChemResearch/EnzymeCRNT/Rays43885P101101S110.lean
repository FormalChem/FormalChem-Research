module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110111000 : formula43885.high.low.high.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110111001 : formula43885.high.low.high.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011011100 : formula43885.high.low.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.high.low.low checked43885_10110111000 checked43885_10110111001
private theorem checked43885_10110111010 : formula43885.high.low.high.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110111011 : formula43885.high.low.high.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011011101 : formula43885.high.low.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.high.low.high checked43885_10110111010 checked43885_10110111011
theorem checked43885_101101110 : formula43885.high.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.high.high.low checked43885_1011011100 checked43885_1011011101
