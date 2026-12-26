module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11101110100 : formula43885.high.high.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11101110101 : formula43885.high.high.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110111010 : formula43885.high.high.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high.low.high.low checked43885_11101110100 checked43885_11101110101
private theorem checked43885_11101110110 : formula43885.high.high.high.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11101110111 : formula43885.high.high.high.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110111011 : formula43885.high.high.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high.low.high.high checked43885_11101110110 checked43885_11101110111
theorem checked43885_111011101 : formula43885.high.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.high.high.high.low.high checked43885_1110111010 checked43885_1110111011
