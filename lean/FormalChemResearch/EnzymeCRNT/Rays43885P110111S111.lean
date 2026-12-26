module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11011111100 : formula43885.high.high.low.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11011111101 : formula43885.high.high.low.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101111110 : formula43885.high.high.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high.high.high.low checked43885_11011111100 checked43885_11011111101
private theorem checked43885_11011111110 : formula43885.high.high.low.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11011111111 : formula43885.high.high.low.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101111111 : formula43885.high.high.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high.high.high.high checked43885_11011111110 checked43885_11011111111
theorem checked43885_110111111 : formula43885.high.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.high.high.high.high.high checked43885_1101111110 checked43885_1101111111
