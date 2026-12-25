module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110101100 : formula43885.high.low.high.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110101101 : formula43885.high.low.high.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010110 : formula43885.high.low.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.high.high.low checked43885_10110101100 checked43885_10110101101
private theorem checked43885_10110101110 : formula43885.high.low.high.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110101111 : formula43885.high.low.high.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010111 : formula43885.high.low.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.high.high.high checked43885_10110101110 checked43885_10110101111
theorem checked43885_101101011 : formula43885.high.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.high.high checked43885_1011010110 checked43885_1011010111
