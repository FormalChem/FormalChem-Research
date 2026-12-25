module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11111011100 : formula43885.high.high.high.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11111011101 : formula43885.high.high.high.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111101110 : formula43885.high.high.high.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high.high.high.low checked43885_11111011100 checked43885_11111011101
private theorem checked43885_11111011110 : formula43885.high.high.high.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11111011111 : formula43885.high.high.high.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111101111 : formula43885.high.high.high.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high.high.high.high checked43885_11111011110 checked43885_11111011111
theorem checked43885_111110111 : formula43885.high.high.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.low.high.high.high checked43885_1111101110 checked43885_1111101111
