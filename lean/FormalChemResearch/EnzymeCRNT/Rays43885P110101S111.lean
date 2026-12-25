module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11010111100 : formula43885.high.high.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010111101 : formula43885.high.high.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101011110 : formula43885.high.high.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high.high.high.low checked43885_11010111100 checked43885_11010111101
private theorem checked43885_11010111110 : formula43885.high.high.low.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010111111 : formula43885.high.high.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101011111 : formula43885.high.high.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high.high.high.high checked43885_11010111110 checked43885_11010111111
theorem checked43885_110101111 : formula43885.high.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.high.high.high checked43885_1101011110 checked43885_1101011111
