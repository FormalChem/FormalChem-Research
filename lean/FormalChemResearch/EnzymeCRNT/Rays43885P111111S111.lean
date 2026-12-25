module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11111111100 : formula43885.high.high.high.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11111111101 : formula43885.high.high.high.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1111111110 : formula43885.high.high.high.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.high.high.low checked43885_11111111100 checked43885_11111111101
private theorem checked43885_11111111110 : formula43885.high.high.high.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11111111111 : formula43885.high.high.high.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1111111111 : formula43885.high.high.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.high.high.high checked43885_11111111110 checked43885_11111111111
theorem checked43885_111111111 : formula43885.high.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.high.high.high.high.high.high checked43885_1111111110 checked43885_1111111111
