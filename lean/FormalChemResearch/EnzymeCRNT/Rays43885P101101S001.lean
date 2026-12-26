module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110100100 : formula43885.high.low.high.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110100101 : formula43885.high.low.high.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010010 : formula43885.high.low.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.high.low checked43885_10110100100 checked43885_10110100101
private theorem checked43885_10110100110 : formula43885.high.low.high.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110100111 : formula43885.high.low.high.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011010011 : formula43885.high.low.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.high.high checked43885_10110100110 checked43885_10110100111
theorem checked43885_101101001 : formula43885.high.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.high.low.low.high checked43885_1011010010 checked43885_1011010011
