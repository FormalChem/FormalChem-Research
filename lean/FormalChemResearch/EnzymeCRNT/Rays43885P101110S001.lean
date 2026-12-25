module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10111000100 : formula43885.high.low.high.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111000101 : formula43885.high.low.high.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100010 : formula43885.high.low.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.low.high.low checked43885_10111000100 checked43885_10111000101
private theorem checked43885_10111000110 : formula43885.high.low.high.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111000111 : formula43885.high.low.high.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100011 : formula43885.high.low.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.low.high.high checked43885_10111000110 checked43885_10111000111
theorem checked43885_101110001 : formula43885.high.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.low.high checked43885_1011100010 checked43885_1011100011
