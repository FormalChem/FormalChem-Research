module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10111001000 : formula43885.high.low.high.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111001001 : formula43885.high.low.high.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100100 : formula43885.high.low.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.low.low checked43885_10111001000 checked43885_10111001001
private theorem checked43885_10111001010 : formula43885.high.low.high.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111001011 : formula43885.high.low.high.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100101 : formula43885.high.low.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.low.high checked43885_10111001010 checked43885_10111001011
theorem checked43885_101110010 : formula43885.high.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.low checked43885_1011100100 checked43885_1011100101
