module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10111001100 : formula43885.high.low.high.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111001101 : formula43885.high.low.high.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100110 : formula43885.high.low.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.high.low checked43885_10111001100 checked43885_10111001101
private theorem checked43885_10111001110 : formula43885.high.low.high.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111001111 : formula43885.high.low.high.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011100111 : formula43885.high.low.high.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.high.high checked43885_10111001110 checked43885_10111001111
theorem checked43885_101110011 : formula43885.high.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.low.low.high.high checked43885_1011100110 checked43885_1011100111
