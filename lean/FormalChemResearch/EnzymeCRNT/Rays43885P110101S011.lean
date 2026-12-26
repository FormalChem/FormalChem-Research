module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11010101100 : formula43885.high.high.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010101101 : formula43885.high.high.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101010110 : formula43885.high.high.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low.high.high.low checked43885_11010101100 checked43885_11010101101
private theorem checked43885_11010101110 : formula43885.high.high.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010101111 : formula43885.high.high.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101010111 : formula43885.high.high.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low.high.high.high checked43885_11010101110 checked43885_11010101111
theorem checked43885_110101011 : formula43885.high.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.high.low.high.high checked43885_1101010110 checked43885_1101010111
