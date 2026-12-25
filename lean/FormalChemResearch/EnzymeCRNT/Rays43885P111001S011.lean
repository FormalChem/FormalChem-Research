module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11100101100 : formula43885.high.high.high.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100101101 : formula43885.high.high.high.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110010110 : formula43885.high.high.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.high.low checked43885_11100101100 checked43885_11100101101
private theorem checked43885_11100101110 : formula43885.high.high.high.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100101111 : formula43885.high.high.high.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110010111 : formula43885.high.high.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.high.high checked43885_11100101110 checked43885_11100101111
theorem checked43885_111001011 : formula43885.high.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.high.low.high.high checked43885_1110010110 checked43885_1110010111
