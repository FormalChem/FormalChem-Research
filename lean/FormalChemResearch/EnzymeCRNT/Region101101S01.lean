module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110101000 : envelope.high.low.high.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10110101001 : envelope.high.low.high.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1011010100 : envelope.high.low.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.low.low env10110101000 env10110101001
private theorem env10110101010 : envelope.high.low.high.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10110101011 : envelope.high.low.high.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1011010101 : envelope.high.low.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.low.high env10110101010 env10110101011
private theorem env101101010 : envelope.high.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.low env1011010100 env1011010101
private theorem env10110101100 : envelope.high.low.high.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10110101101 : envelope.high.low.high.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1011010110 : envelope.high.low.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.high.low env10110101100 env10110101101
private theorem env10110101110 : envelope.high.low.high.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10110101111 : envelope.high.low.high.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1011010111 : envelope.high.low.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.high.high env10110101110 env10110101111
private theorem env101101011 : envelope.high.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high.high env1011010110 env1011010111
theorem env10110101 : envelope.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.high env101101010 env101101011
