module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101101000 : envelope.high.low.high.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10101101001 : envelope.high.low.high.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010110100 : envelope.high.low.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.low.low env10101101000 env10101101001
private theorem env10101101010 : envelope.high.low.high.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10101101011 : envelope.high.low.high.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010110101 : envelope.high.low.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.low.high env10101101010 env10101101011
private theorem env101011010 : envelope.high.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.low env1010110100 env1010110101
private theorem env10101101100 : envelope.high.low.high.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10101101101 : envelope.high.low.high.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010110110 : envelope.high.low.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.high.low env10101101100 env10101101101
private theorem env10101101110 : envelope.high.low.high.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10101101111 : envelope.high.low.high.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010110111 : envelope.high.low.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.high.high env10101101110 env10101101111
private theorem env101011011 : envelope.high.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high.high env1010110110 env1010110111
theorem env10101101 : envelope.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.high.low.high env101011010 env101011011
