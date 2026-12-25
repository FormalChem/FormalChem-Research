module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110110000 : envelope.high.low.high.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env10110110001 : envelope.high.low.high.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1011011000 : envelope.high.low.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.low.low env10110110000 env10110110001
private theorem env10110110010 : envelope.high.low.high.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10110110011 : envelope.high.low.high.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1011011001 : envelope.high.low.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.low.high env10110110010 env10110110011
private theorem env101101100 : envelope.high.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.low env1011011000 env1011011001
private theorem env10110110100 : envelope.high.low.high.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10110110101 : envelope.high.low.high.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1011011010 : envelope.high.low.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.high.low env10110110100 env10110110101
private theorem env10110110110 : envelope.high.low.high.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10110110111 : envelope.high.low.high.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1011011011 : envelope.high.low.high.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.high.high env10110110110 env10110110111
private theorem env101101101 : envelope.high.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low.high env1011011010 env1011011011
theorem env10110110 : envelope.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.high.low env101101100 env101101101
