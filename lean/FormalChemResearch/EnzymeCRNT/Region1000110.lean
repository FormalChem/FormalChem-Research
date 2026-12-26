module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0564

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1000110000 : envelope.high.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env1000110001 : envelope.high.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env100011000 : envelope.high.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.high.low.low.low env1000110000 env1000110001
private theorem env100011001 : envelope.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10001100 : envelope.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.high.low.low env100011000 env100011001
private theorem env1000110101 : envelope.high.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env100011010 : envelope.high.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.high.low.high.low env1000110100 env1000110101
private theorem env100011011 : envelope.high.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env10001101 : envelope.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.high.low.high env100011010 env100011011
theorem env1000110 : envelope.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.high.low env10001100 env10001101
