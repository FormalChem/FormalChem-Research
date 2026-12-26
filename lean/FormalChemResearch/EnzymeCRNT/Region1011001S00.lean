module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101100100000 : envelope.high.low.high.high.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101100100001 : envelope.high.low.high.high.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10110010000 : envelope.high.low.high.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.low.low.low env101100100000 env101100100001
private theorem env10110010001 : envelope.high.low.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1011001000 : envelope.high.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.low.low env10110010000 env10110010001
private theorem env10110010010 : envelope.high.low.high.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10110010011 : envelope.high.low.high.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1011001001 : envelope.high.low.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.low.high env10110010010 env10110010011
theorem env101100100 : envelope.high.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.low env1011001000 env1011001001
