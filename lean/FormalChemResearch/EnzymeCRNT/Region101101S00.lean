module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101101000000 : envelope.high.low.high.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101101000001 : envelope.high.low.high.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10110100000 : envelope.high.low.high.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.low.low.low env101101000000 env101101000001
private theorem env10110100001 : envelope.high.low.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1011010000 : envelope.high.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.low.low env10110100000 env10110100001
private theorem env10110100010 : envelope.high.low.high.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10110100011 : envelope.high.low.high.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1011010001 : envelope.high.low.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.low.high env10110100010 env10110100011
private theorem env101101000 : envelope.high.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.low env1011010000 env1011010001
private theorem env10110100100 : envelope.high.low.high.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10110100101 : envelope.high.low.high.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1011010010 : envelope.high.low.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.high.low env10110100100 env10110100101
private theorem env10110100110 : envelope.high.low.high.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10110100111 : envelope.high.low.high.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1011010011 : envelope.high.low.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.high.high env10110100110 env10110100111
private theorem env101101001 : envelope.high.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low.high env1011010010 env1011010011
theorem env10110100 : envelope.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.high.low.low env101101000 env101101001
