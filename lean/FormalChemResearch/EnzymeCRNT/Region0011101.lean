module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env001110100 : envelope.low.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env001110101 : envelope.low.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env00111010 : envelope.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.high.low env001110100 env001110101
private theorem env001110110 : envelope.low.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env001110111 : envelope.low.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00111011 : envelope.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.high.high env001110110 env001110111
theorem env0011101 : envelope.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.high env00111010 env00111011
