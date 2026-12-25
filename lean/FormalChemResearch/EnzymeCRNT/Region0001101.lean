module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0001101000 : envelope.low.low.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0001101001 : envelope.low.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000110100 : envelope.low.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.high.low.low env0001101000 env0001101001
private theorem env000110101 : envelope.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env00011010 : envelope.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.high.low env000110100 env000110101
private theorem env000110110 : envelope.low.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env000110111 : envelope.low.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00011011 : envelope.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.high.high env000110110 env000110111
theorem env0001101 : envelope.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.high env00011010 env00011011
