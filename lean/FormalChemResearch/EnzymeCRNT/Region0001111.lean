module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env000111100 : envelope.low.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env000111101 : envelope.low.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00011110 : envelope.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.high.low env000111100 env000111101
private theorem env000111110 : envelope.low.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env000111111 : envelope.low.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00011111 : envelope.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.high.high env000111110 env000111111
theorem env0001111 : envelope.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.high env00011110 env00011111
