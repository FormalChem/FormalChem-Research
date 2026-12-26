module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0001110000 : envelope.low.low.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0001110001 : envelope.low.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env000111000 : envelope.low.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.low.low.low env0001110000 env0001110001
private theorem env000111001 : envelope.low.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env00011100 : envelope.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.low.low env000111000 env000111001
private theorem env000111010 : envelope.low.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env000111011 : envelope.low.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00011101 : envelope.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.low.high env000111010 env000111011
theorem env0001110 : envelope.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.high.low env00011100 env00011101
