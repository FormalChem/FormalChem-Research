module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00000110000 : envelope.low.low.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00000110001 : envelope.low.low.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000011000 : envelope.low.low.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.low.low.low env00000110000 env00000110001
private theorem env0000011001 : envelope.low.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000001100 : envelope.low.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.low.low env0000011000 env0000011001
private theorem env0000011010 : envelope.low.low.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env0000011011 : envelope.low.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env000001101 : envelope.low.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.low.high env0000011010 env0000011011
private theorem env00000110 : envelope.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.low env000001100 env000001101
private theorem env0000011100 : envelope.low.low.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env0000011101 : envelope.low.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env000001110 : envelope.low.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.high.low env0000011100 env0000011101
private theorem env000001111 : envelope.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00000111 : envelope.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high.high env000001110 env000001111
theorem env0000011 : envelope.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.high.high env00000110 env00000111
