module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00000010000 : envelope.low.low.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00000010001 : envelope.low.low.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000001000 : envelope.low.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low.low.low env00000010000 env00000010001
private theorem env00000010010 : envelope.low.low.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00000010011 : envelope.low.low.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0000001001 : envelope.low.low.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low.low.high env00000010010 env00000010011
private theorem env000000100 : envelope.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low.low env0000001000 env0000001001
private theorem env00000010100 : envelope.low.low.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00000010101 : envelope.low.low.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0000001010 : envelope.low.low.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low.high.low env00000010100 env00000010101
private theorem env0000001011 : envelope.low.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env000000101 : envelope.low.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low.high env0000001010 env0000001011
private theorem env00000010 : envelope.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.low env000000100 env000000101
private theorem env00000011000 : envelope.low.low.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00000011001 : envelope.low.low.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0000001100 : envelope.low.low.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.high.low.low env00000011000 env00000011001
private theorem env0000001101 : envelope.low.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env000000110 : envelope.low.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.high.low env0000001100 env0000001101
private theorem env0000001110 : envelope.low.low.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env0000001111 : envelope.low.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env000000111 : envelope.low.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.high.high env0000001110 env0000001111
private theorem env00000011 : envelope.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high.high env000000110 env000000111
theorem env0000001 : envelope.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.high env00000010 env00000011
