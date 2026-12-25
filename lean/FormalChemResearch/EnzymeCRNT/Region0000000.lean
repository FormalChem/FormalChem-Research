module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0007

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00000000000 : envelope.low.low.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00000000001 : envelope.low.low.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000000000 : envelope.low.low.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.low.low env00000000000 env00000000001
private theorem env00000000010 : envelope.low.low.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00000000011 : envelope.low.low.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0000000001 : envelope.low.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.low.high env00000000010 env00000000011
private theorem env000000000 : envelope.low.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.low env0000000000 env0000000001
private theorem env00000000100 : envelope.low.low.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00000000101 : envelope.low.low.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0000000010 : envelope.low.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.high.low env00000000100 env00000000101
private theorem env00000000110 : envelope.low.low.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env00000000111 : envelope.low.low.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env0000000011 : envelope.low.low.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.high.high env00000000110 env00000000111
private theorem env000000001 : envelope.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low.high env0000000010 env0000000011
private theorem env00000000 : envelope.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.low env000000000 env000000001
private theorem env00000001000 : envelope.low.low.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00000001001 : envelope.low.low.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0000000100 : envelope.low.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high.low.low env00000001000 env00000001001
private theorem env00000001010 : envelope.low.low.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env00000001011 : envelope.low.low.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env0000000101 : envelope.low.low.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high.low.high env00000001010 env00000001011
private theorem env000000010 : envelope.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high.low env0000000100 env0000000101
private theorem env00000001100 : envelope.low.low.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env00000001101 : envelope.low.low.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env0000000110 : envelope.low.low.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high.high.low env00000001100 env00000001101
private theorem env000000011 : envelope.low.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high.high env0000000110 env0000000111
private theorem env00000001 : envelope.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low.high env000000010 env000000011
theorem env0000000 : envelope.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.low.low.low env00000000 env00000001
