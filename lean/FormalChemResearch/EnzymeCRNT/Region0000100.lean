module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00001000000 : envelope.low.low.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00001000001 : envelope.low.low.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0000100000 : envelope.low.low.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low.low.low env00001000000 env00001000001
private theorem env00001000010 : envelope.low.low.low.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00001000011 : envelope.low.low.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0000100001 : envelope.low.low.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low.low.high env00001000010 env00001000011
private theorem env000010000 : envelope.low.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low.low env0000100000 env0000100001
private theorem env00001000100 : envelope.low.low.low.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00001000101 : envelope.low.low.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0000100010 : envelope.low.low.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low.high.low env00001000100 env00001000101
private theorem env0000100011 : envelope.low.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000010001 : envelope.low.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low.high env0000100010 env0000100011
private theorem env00001000 : envelope.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.low env000010000 env000010001
private theorem env00001001000 : envelope.low.low.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00001001001 : envelope.low.low.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0000100100 : envelope.low.low.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.high.low.low env00001001000 env00001001001
private theorem env0000100101 : envelope.low.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000010010 : envelope.low.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.high.low env0000100100 env0000100101
private theorem env0000100110 : envelope.low.low.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env0000100111 : envelope.low.low.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env000010011 : envelope.low.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.high.high env0000100110 env0000100111
private theorem env00001001 : envelope.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low.high env000010010 env000010011
theorem env0000100 : envelope.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.low.high.low.low env00001000 env00001001
