module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00010000000 : envelope.low.low.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00010000001 : envelope.low.low.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0001000000 : envelope.low.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low.low.low env00010000000 env00010000001
private theorem env00010000010 : envelope.low.low.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00010000011 : envelope.low.low.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0001000001 : envelope.low.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low.low.high env00010000010 env00010000011
private theorem env000100000 : envelope.low.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low.low env0001000000 env0001000001
private theorem env00010000100 : envelope.low.low.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00010000101 : envelope.low.low.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0001000010 : envelope.low.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low.high.low env00010000100 env00010000101
private theorem env0001000011 : envelope.low.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000100001 : envelope.low.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low.high env0001000010 env0001000011
private theorem env00010000 : envelope.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.low env000100000 env000100001
private theorem env00010001000 : envelope.low.low.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00010001001 : envelope.low.low.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0001000100 : envelope.low.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.high.low.low env00010001000 env00010001001
private theorem env0001000101 : envelope.low.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000100010 : envelope.low.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.high.low env0001000100 env0001000101
private theorem env0001000110 : envelope.low.low.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env0001000111 : envelope.low.low.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env000100011 : envelope.low.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.high.high env0001000110 env0001000111
private theorem env00010001 : envelope.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low.high env000100010 env000100011
theorem env0001000 : envelope.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.low env00010000 env00010001
