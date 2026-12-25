module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00100000000 : envelope.low.low.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00100000001 : envelope.low.low.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0010000000 : envelope.low.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low.low.low env00100000000 env00100000001
private theorem env00100000010 : envelope.low.low.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env00100000011 : envelope.low.low.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0010000001 : envelope.low.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low.low.high env00100000010 env00100000011
private theorem env001000000 : envelope.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low.low env0010000000 env0010000001
private theorem env00100000100 : envelope.low.low.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env00100000101 : envelope.low.low.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0010000010 : envelope.low.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low.high.low env00100000100 env00100000101
private theorem env0010000011 : envelope.low.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env001000001 : envelope.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low.high env0010000010 env0010000011
private theorem env00100000 : envelope.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.low env001000000 env001000001
private theorem env00100001000 : envelope.low.low.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env00100001001 : envelope.low.low.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0010000100 : envelope.low.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.high.low.low env00100001000 env00100001001
private theorem env0010000101 : envelope.low.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env001000010 : envelope.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.high.low env0010000100 env0010000101
private theorem env0010000110 : envelope.low.low.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env0010000111 : envelope.low.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env001000011 : envelope.low.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.high.high env0010000110 env0010000111
private theorem env00100001 : envelope.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low.high env001000010 env001000011
theorem env0010000 : envelope.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.low env00100000 env00100001
