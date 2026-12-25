module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00100010000 : envelope.low.low.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00100010001 : envelope.low.low.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0010001000 : envelope.low.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.low.low.low env00100010000 env00100010001
private theorem env0010001001 : envelope.low.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env001000100 : envelope.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.low.low env0010001000 env0010001001
private theorem env0010001010 : envelope.low.low.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env0010001011 : envelope.low.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env001000101 : envelope.low.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.low.high env0010001010 env0010001011
private theorem env00100010 : envelope.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.low env001000100 env001000101
private theorem env0010001100 : envelope.low.low.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env0010001101 : envelope.low.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env001000110 : envelope.low.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.high.low env0010001100 env0010001101
private theorem env001000111 : envelope.low.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00100011 : envelope.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high.high env001000110 env001000111
theorem env0010001 : envelope.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.low.high env00100010 env00100011
