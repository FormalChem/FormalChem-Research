module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00010010000 : envelope.low.low.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00010010001 : envelope.low.low.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0001001000 : envelope.low.low.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.low.low.low env00010010000 env00010010001
private theorem env0001001001 : envelope.low.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env000100100 : envelope.low.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.low.low env0001001000 env0001001001
private theorem env0001001010 : envelope.low.low.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env0001001011 : envelope.low.low.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env000100101 : envelope.low.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.low.high env0001001010 env0001001011
private theorem env00010010 : envelope.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.low env000100100 env000100101
private theorem env0001001100 : envelope.low.low.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env0001001101 : envelope.low.low.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env000100110 : envelope.low.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.high.low env0001001100 env0001001101
private theorem env000100111 : envelope.low.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00010011 : envelope.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high.high env000100110 env000100111
theorem env0001001 : envelope.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.low.low.high env00010010 env00010011
