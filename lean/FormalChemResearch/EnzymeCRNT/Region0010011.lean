module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0010011000 : envelope.low.low.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0010011001 : envelope.low.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env001001100 : envelope.low.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.high.low.low env0010011000 env0010011001
private theorem env001001101 : envelope.low.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00100110 : envelope.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.high.low env001001100 env001001101
private theorem env001001110 : envelope.low.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env001001111 : envelope.low.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env00100111 : envelope.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.high.high env001001110 env001001111
theorem env0010011 : envelope.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.high env00100110 env00100111
