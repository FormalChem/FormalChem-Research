module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0011001000 : envelope.low.low.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0011001001 : envelope.low.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env001100100 : envelope.low.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.high.low.low env0011001000 env0011001001
private theorem env001100101 : envelope.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env00110010 : envelope.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.high.low env001100100 env001100101
private theorem env001100110 : envelope.low.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env001100111 : envelope.low.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env00110011 : envelope.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.high.high env001100110 env001100111
theorem env0011001 : envelope.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.low.low.high env00110010 env00110011
