module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0011100000 : envelope.low.low.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0011100001 : envelope.low.low.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001110000 : envelope.low.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.low.low.low env0011100000 env0011100001
private theorem env001110001 : envelope.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env00111000 : envelope.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.low.low env001110000 env001110001
private theorem env001110010 : envelope.low.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env001110011 : envelope.low.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env00111001 : envelope.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.low.high env001110010 env001110011
theorem env0011100 : envelope.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.low.low env00111000 env00111001
