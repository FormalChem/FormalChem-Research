module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env001111000 : envelope.low.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env001111001 : envelope.low.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env00111100 : envelope.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high.low.low env001111000 env001111001
private theorem env001111010 : envelope.low.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env001111011 : envelope.low.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00111101 : envelope.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high.low.high env001111010 env001111011
private theorem env0011110 : envelope.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high.low env00111100 env00111101
private theorem env001111100 : envelope.low.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env001111101 : envelope.low.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env00111110 : envelope.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high.high.low env001111100 env001111101
private theorem env00111111 : envelope.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env0011111 : envelope.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high.high env00111110 env00111111
theorem env001111 : envelope.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.low.high.high.high.high env0011110 env0011111
