module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0144

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0010010001 : envelope.low.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001001000 : envelope.low.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low.low.low env0010010000 env0010010001
private theorem env0010010010 : envelope.low.low.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0010010011 : envelope.low.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env001001001 : envelope.low.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low.low.high env0010010010 env0010010011
private theorem env00100100 : envelope.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low.low env001001000 env001001001
private theorem env0010010100 : envelope.low.low.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0010010101 : envelope.low.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env001001010 : envelope.low.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low.high.low env0010010100 env0010010101
private theorem env001001011 : envelope.low.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env00100101 : envelope.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low.high env001001010 env001001011
theorem env0010010 : envelope.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.low.high.low env00100100 env00100101
