module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00101000000 : envelope.low.low.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00101000001 : envelope.low.low.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0010100000 : envelope.low.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.low.low.low env00101000000 env00101000001
private theorem env0010100001 : envelope.low.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env001010000 : envelope.low.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.low.low env0010100000 env0010100001
private theorem env0010100010 : envelope.low.low.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0010100011 : envelope.low.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env001010001 : envelope.low.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.low.high env0010100010 env0010100011
private theorem env00101000 : envelope.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.low env001010000 env001010001
private theorem env0010100100 : envelope.low.low.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0010100101 : envelope.low.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env001010010 : envelope.low.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.high.low env0010100100 env0010100101
private theorem env001010011 : envelope.low.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env00101001 : envelope.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low.high env001010010 env001010011
theorem env0010100 : envelope.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.high.low.high.low.low env00101000 env00101001
