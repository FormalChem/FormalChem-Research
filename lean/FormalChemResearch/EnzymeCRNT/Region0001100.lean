module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env00011000000 : envelope.low.low.low.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env00011000001 : envelope.low.low.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0001100000 : envelope.low.low.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.low.low.low env00011000000 env00011000001
private theorem env0001100001 : envelope.low.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env000110000 : envelope.low.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.low.low env0001100000 env0001100001
private theorem env0001100010 : envelope.low.low.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0001100011 : envelope.low.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env000110001 : envelope.low.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.low.high env0001100010 env0001100011
private theorem env00011000 : envelope.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.low env000110000 env000110001
private theorem env0001100100 : envelope.low.low.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0001100101 : envelope.low.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env000110010 : envelope.low.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.high.low env0001100100 env0001100101
private theorem env000110011 : envelope.low.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env00011001 : envelope.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low.high env000110010 env000110011
theorem env0001100 : envelope.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.low.low.high.high.low.low env00011000 env00011001
