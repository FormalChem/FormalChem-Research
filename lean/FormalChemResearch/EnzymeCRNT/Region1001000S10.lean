module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100100010000 : envelope.high.low.low.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100100010001 : envelope.high.low.low.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10010001000 : envelope.high.low.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low.low.low env100100010000 env100100010001
private theorem env100100010010 : envelope.high.low.low.high.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env100100010011 : envelope.high.low.low.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10010001001 : envelope.high.low.low.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low.low.high env100100010010 env100100010011
private theorem env1001000100 : envelope.high.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low.low env10010001000 env10010001001
private theorem env100100010100 : envelope.high.low.low.high.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env100100010101 : envelope.high.low.low.high.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10010001010 : envelope.high.low.low.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low.high.low env100100010100 env100100010101
private theorem env10010001011 : envelope.high.low.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1001000101 : envelope.high.low.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low.high env10010001010 env10010001011
theorem env100100010 : envelope.high.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.low env1001000100 env1001000101
