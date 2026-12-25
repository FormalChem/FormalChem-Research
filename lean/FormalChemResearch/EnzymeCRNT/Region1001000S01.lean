module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100100001000 : envelope.high.low.low.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env100100001001 : envelope.high.low.low.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10010000100 : envelope.high.low.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high.low.low env100100001000 env100100001001
private theorem env100100001010 : envelope.high.low.low.high.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env100100001011 : envelope.high.low.low.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env10010000101 : envelope.high.low.low.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high.low.high env100100001010 env100100001011
private theorem env1001000010 : envelope.high.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high.low env10010000100 env10010000101
private theorem env100100001100 : envelope.high.low.low.high.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env100100001101 : envelope.high.low.low.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env10010000110 : envelope.high.low.low.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high.high.low env100100001100 env100100001101
private theorem env10010000111 : envelope.high.low.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1001000011 : envelope.high.low.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high.high env10010000110 env10010000111
theorem env100100001 : envelope.high.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.high env1001000010 env1001000011
