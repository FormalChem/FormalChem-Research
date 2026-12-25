module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101001100000 : envelope.high.low.high.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101001100001 : envelope.high.low.high.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100110000 : envelope.high.low.high.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.low.low.low env101001100000 env101001100001
private theorem env10100110001 : envelope.high.low.high.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1010011000 : envelope.high.low.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.low.low env10100110000 env10100110001
private theorem env10100110010 : envelope.high.low.high.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10100110011 : envelope.high.low.high.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010011001 : envelope.high.low.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.low.high env10100110010 env10100110011
theorem env101001100 : envelope.high.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.low env1010011000 env1010011001
