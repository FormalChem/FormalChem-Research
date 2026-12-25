module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env111001000 : envelope.high.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env111001001 : envelope.high.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11100100 : envelope.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high.low.low env111001000 env111001001
private theorem env111001010 : envelope.high.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env111001011 : envelope.high.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env11100101 : envelope.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high.low.high env111001010 env111001011
private theorem env1110010 : envelope.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high.low env11100100 env11100101
private theorem env111001100 : envelope.high.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env111001101 : envelope.high.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env11100110 : envelope.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high.high.low env111001100 env111001101
private theorem env11100111 : envelope.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1110011 : envelope.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high.high env11100110 env11100111
theorem env111001 : envelope.high.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.high env1110010 env1110011
