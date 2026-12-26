module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110110000 : envelope.high.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env110110001 : envelope.high.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11011000 : envelope.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low.low.low env110110000 env110110001
private theorem env110110010 : envelope.high.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env110110011 : envelope.high.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11011001 : envelope.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low.low.high env110110010 env110110011
private theorem env1101100 : envelope.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low.low env11011000 env11011001
private theorem env110110100 : envelope.high.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env110110101 : envelope.high.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11011010 : envelope.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low.high.low env110110100 env110110101
private theorem env11011011 : envelope.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1101101 : envelope.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low.high env11011010 env11011011
private theorem env110110 : envelope.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.low env1101100 env1101101
private theorem env110111000 : envelope.high.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env110111001 : envelope.high.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11011100 : envelope.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.high.low.low env110111000 env110111001
private theorem env11011101 : envelope.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1101110 : envelope.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.high.low env11011100 env11011101
private theorem env1101111 : envelope.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env110111 : envelope.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.high.high env1101110 env1101111
theorem env11011 : envelope.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.high env110110 env110111
