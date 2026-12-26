module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110011000 : envelope.high.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env110011001 : envelope.high.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11001100 : envelope.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high.low.low env110011000 env110011001
private theorem env110011010 : envelope.high.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env110011011 : envelope.high.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env11001101 : envelope.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high.low.high env110011010 env110011011
private theorem env1100110 : envelope.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high.low env11001100 env11001101
private theorem env110011100 : envelope.high.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env110011101 : envelope.high.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env11001110 : envelope.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high.high.low env110011100 env110011101
private theorem env11001111 : envelope.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1100111 : envelope.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high.high env11001110 env11001111
theorem env110011 : envelope.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.high env1100110 env1100111
