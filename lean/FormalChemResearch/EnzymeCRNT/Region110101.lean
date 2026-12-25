module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110101000 : envelope.high.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env110101001 : envelope.high.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11010100 : envelope.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high.low.low env110101000 env110101001
private theorem env110101010 : envelope.high.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env110101011 : envelope.high.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env11010101 : envelope.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high.low.high env110101010 env110101011
private theorem env1101010 : envelope.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high.low env11010100 env11010101
private theorem env110101100 : envelope.high.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env110101101 : envelope.high.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env11010110 : envelope.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high.high.low env110101100 env110101101
private theorem env11010111 : envelope.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1101011 : envelope.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high.high env11010110 env11010111
theorem env110101 : envelope.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.high env1101010 env1101011
