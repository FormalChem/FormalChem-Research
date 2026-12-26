module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47741_0100000 : formula47741.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0100001 : formula47741.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_010000 : formula47741.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula47741.low.high.low.low.low.low checked47741_0100000 checked47741_0100001
private theorem checked47741_0100010 : formula47741.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0100011 : formula47741.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_010001 : formula47741.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula47741.low.high.low.low.low.high checked47741_0100010 checked47741_0100011
private theorem checked47741_01000 : formula47741.low.high.low.low.low.nonneg = true :=
  Tree.join formula47741.low.high.low.low.low checked47741_010000 checked47741_010001
private theorem checked47741_0100100 : formula47741.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0100101 : formula47741.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_010010 : formula47741.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula47741.low.high.low.low.high.low checked47741_0100100 checked47741_0100101
private theorem checked47741_0100110 : formula47741.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0100111 : formula47741.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_010011 : formula47741.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula47741.low.high.low.low.high.high checked47741_0100110 checked47741_0100111
private theorem checked47741_01001 : formula47741.low.high.low.low.high.nonneg = true :=
  Tree.join formula47741.low.high.low.low.high checked47741_010010 checked47741_010011
private theorem checked47741_0100 : formula47741.low.high.low.low.nonneg = true :=
  Tree.join formula47741.low.high.low.low checked47741_01000 checked47741_01001
private theorem checked47741_0101000 : formula47741.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0101001 : formula47741.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47741_010100 : formula47741.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula47741.low.high.low.high.low.low checked47741_0101000 checked47741_0101001
private theorem checked47741_0101010 : formula47741.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0101011 : formula47741.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47741_010101 : formula47741.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula47741.low.high.low.high.low.high checked47741_0101010 checked47741_0101011
private theorem checked47741_01010 : formula47741.low.high.low.high.low.nonneg = true :=
  Tree.join formula47741.low.high.low.high.low checked47741_010100 checked47741_010101
private theorem checked47741_0101100 : formula47741.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47741_0101101 : formula47741.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47741_010110 : formula47741.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula47741.low.high.low.high.high.low checked47741_0101100 checked47741_0101101
private theorem checked47741_0101110 : formula47741.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47741_0101111 : formula47741.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47741_010111 : formula47741.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula47741.low.high.low.high.high.high checked47741_0101110 checked47741_0101111
private theorem checked47741_01011 : formula47741.low.high.low.high.high.nonneg = true :=
  Tree.join formula47741.low.high.low.high.high checked47741_010110 checked47741_010111
private theorem checked47741_0101 : formula47741.low.high.low.high.nonneg = true :=
  Tree.join formula47741.low.high.low.high checked47741_01010 checked47741_01011
theorem checked47741_010 : formula47741.low.high.low.nonneg = true :=
  Tree.join formula47741.low.high.low checked47741_0100 checked47741_0101
