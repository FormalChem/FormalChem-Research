module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47981_0100000 : formula47981.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0100001 : formula47981.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_010000 : formula47981.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula47981.low.high.low.low.low.low checked47981_0100000 checked47981_0100001
private theorem checked47981_0100010 : formula47981.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0100011 : formula47981.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_010001 : formula47981.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula47981.low.high.low.low.low.high checked47981_0100010 checked47981_0100011
private theorem checked47981_01000 : formula47981.low.high.low.low.low.nonneg = true :=
  Tree.join formula47981.low.high.low.low.low checked47981_010000 checked47981_010001
private theorem checked47981_0100100 : formula47981.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0100101 : formula47981.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_010010 : formula47981.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula47981.low.high.low.low.high.low checked47981_0100100 checked47981_0100101
private theorem checked47981_0100110 : formula47981.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0100111 : formula47981.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_010011 : formula47981.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula47981.low.high.low.low.high.high checked47981_0100110 checked47981_0100111
private theorem checked47981_01001 : formula47981.low.high.low.low.high.nonneg = true :=
  Tree.join formula47981.low.high.low.low.high checked47981_010010 checked47981_010011
private theorem checked47981_0100 : formula47981.low.high.low.low.nonneg = true :=
  Tree.join formula47981.low.high.low.low checked47981_01000 checked47981_01001
private theorem checked47981_0101000 : formula47981.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0101001 : formula47981.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_010100 : formula47981.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula47981.low.high.low.high.low.low checked47981_0101000 checked47981_0101001
private theorem checked47981_0101010 : formula47981.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0101011 : formula47981.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_010101 : formula47981.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula47981.low.high.low.high.low.high checked47981_0101010 checked47981_0101011
private theorem checked47981_01010 : formula47981.low.high.low.high.low.nonneg = true :=
  Tree.join formula47981.low.high.low.high.low checked47981_010100 checked47981_010101
private theorem checked47981_0101100 : formula47981.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0101101 : formula47981.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_010110 : formula47981.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula47981.low.high.low.high.high.low checked47981_0101100 checked47981_0101101
private theorem checked47981_0101110 : formula47981.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0101111 : formula47981.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_010111 : formula47981.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula47981.low.high.low.high.high.high checked47981_0101110 checked47981_0101111
private theorem checked47981_01011 : formula47981.low.high.low.high.high.nonneg = true :=
  Tree.join formula47981.low.high.low.high.high checked47981_010110 checked47981_010111
private theorem checked47981_0101 : formula47981.low.high.low.high.nonneg = true :=
  Tree.join formula47981.low.high.low.high checked47981_01010 checked47981_01011
theorem checked47981_010 : formula47981.low.high.low.nonneg = true :=
  Tree.join formula47981.low.high.low checked47981_0100 checked47981_0101
