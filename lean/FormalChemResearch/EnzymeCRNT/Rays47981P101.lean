module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47981_1010000 : formula47981.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1010001 : formula47981.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_101000 : formula47981.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula47981.high.low.high.low.low.low checked47981_1010000 checked47981_1010001
private theorem checked47981_1010010 : formula47981.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1010011 : formula47981.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_101001 : formula47981.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula47981.high.low.high.low.low.high checked47981_1010010 checked47981_1010011
private theorem checked47981_10100 : formula47981.high.low.high.low.low.nonneg = true :=
  Tree.join formula47981.high.low.high.low.low checked47981_101000 checked47981_101001
private theorem checked47981_1010100 : formula47981.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1010101 : formula47981.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_101010 : formula47981.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula47981.high.low.high.low.high.low checked47981_1010100 checked47981_1010101
private theorem checked47981_1010110 : formula47981.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1010111 : formula47981.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_101011 : formula47981.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula47981.high.low.high.low.high.high checked47981_1010110 checked47981_1010111
private theorem checked47981_10101 : formula47981.high.low.high.low.high.nonneg = true :=
  Tree.join formula47981.high.low.high.low.high checked47981_101010 checked47981_101011
private theorem checked47981_1010 : formula47981.high.low.high.low.nonneg = true :=
  Tree.join formula47981.high.low.high.low checked47981_10100 checked47981_10101
private theorem checked47981_1011000 : formula47981.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1011001 : formula47981.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_101100 : formula47981.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula47981.high.low.high.high.low.low checked47981_1011000 checked47981_1011001
private theorem checked47981_1011010 : formula47981.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1011011 : formula47981.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_101101 : formula47981.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula47981.high.low.high.high.low.high checked47981_1011010 checked47981_1011011
private theorem checked47981_10110 : formula47981.high.low.high.high.low.nonneg = true :=
  Tree.join formula47981.high.low.high.high.low checked47981_101100 checked47981_101101
private theorem checked47981_1011100 : formula47981.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_1011101 : formula47981.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_101110 : formula47981.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula47981.high.low.high.high.high.low checked47981_1011100 checked47981_1011101
private theorem checked47981_1011110 : formula47981.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_1011111 : formula47981.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_101111 : formula47981.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula47981.high.low.high.high.high.high checked47981_1011110 checked47981_1011111
private theorem checked47981_10111 : formula47981.high.low.high.high.high.nonneg = true :=
  Tree.join formula47981.high.low.high.high.high checked47981_101110 checked47981_101111
private theorem checked47981_1011 : formula47981.high.low.high.high.nonneg = true :=
  Tree.join formula47981.high.low.high.high checked47981_10110 checked47981_10111
theorem checked47981_101 : formula47981.high.low.high.nonneg = true :=
  Tree.join formula47981.high.low.high checked47981_1010 checked47981_1011
