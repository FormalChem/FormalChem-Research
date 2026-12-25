module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47981_0010000 : formula47981.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0010001 : formula47981.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_001000 : formula47981.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula47981.low.low.high.low.low.low checked47981_0010000 checked47981_0010001
private theorem checked47981_0010010 : formula47981.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0010011 : formula47981.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_001001 : formula47981.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula47981.low.low.high.low.low.high checked47981_0010010 checked47981_0010011
private theorem checked47981_00100 : formula47981.low.low.high.low.low.nonneg = true :=
  Tree.join formula47981.low.low.high.low.low checked47981_001000 checked47981_001001
private theorem checked47981_0010100 : formula47981.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0010101 : formula47981.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_001010 : formula47981.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula47981.low.low.high.low.high.low checked47981_0010100 checked47981_0010101
private theorem checked47981_0010110 : formula47981.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0010111 : formula47981.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_001011 : formula47981.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula47981.low.low.high.low.high.high checked47981_0010110 checked47981_0010111
private theorem checked47981_00101 : formula47981.low.low.high.low.high.nonneg = true :=
  Tree.join formula47981.low.low.high.low.high checked47981_001010 checked47981_001011
private theorem checked47981_0010 : formula47981.low.low.high.low.nonneg = true :=
  Tree.join formula47981.low.low.high.low checked47981_00100 checked47981_00101
private theorem checked47981_0011000 : formula47981.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0011001 : formula47981.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked47981_001100 : formula47981.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula47981.low.low.high.high.low.low checked47981_0011000 checked47981_0011001
private theorem checked47981_0011010 : formula47981.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0011011 : formula47981.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked47981_001101 : formula47981.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula47981.low.low.high.high.low.high checked47981_0011010 checked47981_0011011
private theorem checked47981_00110 : formula47981.low.low.high.high.low.nonneg = true :=
  Tree.join formula47981.low.low.high.high.low checked47981_001100 checked47981_001101
private theorem checked47981_0011100 : formula47981.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked47981_0011101 : formula47981.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked47981_001110 : formula47981.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula47981.low.low.high.high.high.low checked47981_0011100 checked47981_0011101
private theorem checked47981_0011110 : formula47981.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked47981_0011111 : formula47981.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked47981_001111 : formula47981.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula47981.low.low.high.high.high.high checked47981_0011110 checked47981_0011111
private theorem checked47981_00111 : formula47981.low.low.high.high.high.nonneg = true :=
  Tree.join formula47981.low.low.high.high.high checked47981_001110 checked47981_001111
private theorem checked47981_0011 : formula47981.low.low.high.high.nonneg = true :=
  Tree.join formula47981.low.low.high.high checked47981_00110 checked47981_00111
theorem checked47981_001 : formula47981.low.low.high.nonneg = true :=
  Tree.join formula47981.low.low.high checked47981_0010 checked47981_0011
