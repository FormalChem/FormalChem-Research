module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00110100000 : formula43885.low.low.high.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110100001 : formula43885.low.low.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010000 : formula43885.low.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.low.low checked43885_00110100000 checked43885_00110100001
private theorem checked43885_00110100010 : formula43885.low.low.high.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110100011 : formula43885.low.low.high.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010001 : formula43885.low.low.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.low.high checked43885_00110100010 checked43885_00110100011
private theorem checked43885_001101000 : formula43885.low.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.low checked43885_0011010000 checked43885_0011010001
private theorem checked43885_00110100100 : formula43885.low.low.high.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110100101 : formula43885.low.low.high.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010010 : formula43885.low.low.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.high.low checked43885_00110100100 checked43885_00110100101
private theorem checked43885_00110100110 : formula43885.low.low.high.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110100111 : formula43885.low.low.high.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010011 : formula43885.low.low.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.high.high checked43885_00110100110 checked43885_00110100111
private theorem checked43885_001101001 : formula43885.low.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low.high checked43885_0011010010 checked43885_0011010011
private theorem checked43885_00110100 : formula43885.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.low checked43885_001101000 checked43885_001101001
private theorem checked43885_00110101000 : formula43885.low.low.high.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110101001 : formula43885.low.low.high.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010100 : formula43885.low.low.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.low.low checked43885_00110101000 checked43885_00110101001
private theorem checked43885_00110101010 : formula43885.low.low.high.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110101011 : formula43885.low.low.high.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010101 : formula43885.low.low.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.low.high checked43885_00110101010 checked43885_00110101011
private theorem checked43885_001101010 : formula43885.low.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.low checked43885_0011010100 checked43885_0011010101
private theorem checked43885_00110101100 : formula43885.low.low.high.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110101101 : formula43885.low.low.high.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010110 : formula43885.low.low.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.high.low checked43885_00110101100 checked43885_00110101101
private theorem checked43885_00110101110 : formula43885.low.low.high.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110101111 : formula43885.low.low.high.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011010111 : formula43885.low.low.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.high.high checked43885_00110101110 checked43885_00110101111
private theorem checked43885_001101011 : formula43885.low.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high.high checked43885_0011010110 checked43885_0011010111
private theorem checked43885_00110101 : formula43885.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low.high checked43885_001101010 checked43885_001101011
private theorem checked43885_0011010 : formula43885.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.low checked43885_00110100 checked43885_00110101
private theorem checked43885_00110110000 : formula43885.low.low.high.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110110001 : formula43885.low.low.high.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011000 : formula43885.low.low.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.low.low checked43885_00110110000 checked43885_00110110001
private theorem checked43885_00110110010 : formula43885.low.low.high.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110110011 : formula43885.low.low.high.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011001 : formula43885.low.low.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.low.high checked43885_00110110010 checked43885_00110110011
private theorem checked43885_001101100 : formula43885.low.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.low checked43885_0011011000 checked43885_0011011001
private theorem checked43885_00110110100 : formula43885.low.low.high.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110110101 : formula43885.low.low.high.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011010 : formula43885.low.low.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.high.low checked43885_00110110100 checked43885_00110110101
private theorem checked43885_00110110110 : formula43885.low.low.high.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110110111 : formula43885.low.low.high.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011011 : formula43885.low.low.high.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.high.high checked43885_00110110110 checked43885_00110110111
private theorem checked43885_001101101 : formula43885.low.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low.high checked43885_0011011010 checked43885_0011011011
private theorem checked43885_00110110 : formula43885.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.low checked43885_001101100 checked43885_001101101
private theorem checked43885_00110111000 : formula43885.low.low.high.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110111001 : formula43885.low.low.high.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011100 : formula43885.low.low.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.low.low checked43885_00110111000 checked43885_00110111001
private theorem checked43885_00110111010 : formula43885.low.low.high.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110111011 : formula43885.low.low.high.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011101 : formula43885.low.low.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.low.high checked43885_00110111010 checked43885_00110111011
private theorem checked43885_001101110 : formula43885.low.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.low checked43885_0011011100 checked43885_0011011101
private theorem checked43885_00110111100 : formula43885.low.low.high.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00110111101 : formula43885.low.low.high.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011110 : formula43885.low.low.high.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.high.low checked43885_00110111100 checked43885_00110111101
private theorem checked43885_00110111110 : formula43885.low.low.high.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00110111111 : formula43885.low.low.high.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011011111 : formula43885.low.low.high.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.high.high checked43885_00110111110 checked43885_00110111111
private theorem checked43885_001101111 : formula43885.low.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high.high checked43885_0011011110 checked43885_0011011111
private theorem checked43885_00110111 : formula43885.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high.high checked43885_001101110 checked43885_001101111
private theorem checked43885_0011011 : formula43885.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high.high checked43885_00110110 checked43885_00110111
theorem checked43885_001101 : formula43885.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.low.high checked43885_0011010 checked43885_0011011
