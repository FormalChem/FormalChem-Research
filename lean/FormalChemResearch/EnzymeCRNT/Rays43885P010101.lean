module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01010100000 : formula43885.low.high.low.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010100001 : formula43885.low.high.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010000 : formula43885.low.high.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.low.low checked43885_01010100000 checked43885_01010100001
private theorem checked43885_01010100010 : formula43885.low.high.low.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010100011 : formula43885.low.high.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010001 : formula43885.low.high.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.low.high checked43885_01010100010 checked43885_01010100011
private theorem checked43885_010101000 : formula43885.low.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.low checked43885_0101010000 checked43885_0101010001
private theorem checked43885_01010100100 : formula43885.low.high.low.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010100101 : formula43885.low.high.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010010 : formula43885.low.high.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.high.low checked43885_01010100100 checked43885_01010100101
private theorem checked43885_01010100110 : formula43885.low.high.low.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010100111 : formula43885.low.high.low.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010011 : formula43885.low.high.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.high.high checked43885_01010100110 checked43885_01010100111
private theorem checked43885_010101001 : formula43885.low.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low.high checked43885_0101010010 checked43885_0101010011
private theorem checked43885_01010100 : formula43885.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.low checked43885_010101000 checked43885_010101001
private theorem checked43885_01010101000 : formula43885.low.high.low.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010101001 : formula43885.low.high.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010100 : formula43885.low.high.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.low.low checked43885_01010101000 checked43885_01010101001
private theorem checked43885_01010101010 : formula43885.low.high.low.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010101011 : formula43885.low.high.low.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010101 : formula43885.low.high.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.low.high checked43885_01010101010 checked43885_01010101011
private theorem checked43885_010101010 : formula43885.low.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.low checked43885_0101010100 checked43885_0101010101
private theorem checked43885_01010101100 : formula43885.low.high.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010101101 : formula43885.low.high.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010110 : formula43885.low.high.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.high.low checked43885_01010101100 checked43885_01010101101
private theorem checked43885_01010101110 : formula43885.low.high.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010101111 : formula43885.low.high.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101010111 : formula43885.low.high.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.high.high checked43885_01010101110 checked43885_01010101111
private theorem checked43885_010101011 : formula43885.low.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high.high checked43885_0101010110 checked43885_0101010111
private theorem checked43885_01010101 : formula43885.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low.high checked43885_010101010 checked43885_010101011
private theorem checked43885_0101010 : formula43885.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.low checked43885_01010100 checked43885_01010101
private theorem checked43885_01010110000 : formula43885.low.high.low.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010110001 : formula43885.low.high.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011000 : formula43885.low.high.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.low.low checked43885_01010110000 checked43885_01010110001
private theorem checked43885_01010110010 : formula43885.low.high.low.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010110011 : formula43885.low.high.low.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011001 : formula43885.low.high.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.low.high checked43885_01010110010 checked43885_01010110011
private theorem checked43885_010101100 : formula43885.low.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.low checked43885_0101011000 checked43885_0101011001
private theorem checked43885_01010110100 : formula43885.low.high.low.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010110101 : formula43885.low.high.low.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011010 : formula43885.low.high.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.high.low checked43885_01010110100 checked43885_01010110101
private theorem checked43885_01010110110 : formula43885.low.high.low.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010110111 : formula43885.low.high.low.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011011 : formula43885.low.high.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.high.high checked43885_01010110110 checked43885_01010110111
private theorem checked43885_010101101 : formula43885.low.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low.high checked43885_0101011010 checked43885_0101011011
private theorem checked43885_01010110 : formula43885.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.low checked43885_010101100 checked43885_010101101
private theorem checked43885_01010111000 : formula43885.low.high.low.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010111001 : formula43885.low.high.low.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011100 : formula43885.low.high.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.low.low checked43885_01010111000 checked43885_01010111001
private theorem checked43885_01010111010 : formula43885.low.high.low.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010111011 : formula43885.low.high.low.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011101 : formula43885.low.high.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.low.high checked43885_01010111010 checked43885_01010111011
private theorem checked43885_010101110 : formula43885.low.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.low checked43885_0101011100 checked43885_0101011101
private theorem checked43885_01010111100 : formula43885.low.high.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010111101 : formula43885.low.high.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011110 : formula43885.low.high.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.high.low checked43885_01010111100 checked43885_01010111101
private theorem checked43885_01010111110 : formula43885.low.high.low.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010111111 : formula43885.low.high.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101011111 : formula43885.low.high.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.high.high checked43885_01010111110 checked43885_01010111111
private theorem checked43885_010101111 : formula43885.low.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high.high checked43885_0101011110 checked43885_0101011111
private theorem checked43885_01010111 : formula43885.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high.high checked43885_010101110 checked43885_010101111
private theorem checked43885_0101011 : formula43885.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high.high checked43885_01010110 checked43885_01010111
theorem checked43885_010101 : formula43885.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.high checked43885_0101010 checked43885_0101011
