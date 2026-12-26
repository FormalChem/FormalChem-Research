module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01011000000 : formula43885.low.high.low.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011000001 : formula43885.low.high.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100000 : formula43885.low.high.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.low.low checked43885_01011000000 checked43885_01011000001
private theorem checked43885_01011000010 : formula43885.low.high.low.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011000011 : formula43885.low.high.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100001 : formula43885.low.high.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.low.high checked43885_01011000010 checked43885_01011000011
private theorem checked43885_010110000 : formula43885.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.low checked43885_0101100000 checked43885_0101100001
private theorem checked43885_01011000100 : formula43885.low.high.low.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011000101 : formula43885.low.high.low.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100010 : formula43885.low.high.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.high.low checked43885_01011000100 checked43885_01011000101
private theorem checked43885_01011000110 : formula43885.low.high.low.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011000111 : formula43885.low.high.low.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100011 : formula43885.low.high.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.high.high checked43885_01011000110 checked43885_01011000111
private theorem checked43885_010110001 : formula43885.low.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low.high checked43885_0101100010 checked43885_0101100011
private theorem checked43885_01011000 : formula43885.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.low checked43885_010110000 checked43885_010110001
private theorem checked43885_01011001000 : formula43885.low.high.low.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011001001 : formula43885.low.high.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100100 : formula43885.low.high.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.low.low checked43885_01011001000 checked43885_01011001001
private theorem checked43885_01011001010 : formula43885.low.high.low.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011001011 : formula43885.low.high.low.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100101 : formula43885.low.high.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.low.high checked43885_01011001010 checked43885_01011001011
private theorem checked43885_010110010 : formula43885.low.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.low checked43885_0101100100 checked43885_0101100101
private theorem checked43885_01011001100 : formula43885.low.high.low.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011001101 : formula43885.low.high.low.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100110 : formula43885.low.high.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.high.low checked43885_01011001100 checked43885_01011001101
private theorem checked43885_01011001110 : formula43885.low.high.low.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011001111 : formula43885.low.high.low.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101100111 : formula43885.low.high.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.high.high checked43885_01011001110 checked43885_01011001111
private theorem checked43885_010110011 : formula43885.low.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high.high checked43885_0101100110 checked43885_0101100111
private theorem checked43885_01011001 : formula43885.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low.high checked43885_010110010 checked43885_010110011
private theorem checked43885_0101100 : formula43885.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.low checked43885_01011000 checked43885_01011001
private theorem checked43885_01011010000 : formula43885.low.high.low.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011010001 : formula43885.low.high.low.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101000 : formula43885.low.high.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.low.low checked43885_01011010000 checked43885_01011010001
private theorem checked43885_01011010010 : formula43885.low.high.low.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011010011 : formula43885.low.high.low.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101001 : formula43885.low.high.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.low.high checked43885_01011010010 checked43885_01011010011
private theorem checked43885_010110100 : formula43885.low.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.low checked43885_0101101000 checked43885_0101101001
private theorem checked43885_01011010100 : formula43885.low.high.low.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011010101 : formula43885.low.high.low.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101010 : formula43885.low.high.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.high.low checked43885_01011010100 checked43885_01011010101
private theorem checked43885_01011010110 : formula43885.low.high.low.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011010111 : formula43885.low.high.low.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101011 : formula43885.low.high.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.high.high checked43885_01011010110 checked43885_01011010111
private theorem checked43885_010110101 : formula43885.low.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low.high checked43885_0101101010 checked43885_0101101011
private theorem checked43885_01011010 : formula43885.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.low checked43885_010110100 checked43885_010110101
private theorem checked43885_01011011000 : formula43885.low.high.low.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011011001 : formula43885.low.high.low.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101100 : formula43885.low.high.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.low.low checked43885_01011011000 checked43885_01011011001
private theorem checked43885_01011011010 : formula43885.low.high.low.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011011011 : formula43885.low.high.low.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101101 : formula43885.low.high.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.low.high checked43885_01011011010 checked43885_01011011011
private theorem checked43885_010110110 : formula43885.low.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.low checked43885_0101101100 checked43885_0101101101
private theorem checked43885_01011011100 : formula43885.low.high.low.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011011101 : formula43885.low.high.low.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101110 : formula43885.low.high.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.high.low checked43885_01011011100 checked43885_01011011101
private theorem checked43885_01011011110 : formula43885.low.high.low.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011011111 : formula43885.low.high.low.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101101111 : formula43885.low.high.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.high.high checked43885_01011011110 checked43885_01011011111
private theorem checked43885_010110111 : formula43885.low.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high.high checked43885_0101101110 checked43885_0101101111
private theorem checked43885_01011011 : formula43885.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high.high checked43885_010110110 checked43885_010110111
private theorem checked43885_0101101 : formula43885.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low.high checked43885_01011010 checked43885_01011011
theorem checked43885_010110 : formula43885.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.low checked43885_0101100 checked43885_0101101
