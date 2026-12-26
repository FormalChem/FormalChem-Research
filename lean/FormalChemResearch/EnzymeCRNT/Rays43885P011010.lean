module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01101000000 : formula43885.low.high.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101000001 : formula43885.low.high.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100000 : formula43885.low.high.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.low.low checked43885_01101000000 checked43885_01101000001
private theorem checked43885_01101000010 : formula43885.low.high.high.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101000011 : formula43885.low.high.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100001 : formula43885.low.high.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.low.high checked43885_01101000010 checked43885_01101000011
private theorem checked43885_011010000 : formula43885.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.low checked43885_0110100000 checked43885_0110100001
private theorem checked43885_01101000100 : formula43885.low.high.high.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101000101 : formula43885.low.high.high.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100010 : formula43885.low.high.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.high.low checked43885_01101000100 checked43885_01101000101
private theorem checked43885_01101000110 : formula43885.low.high.high.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101000111 : formula43885.low.high.high.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100011 : formula43885.low.high.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.high.high checked43885_01101000110 checked43885_01101000111
private theorem checked43885_011010001 : formula43885.low.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low.high checked43885_0110100010 checked43885_0110100011
private theorem checked43885_01101000 : formula43885.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.low checked43885_011010000 checked43885_011010001
private theorem checked43885_01101001000 : formula43885.low.high.high.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101001001 : formula43885.low.high.high.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100100 : formula43885.low.high.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.low.low checked43885_01101001000 checked43885_01101001001
private theorem checked43885_01101001010 : formula43885.low.high.high.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101001011 : formula43885.low.high.high.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100101 : formula43885.low.high.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.low.high checked43885_01101001010 checked43885_01101001011
private theorem checked43885_011010010 : formula43885.low.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.low checked43885_0110100100 checked43885_0110100101
private theorem checked43885_01101001100 : formula43885.low.high.high.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101001101 : formula43885.low.high.high.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100110 : formula43885.low.high.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.high.low checked43885_01101001100 checked43885_01101001101
private theorem checked43885_01101001110 : formula43885.low.high.high.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101001111 : formula43885.low.high.high.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110100111 : formula43885.low.high.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.high.high checked43885_01101001110 checked43885_01101001111
private theorem checked43885_011010011 : formula43885.low.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high.high checked43885_0110100110 checked43885_0110100111
private theorem checked43885_01101001 : formula43885.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low.high checked43885_011010010 checked43885_011010011
private theorem checked43885_0110100 : formula43885.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.low checked43885_01101000 checked43885_01101001
private theorem checked43885_01101010000 : formula43885.low.high.high.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101010001 : formula43885.low.high.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101000 : formula43885.low.high.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.low.low checked43885_01101010000 checked43885_01101010001
private theorem checked43885_01101010010 : formula43885.low.high.high.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101010011 : formula43885.low.high.high.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101001 : formula43885.low.high.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.low.high checked43885_01101010010 checked43885_01101010011
private theorem checked43885_011010100 : formula43885.low.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.low checked43885_0110101000 checked43885_0110101001
private theorem checked43885_01101010100 : formula43885.low.high.high.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101010101 : formula43885.low.high.high.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101010 : formula43885.low.high.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.high.low checked43885_01101010100 checked43885_01101010101
private theorem checked43885_01101010110 : formula43885.low.high.high.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101010111 : formula43885.low.high.high.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101011 : formula43885.low.high.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.high.high checked43885_01101010110 checked43885_01101010111
private theorem checked43885_011010101 : formula43885.low.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low.high checked43885_0110101010 checked43885_0110101011
private theorem checked43885_01101010 : formula43885.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.low checked43885_011010100 checked43885_011010101
private theorem checked43885_01101011000 : formula43885.low.high.high.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101011001 : formula43885.low.high.high.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101100 : formula43885.low.high.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.low.low checked43885_01101011000 checked43885_01101011001
private theorem checked43885_01101011010 : formula43885.low.high.high.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101011011 : formula43885.low.high.high.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101101 : formula43885.low.high.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.low.high checked43885_01101011010 checked43885_01101011011
private theorem checked43885_011010110 : formula43885.low.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.low checked43885_0110101100 checked43885_0110101101
private theorem checked43885_01101011100 : formula43885.low.high.high.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101011101 : formula43885.low.high.high.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101110 : formula43885.low.high.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.high.low checked43885_01101011100 checked43885_01101011101
private theorem checked43885_01101011110 : formula43885.low.high.high.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101011111 : formula43885.low.high.high.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110101111 : formula43885.low.high.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.high.high checked43885_01101011110 checked43885_01101011111
private theorem checked43885_011010111 : formula43885.low.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high.high checked43885_0110101110 checked43885_0110101111
private theorem checked43885_01101011 : formula43885.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high.high checked43885_011010110 checked43885_011010111
private theorem checked43885_0110101 : formula43885.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low.high checked43885_01101010 checked43885_01101011
theorem checked43885_011010 : formula43885.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.low checked43885_0110100 checked43885_0110101
