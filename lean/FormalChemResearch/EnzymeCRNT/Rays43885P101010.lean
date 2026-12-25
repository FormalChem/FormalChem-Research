module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10101000000 : formula43885.high.low.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101000001 : formula43885.high.low.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100000 : formula43885.high.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.low.low checked43885_10101000000 checked43885_10101000001
private theorem checked43885_10101000010 : formula43885.high.low.high.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101000011 : formula43885.high.low.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100001 : formula43885.high.low.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.low.high checked43885_10101000010 checked43885_10101000011
private theorem checked43885_101010000 : formula43885.high.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.low checked43885_1010100000 checked43885_1010100001
private theorem checked43885_10101000100 : formula43885.high.low.high.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101000101 : formula43885.high.low.high.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100010 : formula43885.high.low.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.high.low checked43885_10101000100 checked43885_10101000101
private theorem checked43885_10101000110 : formula43885.high.low.high.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101000111 : formula43885.high.low.high.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100011 : formula43885.high.low.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.high.high checked43885_10101000110 checked43885_10101000111
private theorem checked43885_101010001 : formula43885.high.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low.high checked43885_1010100010 checked43885_1010100011
private theorem checked43885_10101000 : formula43885.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.low checked43885_101010000 checked43885_101010001
private theorem checked43885_10101001000 : formula43885.high.low.high.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101001001 : formula43885.high.low.high.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100100 : formula43885.high.low.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.low.low checked43885_10101001000 checked43885_10101001001
private theorem checked43885_10101001010 : formula43885.high.low.high.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101001011 : formula43885.high.low.high.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100101 : formula43885.high.low.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.low.high checked43885_10101001010 checked43885_10101001011
private theorem checked43885_101010010 : formula43885.high.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.low checked43885_1010100100 checked43885_1010100101
private theorem checked43885_10101001100 : formula43885.high.low.high.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101001101 : formula43885.high.low.high.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100110 : formula43885.high.low.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.high.low checked43885_10101001100 checked43885_10101001101
private theorem checked43885_10101001110 : formula43885.high.low.high.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101001111 : formula43885.high.low.high.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010100111 : formula43885.high.low.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.high.high checked43885_10101001110 checked43885_10101001111
private theorem checked43885_101010011 : formula43885.high.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high.high checked43885_1010100110 checked43885_1010100111
private theorem checked43885_10101001 : formula43885.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low.high checked43885_101010010 checked43885_101010011
private theorem checked43885_1010100 : formula43885.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.low checked43885_10101000 checked43885_10101001
private theorem checked43885_10101010000 : formula43885.high.low.high.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101010001 : formula43885.high.low.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101000 : formula43885.high.low.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.low.low checked43885_10101010000 checked43885_10101010001
private theorem checked43885_10101010010 : formula43885.high.low.high.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101010011 : formula43885.high.low.high.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101001 : formula43885.high.low.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.low.high checked43885_10101010010 checked43885_10101010011
private theorem checked43885_101010100 : formula43885.high.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.low checked43885_1010101000 checked43885_1010101001
private theorem checked43885_10101010100 : formula43885.high.low.high.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101010101 : formula43885.high.low.high.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101010 : formula43885.high.low.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.high.low checked43885_10101010100 checked43885_10101010101
private theorem checked43885_10101010110 : formula43885.high.low.high.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101010111 : formula43885.high.low.high.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101011 : formula43885.high.low.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.high.high checked43885_10101010110 checked43885_10101010111
private theorem checked43885_101010101 : formula43885.high.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low.high checked43885_1010101010 checked43885_1010101011
private theorem checked43885_10101010 : formula43885.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.low checked43885_101010100 checked43885_101010101
private theorem checked43885_10101011000 : formula43885.high.low.high.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101011001 : formula43885.high.low.high.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101100 : formula43885.high.low.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.low.low checked43885_10101011000 checked43885_10101011001
private theorem checked43885_10101011010 : formula43885.high.low.high.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101011011 : formula43885.high.low.high.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101101 : formula43885.high.low.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.low.high checked43885_10101011010 checked43885_10101011011
private theorem checked43885_101010110 : formula43885.high.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.low checked43885_1010101100 checked43885_1010101101
private theorem checked43885_10101011100 : formula43885.high.low.high.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101011101 : formula43885.high.low.high.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101110 : formula43885.high.low.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.high.low checked43885_10101011100 checked43885_10101011101
private theorem checked43885_10101011110 : formula43885.high.low.high.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101011111 : formula43885.high.low.high.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010101111 : formula43885.high.low.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.high.high checked43885_10101011110 checked43885_10101011111
private theorem checked43885_101010111 : formula43885.high.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high.high checked43885_1010101110 checked43885_1010101111
private theorem checked43885_10101011 : formula43885.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high.high checked43885_101010110 checked43885_101010111
private theorem checked43885_1010101 : formula43885.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low.high checked43885_10101010 checked43885_10101011
theorem checked43885_101010 : formula43885.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.low checked43885_1010100 checked43885_1010101
