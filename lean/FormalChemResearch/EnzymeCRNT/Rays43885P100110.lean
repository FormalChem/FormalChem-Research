module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10011000000 : formula43885.high.low.low.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011000001 : formula43885.high.low.low.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100000 : formula43885.high.low.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.low.low checked43885_10011000000 checked43885_10011000001
private theorem checked43885_10011000010 : formula43885.high.low.low.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011000011 : formula43885.high.low.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100001 : formula43885.high.low.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.low.high checked43885_10011000010 checked43885_10011000011
private theorem checked43885_100110000 : formula43885.high.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.low checked43885_1001100000 checked43885_1001100001
private theorem checked43885_10011000100 : formula43885.high.low.low.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011000101 : formula43885.high.low.low.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100010 : formula43885.high.low.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.high.low checked43885_10011000100 checked43885_10011000101
private theorem checked43885_10011000110 : formula43885.high.low.low.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011000111 : formula43885.high.low.low.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100011 : formula43885.high.low.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.high.high checked43885_10011000110 checked43885_10011000111
private theorem checked43885_100110001 : formula43885.high.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low.high checked43885_1001100010 checked43885_1001100011
private theorem checked43885_10011000 : formula43885.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.low checked43885_100110000 checked43885_100110001
private theorem checked43885_10011001000 : formula43885.high.low.low.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011001001 : formula43885.high.low.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100100 : formula43885.high.low.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.low.low checked43885_10011001000 checked43885_10011001001
private theorem checked43885_10011001010 : formula43885.high.low.low.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011001011 : formula43885.high.low.low.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100101 : formula43885.high.low.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.low.high checked43885_10011001010 checked43885_10011001011
private theorem checked43885_100110010 : formula43885.high.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.low checked43885_1001100100 checked43885_1001100101
private theorem checked43885_10011001100 : formula43885.high.low.low.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011001101 : formula43885.high.low.low.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100110 : formula43885.high.low.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.high.low checked43885_10011001100 checked43885_10011001101
private theorem checked43885_10011001110 : formula43885.high.low.low.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011001111 : formula43885.high.low.low.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001100111 : formula43885.high.low.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.high.high checked43885_10011001110 checked43885_10011001111
private theorem checked43885_100110011 : formula43885.high.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high.high checked43885_1001100110 checked43885_1001100111
private theorem checked43885_10011001 : formula43885.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low.high checked43885_100110010 checked43885_100110011
private theorem checked43885_1001100 : formula43885.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.low checked43885_10011000 checked43885_10011001
private theorem checked43885_10011010000 : formula43885.high.low.low.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011010001 : formula43885.high.low.low.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101000 : formula43885.high.low.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.low.low checked43885_10011010000 checked43885_10011010001
private theorem checked43885_10011010010 : formula43885.high.low.low.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011010011 : formula43885.high.low.low.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101001 : formula43885.high.low.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.low.high checked43885_10011010010 checked43885_10011010011
private theorem checked43885_100110100 : formula43885.high.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.low checked43885_1001101000 checked43885_1001101001
private theorem checked43885_10011010100 : formula43885.high.low.low.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011010101 : formula43885.high.low.low.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101010 : formula43885.high.low.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.high.low checked43885_10011010100 checked43885_10011010101
private theorem checked43885_10011010110 : formula43885.high.low.low.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011010111 : formula43885.high.low.low.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101011 : formula43885.high.low.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.high.high checked43885_10011010110 checked43885_10011010111
private theorem checked43885_100110101 : formula43885.high.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low.high checked43885_1001101010 checked43885_1001101011
private theorem checked43885_10011010 : formula43885.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.low checked43885_100110100 checked43885_100110101
private theorem checked43885_10011011000 : formula43885.high.low.low.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011011001 : formula43885.high.low.low.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101100 : formula43885.high.low.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.low.low checked43885_10011011000 checked43885_10011011001
private theorem checked43885_10011011010 : formula43885.high.low.low.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011011011 : formula43885.high.low.low.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101101 : formula43885.high.low.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.low.high checked43885_10011011010 checked43885_10011011011
private theorem checked43885_100110110 : formula43885.high.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.low checked43885_1001101100 checked43885_1001101101
private theorem checked43885_10011011100 : formula43885.high.low.low.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011011101 : formula43885.high.low.low.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101110 : formula43885.high.low.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.high.low checked43885_10011011100 checked43885_10011011101
private theorem checked43885_10011011110 : formula43885.high.low.low.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011011111 : formula43885.high.low.low.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001101111 : formula43885.high.low.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.high.high checked43885_10011011110 checked43885_10011011111
private theorem checked43885_100110111 : formula43885.high.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high.high checked43885_1001101110 checked43885_1001101111
private theorem checked43885_10011011 : formula43885.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high.high checked43885_100110110 checked43885_100110111
private theorem checked43885_1001101 : formula43885.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low.high checked43885_10011010 checked43885_10011011
theorem checked43885_100110 : formula43885.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.low checked43885_1001100 checked43885_1001101
