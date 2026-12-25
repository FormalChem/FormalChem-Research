module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10000100000 : formula43885.high.low.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000100001 : formula43885.high.low.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010000 : formula43885.high.low.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.low.low checked43885_10000100000 checked43885_10000100001
private theorem checked43885_10000100010 : formula43885.high.low.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000100011 : formula43885.high.low.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010001 : formula43885.high.low.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.low.high checked43885_10000100010 checked43885_10000100011
private theorem checked43885_100001000 : formula43885.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.low checked43885_1000010000 checked43885_1000010001
private theorem checked43885_10000100100 : formula43885.high.low.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000100101 : formula43885.high.low.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010010 : formula43885.high.low.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.high.low checked43885_10000100100 checked43885_10000100101
private theorem checked43885_10000100110 : formula43885.high.low.low.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000100111 : formula43885.high.low.low.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010011 : formula43885.high.low.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.high.high checked43885_10000100110 checked43885_10000100111
private theorem checked43885_100001001 : formula43885.high.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low.high checked43885_1000010010 checked43885_1000010011
private theorem checked43885_10000100 : formula43885.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.low checked43885_100001000 checked43885_100001001
private theorem checked43885_10000101000 : formula43885.high.low.low.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000101001 : formula43885.high.low.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010100 : formula43885.high.low.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.low.low checked43885_10000101000 checked43885_10000101001
private theorem checked43885_10000101010 : formula43885.high.low.low.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000101011 : formula43885.high.low.low.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010101 : formula43885.high.low.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.low.high checked43885_10000101010 checked43885_10000101011
private theorem checked43885_100001010 : formula43885.high.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.low checked43885_1000010100 checked43885_1000010101
private theorem checked43885_10000101100 : formula43885.high.low.low.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000101101 : formula43885.high.low.low.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010110 : formula43885.high.low.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.high.low checked43885_10000101100 checked43885_10000101101
private theorem checked43885_10000101110 : formula43885.high.low.low.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000101111 : formula43885.high.low.low.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000010111 : formula43885.high.low.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.high.high checked43885_10000101110 checked43885_10000101111
private theorem checked43885_100001011 : formula43885.high.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high.high checked43885_1000010110 checked43885_1000010111
private theorem checked43885_10000101 : formula43885.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low.high checked43885_100001010 checked43885_100001011
private theorem checked43885_1000010 : formula43885.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.low checked43885_10000100 checked43885_10000101
private theorem checked43885_10000110000 : formula43885.high.low.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000110001 : formula43885.high.low.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011000 : formula43885.high.low.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.low.low checked43885_10000110000 checked43885_10000110001
private theorem checked43885_10000110010 : formula43885.high.low.low.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000110011 : formula43885.high.low.low.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011001 : formula43885.high.low.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.low.high checked43885_10000110010 checked43885_10000110011
private theorem checked43885_100001100 : formula43885.high.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.low checked43885_1000011000 checked43885_1000011001
private theorem checked43885_10000110100 : formula43885.high.low.low.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000110101 : formula43885.high.low.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011010 : formula43885.high.low.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.high.low checked43885_10000110100 checked43885_10000110101
private theorem checked43885_10000110110 : formula43885.high.low.low.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000110111 : formula43885.high.low.low.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011011 : formula43885.high.low.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.high.high checked43885_10000110110 checked43885_10000110111
private theorem checked43885_100001101 : formula43885.high.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low.high checked43885_1000011010 checked43885_1000011011
private theorem checked43885_10000110 : formula43885.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.low checked43885_100001100 checked43885_100001101
private theorem checked43885_10000111000 : formula43885.high.low.low.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000111001 : formula43885.high.low.low.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011100 : formula43885.high.low.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.low.low checked43885_10000111000 checked43885_10000111001
private theorem checked43885_10000111010 : formula43885.high.low.low.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000111011 : formula43885.high.low.low.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011101 : formula43885.high.low.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.low.high checked43885_10000111010 checked43885_10000111011
private theorem checked43885_100001110 : formula43885.high.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.low checked43885_1000011100 checked43885_1000011101
private theorem checked43885_10000111100 : formula43885.high.low.low.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000111101 : formula43885.high.low.low.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011110 : formula43885.high.low.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.high.low checked43885_10000111100 checked43885_10000111101
private theorem checked43885_10000111110 : formula43885.high.low.low.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000111111 : formula43885.high.low.low.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000011111 : formula43885.high.low.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.high.high checked43885_10000111110 checked43885_10000111111
private theorem checked43885_100001111 : formula43885.high.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high.high checked43885_1000011110 checked43885_1000011111
private theorem checked43885_10000111 : formula43885.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high.high checked43885_100001110 checked43885_100001111
private theorem checked43885_1000011 : formula43885.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high.high checked43885_10000110 checked43885_10000111
theorem checked43885_100001 : formula43885.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.high checked43885_1000010 checked43885_1000011
