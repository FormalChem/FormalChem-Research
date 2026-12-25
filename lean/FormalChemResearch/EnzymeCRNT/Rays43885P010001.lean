module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01000100000 : formula43885.low.high.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000100001 : formula43885.low.high.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010000 : formula43885.low.high.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.low.low checked43885_01000100000 checked43885_01000100001
private theorem checked43885_01000100010 : formula43885.low.high.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000100011 : formula43885.low.high.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010001 : formula43885.low.high.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.low.high checked43885_01000100010 checked43885_01000100011
private theorem checked43885_010001000 : formula43885.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.low checked43885_0100010000 checked43885_0100010001
private theorem checked43885_01000100100 : formula43885.low.high.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000100101 : formula43885.low.high.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010010 : formula43885.low.high.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.high.low checked43885_01000100100 checked43885_01000100101
private theorem checked43885_01000100110 : formula43885.low.high.low.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000100111 : formula43885.low.high.low.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010011 : formula43885.low.high.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.high.high checked43885_01000100110 checked43885_01000100111
private theorem checked43885_010001001 : formula43885.low.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low.high checked43885_0100010010 checked43885_0100010011
private theorem checked43885_01000100 : formula43885.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.low checked43885_010001000 checked43885_010001001
private theorem checked43885_01000101000 : formula43885.low.high.low.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000101001 : formula43885.low.high.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010100 : formula43885.low.high.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.low.low checked43885_01000101000 checked43885_01000101001
private theorem checked43885_01000101010 : formula43885.low.high.low.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000101011 : formula43885.low.high.low.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010101 : formula43885.low.high.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.low.high checked43885_01000101010 checked43885_01000101011
private theorem checked43885_010001010 : formula43885.low.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.low checked43885_0100010100 checked43885_0100010101
private theorem checked43885_01000101100 : formula43885.low.high.low.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000101101 : formula43885.low.high.low.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010110 : formula43885.low.high.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.high.low checked43885_01000101100 checked43885_01000101101
private theorem checked43885_01000101110 : formula43885.low.high.low.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000101111 : formula43885.low.high.low.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100010111 : formula43885.low.high.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.high.high checked43885_01000101110 checked43885_01000101111
private theorem checked43885_010001011 : formula43885.low.high.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high.high checked43885_0100010110 checked43885_0100010111
private theorem checked43885_01000101 : formula43885.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low.high checked43885_010001010 checked43885_010001011
private theorem checked43885_0100010 : formula43885.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.low checked43885_01000100 checked43885_01000101
private theorem checked43885_01000110000 : formula43885.low.high.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000110001 : formula43885.low.high.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011000 : formula43885.low.high.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.low.low checked43885_01000110000 checked43885_01000110001
private theorem checked43885_01000110010 : formula43885.low.high.low.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000110011 : formula43885.low.high.low.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011001 : formula43885.low.high.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.low.high checked43885_01000110010 checked43885_01000110011
private theorem checked43885_010001100 : formula43885.low.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.low checked43885_0100011000 checked43885_0100011001
private theorem checked43885_01000110100 : formula43885.low.high.low.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000110101 : formula43885.low.high.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011010 : formula43885.low.high.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.high.low checked43885_01000110100 checked43885_01000110101
private theorem checked43885_01000110110 : formula43885.low.high.low.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000110111 : formula43885.low.high.low.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011011 : formula43885.low.high.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.high.high checked43885_01000110110 checked43885_01000110111
private theorem checked43885_010001101 : formula43885.low.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low.high checked43885_0100011010 checked43885_0100011011
private theorem checked43885_01000110 : formula43885.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.low checked43885_010001100 checked43885_010001101
private theorem checked43885_01000111000 : formula43885.low.high.low.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000111001 : formula43885.low.high.low.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011100 : formula43885.low.high.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.low.low checked43885_01000111000 checked43885_01000111001
private theorem checked43885_01000111010 : formula43885.low.high.low.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000111011 : formula43885.low.high.low.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011101 : formula43885.low.high.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.low.high checked43885_01000111010 checked43885_01000111011
private theorem checked43885_010001110 : formula43885.low.high.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.low checked43885_0100011100 checked43885_0100011101
private theorem checked43885_01000111100 : formula43885.low.high.low.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000111101 : formula43885.low.high.low.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011110 : formula43885.low.high.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.high.low checked43885_01000111100 checked43885_01000111101
private theorem checked43885_01000111110 : formula43885.low.high.low.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000111111 : formula43885.low.high.low.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100011111 : formula43885.low.high.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.high.high checked43885_01000111110 checked43885_01000111111
private theorem checked43885_010001111 : formula43885.low.high.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high.high checked43885_0100011110 checked43885_0100011111
private theorem checked43885_01000111 : formula43885.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high.high checked43885_010001110 checked43885_010001111
private theorem checked43885_0100011 : formula43885.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high.high checked43885_01000110 checked43885_01000111
theorem checked43885_010001 : formula43885.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.high checked43885_0100010 checked43885_0100011
