module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01111000000 : formula43885.low.high.high.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111000001 : formula43885.low.high.high.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100000 : formula43885.low.high.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.low.low checked43885_01111000000 checked43885_01111000001
private theorem checked43885_01111000010 : formula43885.low.high.high.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111000011 : formula43885.low.high.high.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100001 : formula43885.low.high.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.low.high checked43885_01111000010 checked43885_01111000011
private theorem checked43885_011110000 : formula43885.low.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.low checked43885_0111100000 checked43885_0111100001
private theorem checked43885_01111000100 : formula43885.low.high.high.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111000101 : formula43885.low.high.high.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100010 : formula43885.low.high.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.high.low checked43885_01111000100 checked43885_01111000101
private theorem checked43885_01111000110 : formula43885.low.high.high.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111000111 : formula43885.low.high.high.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100011 : formula43885.low.high.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.high.high checked43885_01111000110 checked43885_01111000111
private theorem checked43885_011110001 : formula43885.low.high.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low.high checked43885_0111100010 checked43885_0111100011
private theorem checked43885_01111000 : formula43885.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.low checked43885_011110000 checked43885_011110001
private theorem checked43885_01111001000 : formula43885.low.high.high.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111001001 : formula43885.low.high.high.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100100 : formula43885.low.high.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.low.low checked43885_01111001000 checked43885_01111001001
private theorem checked43885_01111001010 : formula43885.low.high.high.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111001011 : formula43885.low.high.high.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100101 : formula43885.low.high.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.low.high checked43885_01111001010 checked43885_01111001011
private theorem checked43885_011110010 : formula43885.low.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.low checked43885_0111100100 checked43885_0111100101
private theorem checked43885_01111001100 : formula43885.low.high.high.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111001101 : formula43885.low.high.high.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100110 : formula43885.low.high.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.high.low checked43885_01111001100 checked43885_01111001101
private theorem checked43885_01111001110 : formula43885.low.high.high.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111001111 : formula43885.low.high.high.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111100111 : formula43885.low.high.high.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.high.high checked43885_01111001110 checked43885_01111001111
private theorem checked43885_011110011 : formula43885.low.high.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high.high checked43885_0111100110 checked43885_0111100111
private theorem checked43885_01111001 : formula43885.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low.high checked43885_011110010 checked43885_011110011
private theorem checked43885_0111100 : formula43885.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.low checked43885_01111000 checked43885_01111001
private theorem checked43885_01111010000 : formula43885.low.high.high.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111010001 : formula43885.low.high.high.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101000 : formula43885.low.high.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.low.low checked43885_01111010000 checked43885_01111010001
private theorem checked43885_01111010010 : formula43885.low.high.high.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111010011 : formula43885.low.high.high.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101001 : formula43885.low.high.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.low.high checked43885_01111010010 checked43885_01111010011
private theorem checked43885_011110100 : formula43885.low.high.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.low checked43885_0111101000 checked43885_0111101001
private theorem checked43885_01111010100 : formula43885.low.high.high.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111010101 : formula43885.low.high.high.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101010 : formula43885.low.high.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.high.low checked43885_01111010100 checked43885_01111010101
private theorem checked43885_01111010110 : formula43885.low.high.high.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111010111 : formula43885.low.high.high.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101011 : formula43885.low.high.high.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.high.high checked43885_01111010110 checked43885_01111010111
private theorem checked43885_011110101 : formula43885.low.high.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low.high checked43885_0111101010 checked43885_0111101011
private theorem checked43885_01111010 : formula43885.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.low checked43885_011110100 checked43885_011110101
private theorem checked43885_01111011000 : formula43885.low.high.high.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111011001 : formula43885.low.high.high.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101100 : formula43885.low.high.high.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.low.low checked43885_01111011000 checked43885_01111011001
private theorem checked43885_01111011010 : formula43885.low.high.high.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111011011 : formula43885.low.high.high.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101101 : formula43885.low.high.high.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.low.high checked43885_01111011010 checked43885_01111011011
private theorem checked43885_011110110 : formula43885.low.high.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.low checked43885_0111101100 checked43885_0111101101
private theorem checked43885_01111011100 : formula43885.low.high.high.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111011101 : formula43885.low.high.high.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101110 : formula43885.low.high.high.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.high.low checked43885_01111011100 checked43885_01111011101
private theorem checked43885_01111011110 : formula43885.low.high.high.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111011111 : formula43885.low.high.high.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111101111 : formula43885.low.high.high.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.high.high checked43885_01111011110 checked43885_01111011111
private theorem checked43885_011110111 : formula43885.low.high.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high.high checked43885_0111101110 checked43885_0111101111
private theorem checked43885_01111011 : formula43885.low.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high.high checked43885_011110110 checked43885_011110111
private theorem checked43885_0111101 : formula43885.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low.high checked43885_01111010 checked43885_01111011
theorem checked43885_011110 : formula43885.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.low checked43885_0111100 checked43885_0111101
