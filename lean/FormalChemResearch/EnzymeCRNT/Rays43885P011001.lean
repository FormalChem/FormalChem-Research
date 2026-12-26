module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01100100000 : formula43885.low.high.high.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100100001 : formula43885.low.high.high.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010000 : formula43885.low.high.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.low.low checked43885_01100100000 checked43885_01100100001
private theorem checked43885_01100100010 : formula43885.low.high.high.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100100011 : formula43885.low.high.high.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010001 : formula43885.low.high.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.low.high checked43885_01100100010 checked43885_01100100011
private theorem checked43885_011001000 : formula43885.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.low checked43885_0110010000 checked43885_0110010001
private theorem checked43885_01100100100 : formula43885.low.high.high.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100100101 : formula43885.low.high.high.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010010 : formula43885.low.high.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.high.low checked43885_01100100100 checked43885_01100100101
private theorem checked43885_01100100110 : formula43885.low.high.high.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100100111 : formula43885.low.high.high.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010011 : formula43885.low.high.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.high.high checked43885_01100100110 checked43885_01100100111
private theorem checked43885_011001001 : formula43885.low.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low.high checked43885_0110010010 checked43885_0110010011
private theorem checked43885_01100100 : formula43885.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.low checked43885_011001000 checked43885_011001001
private theorem checked43885_01100101000 : formula43885.low.high.high.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100101001 : formula43885.low.high.high.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010100 : formula43885.low.high.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.low.low checked43885_01100101000 checked43885_01100101001
private theorem checked43885_01100101010 : formula43885.low.high.high.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100101011 : formula43885.low.high.high.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010101 : formula43885.low.high.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.low.high checked43885_01100101010 checked43885_01100101011
private theorem checked43885_011001010 : formula43885.low.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.low checked43885_0110010100 checked43885_0110010101
private theorem checked43885_01100101100 : formula43885.low.high.high.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100101101 : formula43885.low.high.high.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010110 : formula43885.low.high.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.high.low checked43885_01100101100 checked43885_01100101101
private theorem checked43885_01100101110 : formula43885.low.high.high.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100101111 : formula43885.low.high.high.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110010111 : formula43885.low.high.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.high.high checked43885_01100101110 checked43885_01100101111
private theorem checked43885_011001011 : formula43885.low.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high.high checked43885_0110010110 checked43885_0110010111
private theorem checked43885_01100101 : formula43885.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low.high checked43885_011001010 checked43885_011001011
private theorem checked43885_0110010 : formula43885.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.low checked43885_01100100 checked43885_01100101
private theorem checked43885_01100110000 : formula43885.low.high.high.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100110001 : formula43885.low.high.high.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011000 : formula43885.low.high.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.low.low checked43885_01100110000 checked43885_01100110001
private theorem checked43885_01100110010 : formula43885.low.high.high.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100110011 : formula43885.low.high.high.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011001 : formula43885.low.high.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.low.high checked43885_01100110010 checked43885_01100110011
private theorem checked43885_011001100 : formula43885.low.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.low checked43885_0110011000 checked43885_0110011001
private theorem checked43885_01100110100 : formula43885.low.high.high.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100110101 : formula43885.low.high.high.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011010 : formula43885.low.high.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.high.low checked43885_01100110100 checked43885_01100110101
private theorem checked43885_01100110110 : formula43885.low.high.high.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100110111 : formula43885.low.high.high.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011011 : formula43885.low.high.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.high.high checked43885_01100110110 checked43885_01100110111
private theorem checked43885_011001101 : formula43885.low.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low.high checked43885_0110011010 checked43885_0110011011
private theorem checked43885_01100110 : formula43885.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.low checked43885_011001100 checked43885_011001101
private theorem checked43885_01100111000 : formula43885.low.high.high.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100111001 : formula43885.low.high.high.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011100 : formula43885.low.high.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.low.low checked43885_01100111000 checked43885_01100111001
private theorem checked43885_01100111010 : formula43885.low.high.high.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100111011 : formula43885.low.high.high.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011101 : formula43885.low.high.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.low.high checked43885_01100111010 checked43885_01100111011
private theorem checked43885_011001110 : formula43885.low.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.low checked43885_0110011100 checked43885_0110011101
private theorem checked43885_01100111100 : formula43885.low.high.high.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01100111101 : formula43885.low.high.high.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011110 : formula43885.low.high.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.high.low checked43885_01100111100 checked43885_01100111101
private theorem checked43885_01100111110 : formula43885.low.high.high.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01100111111 : formula43885.low.high.high.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110011111 : formula43885.low.high.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.high.high checked43885_01100111110 checked43885_01100111111
private theorem checked43885_011001111 : formula43885.low.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high.high checked43885_0110011110 checked43885_0110011111
private theorem checked43885_01100111 : formula43885.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high.high checked43885_011001110 checked43885_011001111
private theorem checked43885_0110011 : formula43885.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high.high checked43885_01100110 checked43885_01100111
theorem checked43885_011001 : formula43885.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.low.high checked43885_0110010 checked43885_0110011
