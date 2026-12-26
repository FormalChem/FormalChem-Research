module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00111000000 : formula43885.low.low.high.high.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111000001 : formula43885.low.low.high.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100000 : formula43885.low.low.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.low.low checked43885_00111000000 checked43885_00111000001
private theorem checked43885_00111000010 : formula43885.low.low.high.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111000011 : formula43885.low.low.high.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100001 : formula43885.low.low.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.low.high checked43885_00111000010 checked43885_00111000011
private theorem checked43885_001110000 : formula43885.low.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.low checked43885_0011100000 checked43885_0011100001
private theorem checked43885_00111000100 : formula43885.low.low.high.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111000101 : formula43885.low.low.high.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100010 : formula43885.low.low.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.high.low checked43885_00111000100 checked43885_00111000101
private theorem checked43885_00111000110 : formula43885.low.low.high.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111000111 : formula43885.low.low.high.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100011 : formula43885.low.low.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.high.high checked43885_00111000110 checked43885_00111000111
private theorem checked43885_001110001 : formula43885.low.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low.high checked43885_0011100010 checked43885_0011100011
private theorem checked43885_00111000 : formula43885.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.low checked43885_001110000 checked43885_001110001
private theorem checked43885_00111001000 : formula43885.low.low.high.high.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111001001 : formula43885.low.low.high.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100100 : formula43885.low.low.high.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.low.low checked43885_00111001000 checked43885_00111001001
private theorem checked43885_00111001010 : formula43885.low.low.high.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111001011 : formula43885.low.low.high.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100101 : formula43885.low.low.high.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.low.high checked43885_00111001010 checked43885_00111001011
private theorem checked43885_001110010 : formula43885.low.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.low checked43885_0011100100 checked43885_0011100101
private theorem checked43885_00111001100 : formula43885.low.low.high.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111001101 : formula43885.low.low.high.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100110 : formula43885.low.low.high.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.high.low checked43885_00111001100 checked43885_00111001101
private theorem checked43885_00111001110 : formula43885.low.low.high.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111001111 : formula43885.low.low.high.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011100111 : formula43885.low.low.high.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.high.high checked43885_00111001110 checked43885_00111001111
private theorem checked43885_001110011 : formula43885.low.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high.high checked43885_0011100110 checked43885_0011100111
private theorem checked43885_00111001 : formula43885.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low.high checked43885_001110010 checked43885_001110011
private theorem checked43885_0011100 : formula43885.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.low checked43885_00111000 checked43885_00111001
private theorem checked43885_00111010000 : formula43885.low.low.high.high.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111010001 : formula43885.low.low.high.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101000 : formula43885.low.low.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.low.low checked43885_00111010000 checked43885_00111010001
private theorem checked43885_00111010010 : formula43885.low.low.high.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111010011 : formula43885.low.low.high.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101001 : formula43885.low.low.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.low.high checked43885_00111010010 checked43885_00111010011
private theorem checked43885_001110100 : formula43885.low.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.low checked43885_0011101000 checked43885_0011101001
private theorem checked43885_00111010100 : formula43885.low.low.high.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111010101 : formula43885.low.low.high.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101010 : formula43885.low.low.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.high.low checked43885_00111010100 checked43885_00111010101
private theorem checked43885_00111010110 : formula43885.low.low.high.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111010111 : formula43885.low.low.high.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101011 : formula43885.low.low.high.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.high.high checked43885_00111010110 checked43885_00111010111
private theorem checked43885_001110101 : formula43885.low.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low.high checked43885_0011101010 checked43885_0011101011
private theorem checked43885_00111010 : formula43885.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.low checked43885_001110100 checked43885_001110101
private theorem checked43885_00111011000 : formula43885.low.low.high.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111011001 : formula43885.low.low.high.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101100 : formula43885.low.low.high.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.low.low checked43885_00111011000 checked43885_00111011001
private theorem checked43885_00111011010 : formula43885.low.low.high.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111011011 : formula43885.low.low.high.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101101 : formula43885.low.low.high.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.low.high checked43885_00111011010 checked43885_00111011011
private theorem checked43885_001110110 : formula43885.low.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.low checked43885_0011101100 checked43885_0011101101
private theorem checked43885_00111011100 : formula43885.low.low.high.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00111011101 : formula43885.low.low.high.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101110 : formula43885.low.low.high.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.high.low checked43885_00111011100 checked43885_00111011101
private theorem checked43885_00111011110 : formula43885.low.low.high.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00111011111 : formula43885.low.low.high.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0011101111 : formula43885.low.low.high.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.high.high checked43885_00111011110 checked43885_00111011111
private theorem checked43885_001110111 : formula43885.low.low.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high.high checked43885_0011101110 checked43885_0011101111
private theorem checked43885_00111011 : formula43885.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high.high checked43885_001110110 checked43885_001110111
private theorem checked43885_0011101 : formula43885.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low.high checked43885_00111010 checked43885_00111011
theorem checked43885_001110 : formula43885.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.high.high.low checked43885_0011100 checked43885_0011101
