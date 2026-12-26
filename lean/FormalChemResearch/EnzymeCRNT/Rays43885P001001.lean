module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00100100000 : formula43885.low.low.high.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100100001 : formula43885.low.low.high.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010000 : formula43885.low.low.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.low.low checked43885_00100100000 checked43885_00100100001
private theorem checked43885_00100100010 : formula43885.low.low.high.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100100011 : formula43885.low.low.high.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010001 : formula43885.low.low.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.low.high checked43885_00100100010 checked43885_00100100011
private theorem checked43885_001001000 : formula43885.low.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.low checked43885_0010010000 checked43885_0010010001
private theorem checked43885_00100100100 : formula43885.low.low.high.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100100101 : formula43885.low.low.high.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010010 : formula43885.low.low.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.high.low checked43885_00100100100 checked43885_00100100101
private theorem checked43885_00100100110 : formula43885.low.low.high.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100100111 : formula43885.low.low.high.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010011 : formula43885.low.low.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.high.high checked43885_00100100110 checked43885_00100100111
private theorem checked43885_001001001 : formula43885.low.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low.high checked43885_0010010010 checked43885_0010010011
private theorem checked43885_00100100 : formula43885.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.low checked43885_001001000 checked43885_001001001
private theorem checked43885_00100101000 : formula43885.low.low.high.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100101001 : formula43885.low.low.high.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010100 : formula43885.low.low.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.low.low checked43885_00100101000 checked43885_00100101001
private theorem checked43885_00100101010 : formula43885.low.low.high.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100101011 : formula43885.low.low.high.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010101 : formula43885.low.low.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.low.high checked43885_00100101010 checked43885_00100101011
private theorem checked43885_001001010 : formula43885.low.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.low checked43885_0010010100 checked43885_0010010101
private theorem checked43885_00100101100 : formula43885.low.low.high.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100101101 : formula43885.low.low.high.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010110 : formula43885.low.low.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.high.low checked43885_00100101100 checked43885_00100101101
private theorem checked43885_00100101110 : formula43885.low.low.high.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100101111 : formula43885.low.low.high.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010010111 : formula43885.low.low.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.high.high checked43885_00100101110 checked43885_00100101111
private theorem checked43885_001001011 : formula43885.low.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high.high checked43885_0010010110 checked43885_0010010111
private theorem checked43885_00100101 : formula43885.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low.high checked43885_001001010 checked43885_001001011
private theorem checked43885_0010010 : formula43885.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.low checked43885_00100100 checked43885_00100101
private theorem checked43885_00100110000 : formula43885.low.low.high.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100110001 : formula43885.low.low.high.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011000 : formula43885.low.low.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.low.low checked43885_00100110000 checked43885_00100110001
private theorem checked43885_00100110010 : formula43885.low.low.high.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100110011 : formula43885.low.low.high.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011001 : formula43885.low.low.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.low.high checked43885_00100110010 checked43885_00100110011
private theorem checked43885_001001100 : formula43885.low.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.low checked43885_0010011000 checked43885_0010011001
private theorem checked43885_00100110100 : formula43885.low.low.high.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100110101 : formula43885.low.low.high.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011010 : formula43885.low.low.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.high.low checked43885_00100110100 checked43885_00100110101
private theorem checked43885_00100110110 : formula43885.low.low.high.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100110111 : formula43885.low.low.high.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011011 : formula43885.low.low.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.high.high checked43885_00100110110 checked43885_00100110111
private theorem checked43885_001001101 : formula43885.low.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low.high checked43885_0010011010 checked43885_0010011011
private theorem checked43885_00100110 : formula43885.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.low checked43885_001001100 checked43885_001001101
private theorem checked43885_00100111000 : formula43885.low.low.high.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100111001 : formula43885.low.low.high.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011100 : formula43885.low.low.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.low.low checked43885_00100111000 checked43885_00100111001
private theorem checked43885_00100111010 : formula43885.low.low.high.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100111011 : formula43885.low.low.high.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011101 : formula43885.low.low.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.low.high checked43885_00100111010 checked43885_00100111011
private theorem checked43885_001001110 : formula43885.low.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.low checked43885_0010011100 checked43885_0010011101
private theorem checked43885_00100111100 : formula43885.low.low.high.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00100111101 : formula43885.low.low.high.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011110 : formula43885.low.low.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.high.low checked43885_00100111100 checked43885_00100111101
private theorem checked43885_00100111110 : formula43885.low.low.high.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00100111111 : formula43885.low.low.high.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010011111 : formula43885.low.low.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.high.high checked43885_00100111110 checked43885_00100111111
private theorem checked43885_001001111 : formula43885.low.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high.high checked43885_0010011110 checked43885_0010011111
private theorem checked43885_00100111 : formula43885.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high.high checked43885_001001110 checked43885_001001111
private theorem checked43885_0010011 : formula43885.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high.high checked43885_00100110 checked43885_00100111
theorem checked43885_001001 : formula43885.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.low.high checked43885_0010010 checked43885_0010011
