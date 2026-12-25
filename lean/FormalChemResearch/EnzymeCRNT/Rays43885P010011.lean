module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01001100000 : formula43885.low.high.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001100001 : formula43885.low.high.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110000 : formula43885.low.high.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.low.low checked43885_01001100000 checked43885_01001100001
private theorem checked43885_01001100010 : formula43885.low.high.low.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001100011 : formula43885.low.high.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110001 : formula43885.low.high.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.low.high checked43885_01001100010 checked43885_01001100011
private theorem checked43885_010011000 : formula43885.low.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.low checked43885_0100110000 checked43885_0100110001
private theorem checked43885_01001100100 : formula43885.low.high.low.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001100101 : formula43885.low.high.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110010 : formula43885.low.high.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.high.low checked43885_01001100100 checked43885_01001100101
private theorem checked43885_01001100110 : formula43885.low.high.low.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001100111 : formula43885.low.high.low.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110011 : formula43885.low.high.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.high.high checked43885_01001100110 checked43885_01001100111
private theorem checked43885_010011001 : formula43885.low.high.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low.high checked43885_0100110010 checked43885_0100110011
private theorem checked43885_01001100 : formula43885.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.low checked43885_010011000 checked43885_010011001
private theorem checked43885_01001101000 : formula43885.low.high.low.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001101001 : formula43885.low.high.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110100 : formula43885.low.high.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.low.low checked43885_01001101000 checked43885_01001101001
private theorem checked43885_01001101010 : formula43885.low.high.low.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001101011 : formula43885.low.high.low.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110101 : formula43885.low.high.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.low.high checked43885_01001101010 checked43885_01001101011
private theorem checked43885_010011010 : formula43885.low.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.low checked43885_0100110100 checked43885_0100110101
private theorem checked43885_01001101100 : formula43885.low.high.low.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001101101 : formula43885.low.high.low.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110110 : formula43885.low.high.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.high.low checked43885_01001101100 checked43885_01001101101
private theorem checked43885_01001101110 : formula43885.low.high.low.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001101111 : formula43885.low.high.low.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100110111 : formula43885.low.high.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.high.high checked43885_01001101110 checked43885_01001101111
private theorem checked43885_010011011 : formula43885.low.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high.high checked43885_0100110110 checked43885_0100110111
private theorem checked43885_01001101 : formula43885.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low.high checked43885_010011010 checked43885_010011011
private theorem checked43885_0100110 : formula43885.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.low checked43885_01001100 checked43885_01001101
private theorem checked43885_01001110000 : formula43885.low.high.low.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001110001 : formula43885.low.high.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111000 : formula43885.low.high.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.low.low checked43885_01001110000 checked43885_01001110001
private theorem checked43885_01001110010 : formula43885.low.high.low.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001110011 : formula43885.low.high.low.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111001 : formula43885.low.high.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.low.high checked43885_01001110010 checked43885_01001110011
private theorem checked43885_010011100 : formula43885.low.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.low checked43885_0100111000 checked43885_0100111001
private theorem checked43885_01001110100 : formula43885.low.high.low.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001110101 : formula43885.low.high.low.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111010 : formula43885.low.high.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.high.low checked43885_01001110100 checked43885_01001110101
private theorem checked43885_01001110110 : formula43885.low.high.low.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001110111 : formula43885.low.high.low.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111011 : formula43885.low.high.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.high.high checked43885_01001110110 checked43885_01001110111
private theorem checked43885_010011101 : formula43885.low.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low.high checked43885_0100111010 checked43885_0100111011
private theorem checked43885_01001110 : formula43885.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.low checked43885_010011100 checked43885_010011101
private theorem checked43885_01001111000 : formula43885.low.high.low.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001111001 : formula43885.low.high.low.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111100 : formula43885.low.high.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.low.low checked43885_01001111000 checked43885_01001111001
private theorem checked43885_01001111010 : formula43885.low.high.low.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001111011 : formula43885.low.high.low.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111101 : formula43885.low.high.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.low.high checked43885_01001111010 checked43885_01001111011
private theorem checked43885_010011110 : formula43885.low.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.low checked43885_0100111100 checked43885_0100111101
private theorem checked43885_01001111100 : formula43885.low.high.low.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001111101 : formula43885.low.high.low.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111110 : formula43885.low.high.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.high.low checked43885_01001111100 checked43885_01001111101
private theorem checked43885_01001111110 : formula43885.low.high.low.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001111111 : formula43885.low.high.low.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100111111 : formula43885.low.high.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.high.high checked43885_01001111110 checked43885_01001111111
private theorem checked43885_010011111 : formula43885.low.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high.high checked43885_0100111110 checked43885_0100111111
private theorem checked43885_01001111 : formula43885.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high.high checked43885_010011110 checked43885_010011111
private theorem checked43885_0100111 : formula43885.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high.high checked43885_01001110 checked43885_01001111
theorem checked43885_010011 : formula43885.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.high checked43885_0100110 checked43885_0100111
