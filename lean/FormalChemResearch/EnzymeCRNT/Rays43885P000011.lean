module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00001100000 : formula43885.low.low.low.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001100001 : formula43885.low.low.low.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110000 : formula43885.low.low.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.low.low checked43885_00001100000 checked43885_00001100001
private theorem checked43885_00001100010 : formula43885.low.low.low.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001100011 : formula43885.low.low.low.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110001 : formula43885.low.low.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.low.high checked43885_00001100010 checked43885_00001100011
private theorem checked43885_000011000 : formula43885.low.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.low checked43885_0000110000 checked43885_0000110001
private theorem checked43885_00001100100 : formula43885.low.low.low.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001100101 : formula43885.low.low.low.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110010 : formula43885.low.low.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.high.low checked43885_00001100100 checked43885_00001100101
private theorem checked43885_00001100110 : formula43885.low.low.low.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001100111 : formula43885.low.low.low.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110011 : formula43885.low.low.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.high.high checked43885_00001100110 checked43885_00001100111
private theorem checked43885_000011001 : formula43885.low.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low.high checked43885_0000110010 checked43885_0000110011
private theorem checked43885_00001100 : formula43885.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.low checked43885_000011000 checked43885_000011001
private theorem checked43885_00001101000 : formula43885.low.low.low.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001101001 : formula43885.low.low.low.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110100 : formula43885.low.low.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.low.low checked43885_00001101000 checked43885_00001101001
private theorem checked43885_00001101010 : formula43885.low.low.low.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001101011 : formula43885.low.low.low.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110101 : formula43885.low.low.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.low.high checked43885_00001101010 checked43885_00001101011
private theorem checked43885_000011010 : formula43885.low.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.low checked43885_0000110100 checked43885_0000110101
private theorem checked43885_00001101100 : formula43885.low.low.low.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001101101 : formula43885.low.low.low.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110110 : formula43885.low.low.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.high.low checked43885_00001101100 checked43885_00001101101
private theorem checked43885_00001101110 : formula43885.low.low.low.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001101111 : formula43885.low.low.low.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000110111 : formula43885.low.low.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.high.high checked43885_00001101110 checked43885_00001101111
private theorem checked43885_000011011 : formula43885.low.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high.high checked43885_0000110110 checked43885_0000110111
private theorem checked43885_00001101 : formula43885.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low.high checked43885_000011010 checked43885_000011011
private theorem checked43885_0000110 : formula43885.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.low checked43885_00001100 checked43885_00001101
private theorem checked43885_00001110000 : formula43885.low.low.low.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001110001 : formula43885.low.low.low.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111000 : formula43885.low.low.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.low.low checked43885_00001110000 checked43885_00001110001
private theorem checked43885_00001110010 : formula43885.low.low.low.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001110011 : formula43885.low.low.low.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111001 : formula43885.low.low.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.low.high checked43885_00001110010 checked43885_00001110011
private theorem checked43885_000011100 : formula43885.low.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.low checked43885_0000111000 checked43885_0000111001
private theorem checked43885_00001110100 : formula43885.low.low.low.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001110101 : formula43885.low.low.low.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111010 : formula43885.low.low.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.high.low checked43885_00001110100 checked43885_00001110101
private theorem checked43885_00001110110 : formula43885.low.low.low.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001110111 : formula43885.low.low.low.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111011 : formula43885.low.low.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.high.high checked43885_00001110110 checked43885_00001110111
private theorem checked43885_000011101 : formula43885.low.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low.high checked43885_0000111010 checked43885_0000111011
private theorem checked43885_00001110 : formula43885.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.low checked43885_000011100 checked43885_000011101
private theorem checked43885_00001111000 : formula43885.low.low.low.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001111001 : formula43885.low.low.low.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111100 : formula43885.low.low.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.low.low checked43885_00001111000 checked43885_00001111001
private theorem checked43885_00001111010 : formula43885.low.low.low.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001111011 : formula43885.low.low.low.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111101 : formula43885.low.low.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.low.high checked43885_00001111010 checked43885_00001111011
private theorem checked43885_000011110 : formula43885.low.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.low checked43885_0000111100 checked43885_0000111101
private theorem checked43885_00001111100 : formula43885.low.low.low.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00001111101 : formula43885.low.low.low.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111110 : formula43885.low.low.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.high.low checked43885_00001111100 checked43885_00001111101
private theorem checked43885_00001111110 : formula43885.low.low.low.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00001111111 : formula43885.low.low.low.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000111111 : formula43885.low.low.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.high.high checked43885_00001111110 checked43885_00001111111
private theorem checked43885_000011111 : formula43885.low.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high.high checked43885_0000111110 checked43885_0000111111
private theorem checked43885_00001111 : formula43885.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high.high checked43885_000011110 checked43885_000011111
private theorem checked43885_0000111 : formula43885.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high.high checked43885_00001110 checked43885_00001111
theorem checked43885_000011 : formula43885.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.high.high checked43885_0000110 checked43885_0000111
