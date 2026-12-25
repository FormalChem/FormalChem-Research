module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00000100000 : formula43885.low.low.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000100001 : formula43885.low.low.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010000 : formula43885.low.low.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.low.low checked43885_00000100000 checked43885_00000100001
private theorem checked43885_00000100010 : formula43885.low.low.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000100011 : formula43885.low.low.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010001 : formula43885.low.low.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.low.high checked43885_00000100010 checked43885_00000100011
private theorem checked43885_000001000 : formula43885.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.low checked43885_0000010000 checked43885_0000010001
private theorem checked43885_00000100100 : formula43885.low.low.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000100101 : formula43885.low.low.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010010 : formula43885.low.low.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.high.low checked43885_00000100100 checked43885_00000100101
private theorem checked43885_00000100110 : formula43885.low.low.low.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000100111 : formula43885.low.low.low.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010011 : formula43885.low.low.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.high.high checked43885_00000100110 checked43885_00000100111
private theorem checked43885_000001001 : formula43885.low.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low.high checked43885_0000010010 checked43885_0000010011
private theorem checked43885_00000100 : formula43885.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.low checked43885_000001000 checked43885_000001001
private theorem checked43885_00000101000 : formula43885.low.low.low.low.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000101001 : formula43885.low.low.low.low.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010100 : formula43885.low.low.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.low.low checked43885_00000101000 checked43885_00000101001
private theorem checked43885_00000101010 : formula43885.low.low.low.low.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000101011 : formula43885.low.low.low.low.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010101 : formula43885.low.low.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.low.high checked43885_00000101010 checked43885_00000101011
private theorem checked43885_000001010 : formula43885.low.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.low checked43885_0000010100 checked43885_0000010101
private theorem checked43885_00000101100 : formula43885.low.low.low.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000101101 : formula43885.low.low.low.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010110 : formula43885.low.low.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.high.low checked43885_00000101100 checked43885_00000101101
private theorem checked43885_00000101110 : formula43885.low.low.low.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000101111 : formula43885.low.low.low.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000010111 : formula43885.low.low.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.high.high checked43885_00000101110 checked43885_00000101111
private theorem checked43885_000001011 : formula43885.low.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high.high checked43885_0000010110 checked43885_0000010111
private theorem checked43885_00000101 : formula43885.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low.high checked43885_000001010 checked43885_000001011
private theorem checked43885_0000010 : formula43885.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.low checked43885_00000100 checked43885_00000101
private theorem checked43885_00000110000 : formula43885.low.low.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000110001 : formula43885.low.low.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011000 : formula43885.low.low.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.low.low checked43885_00000110000 checked43885_00000110001
private theorem checked43885_00000110010 : formula43885.low.low.low.low.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000110011 : formula43885.low.low.low.low.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011001 : formula43885.low.low.low.low.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.low.high checked43885_00000110010 checked43885_00000110011
private theorem checked43885_000001100 : formula43885.low.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.low checked43885_0000011000 checked43885_0000011001
private theorem checked43885_00000110100 : formula43885.low.low.low.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000110101 : formula43885.low.low.low.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011010 : formula43885.low.low.low.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.high.low checked43885_00000110100 checked43885_00000110101
private theorem checked43885_00000110110 : formula43885.low.low.low.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000110111 : formula43885.low.low.low.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011011 : formula43885.low.low.low.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.high.high checked43885_00000110110 checked43885_00000110111
private theorem checked43885_000001101 : formula43885.low.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low.high checked43885_0000011010 checked43885_0000011011
private theorem checked43885_00000110 : formula43885.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.low checked43885_000001100 checked43885_000001101
private theorem checked43885_00000111000 : formula43885.low.low.low.low.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000111001 : formula43885.low.low.low.low.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011100 : formula43885.low.low.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.low.low checked43885_00000111000 checked43885_00000111001
private theorem checked43885_00000111010 : formula43885.low.low.low.low.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000111011 : formula43885.low.low.low.low.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011101 : formula43885.low.low.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.low.high checked43885_00000111010 checked43885_00000111011
private theorem checked43885_000001110 : formula43885.low.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.low checked43885_0000011100 checked43885_0000011101
private theorem checked43885_00000111100 : formula43885.low.low.low.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000111101 : formula43885.low.low.low.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011110 : formula43885.low.low.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.high.low checked43885_00000111100 checked43885_00000111101
private theorem checked43885_00000111110 : formula43885.low.low.low.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000111111 : formula43885.low.low.low.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000011111 : formula43885.low.low.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.high.high checked43885_00000111110 checked43885_00000111111
private theorem checked43885_000001111 : formula43885.low.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high.high checked43885_0000011110 checked43885_0000011111
private theorem checked43885_00000111 : formula43885.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high.high checked43885_000001110 checked43885_000001111
private theorem checked43885_0000011 : formula43885.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high.high checked43885_00000110 checked43885_00000111
theorem checked43885_000001 : formula43885.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.high checked43885_0000010 checked43885_0000011
