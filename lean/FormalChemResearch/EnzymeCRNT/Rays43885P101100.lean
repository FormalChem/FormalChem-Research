module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10110000000 : formula43885.high.low.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110000001 : formula43885.high.low.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000000 : formula43885.high.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.low.low checked43885_10110000000 checked43885_10110000001
private theorem checked43885_10110000010 : formula43885.high.low.high.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110000011 : formula43885.high.low.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000001 : formula43885.high.low.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.low.high checked43885_10110000010 checked43885_10110000011
private theorem checked43885_101100000 : formula43885.high.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.low checked43885_1011000000 checked43885_1011000001
private theorem checked43885_10110000100 : formula43885.high.low.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110000101 : formula43885.high.low.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000010 : formula43885.high.low.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.high.low checked43885_10110000100 checked43885_10110000101
private theorem checked43885_10110000110 : formula43885.high.low.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110000111 : formula43885.high.low.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000011 : formula43885.high.low.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.high.high checked43885_10110000110 checked43885_10110000111
private theorem checked43885_101100001 : formula43885.high.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low.high checked43885_1011000010 checked43885_1011000011
private theorem checked43885_10110000 : formula43885.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.low checked43885_101100000 checked43885_101100001
private theorem checked43885_10110001000 : formula43885.high.low.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110001001 : formula43885.high.low.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000100 : formula43885.high.low.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.low.low checked43885_10110001000 checked43885_10110001001
private theorem checked43885_10110001010 : formula43885.high.low.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110001011 : formula43885.high.low.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000101 : formula43885.high.low.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.low.high checked43885_10110001010 checked43885_10110001011
private theorem checked43885_101100010 : formula43885.high.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.low checked43885_1011000100 checked43885_1011000101
private theorem checked43885_10110001100 : formula43885.high.low.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110001101 : formula43885.high.low.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000110 : formula43885.high.low.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.high.low checked43885_10110001100 checked43885_10110001101
private theorem checked43885_10110001110 : formula43885.high.low.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110001111 : formula43885.high.low.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011000111 : formula43885.high.low.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.high.high checked43885_10110001110 checked43885_10110001111
private theorem checked43885_101100011 : formula43885.high.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high.high checked43885_1011000110 checked43885_1011000111
private theorem checked43885_10110001 : formula43885.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low.high checked43885_101100010 checked43885_101100011
private theorem checked43885_1011000 : formula43885.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.low checked43885_10110000 checked43885_10110001
private theorem checked43885_10110010000 : formula43885.high.low.high.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110010001 : formula43885.high.low.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001000 : formula43885.high.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.low.low checked43885_10110010000 checked43885_10110010001
private theorem checked43885_10110010010 : formula43885.high.low.high.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110010011 : formula43885.high.low.high.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001001 : formula43885.high.low.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.low.high checked43885_10110010010 checked43885_10110010011
private theorem checked43885_101100100 : formula43885.high.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.low checked43885_1011001000 checked43885_1011001001
private theorem checked43885_10110010100 : formula43885.high.low.high.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110010101 : formula43885.high.low.high.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001010 : formula43885.high.low.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.high.low checked43885_10110010100 checked43885_10110010101
private theorem checked43885_10110010110 : formula43885.high.low.high.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110010111 : formula43885.high.low.high.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001011 : formula43885.high.low.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.high.high checked43885_10110010110 checked43885_10110010111
private theorem checked43885_101100101 : formula43885.high.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low.high checked43885_1011001010 checked43885_1011001011
private theorem checked43885_10110010 : formula43885.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.low checked43885_101100100 checked43885_101100101
private theorem checked43885_10110011000 : formula43885.high.low.high.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110011001 : formula43885.high.low.high.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001100 : formula43885.high.low.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.low.low checked43885_10110011000 checked43885_10110011001
private theorem checked43885_10110011010 : formula43885.high.low.high.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110011011 : formula43885.high.low.high.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001101 : formula43885.high.low.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.low.high checked43885_10110011010 checked43885_10110011011
private theorem checked43885_101100110 : formula43885.high.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.low checked43885_1011001100 checked43885_1011001101
private theorem checked43885_10110011100 : formula43885.high.low.high.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10110011101 : formula43885.high.low.high.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001110 : formula43885.high.low.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.high.low checked43885_10110011100 checked43885_10110011101
private theorem checked43885_10110011110 : formula43885.high.low.high.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10110011111 : formula43885.high.low.high.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011001111 : formula43885.high.low.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.high.high checked43885_10110011110 checked43885_10110011111
private theorem checked43885_101100111 : formula43885.high.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high.high checked43885_1011001110 checked43885_1011001111
private theorem checked43885_10110011 : formula43885.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high.high checked43885_101100110 checked43885_101100111
private theorem checked43885_1011001 : formula43885.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low.high checked43885_10110010 checked43885_10110011
theorem checked43885_101100 : formula43885.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.low.low checked43885_1011000 checked43885_1011001
