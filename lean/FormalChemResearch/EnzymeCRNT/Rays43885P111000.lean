module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11100000000 : formula43885.high.high.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100000001 : formula43885.high.high.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000000 : formula43885.high.high.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.low.low checked43885_11100000000 checked43885_11100000001
private theorem checked43885_11100000010 : formula43885.high.high.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100000011 : formula43885.high.high.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000001 : formula43885.high.high.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.low.high checked43885_11100000010 checked43885_11100000011
private theorem checked43885_111000000 : formula43885.high.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.low checked43885_1110000000 checked43885_1110000001
private theorem checked43885_11100000100 : formula43885.high.high.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100000101 : formula43885.high.high.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000010 : formula43885.high.high.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.high.low checked43885_11100000100 checked43885_11100000101
private theorem checked43885_11100000110 : formula43885.high.high.high.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100000111 : formula43885.high.high.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000011 : formula43885.high.high.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.high.high checked43885_11100000110 checked43885_11100000111
private theorem checked43885_111000001 : formula43885.high.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low.high checked43885_1110000010 checked43885_1110000011
private theorem checked43885_11100000 : formula43885.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.low checked43885_111000000 checked43885_111000001
private theorem checked43885_11100001000 : formula43885.high.high.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100001001 : formula43885.high.high.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000100 : formula43885.high.high.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.low.low checked43885_11100001000 checked43885_11100001001
private theorem checked43885_11100001010 : formula43885.high.high.high.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100001011 : formula43885.high.high.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000101 : formula43885.high.high.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.low.high checked43885_11100001010 checked43885_11100001011
private theorem checked43885_111000010 : formula43885.high.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.low checked43885_1110000100 checked43885_1110000101
private theorem checked43885_11100001100 : formula43885.high.high.high.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100001101 : formula43885.high.high.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000110 : formula43885.high.high.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.high.low checked43885_11100001100 checked43885_11100001101
private theorem checked43885_11100001110 : formula43885.high.high.high.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100001111 : formula43885.high.high.high.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110000111 : formula43885.high.high.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.high.high checked43885_11100001110 checked43885_11100001111
private theorem checked43885_111000011 : formula43885.high.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high.high checked43885_1110000110 checked43885_1110000111
private theorem checked43885_11100001 : formula43885.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low.high checked43885_111000010 checked43885_111000011
private theorem checked43885_1110000 : formula43885.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.low checked43885_11100000 checked43885_11100001
private theorem checked43885_11100010000 : formula43885.high.high.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100010001 : formula43885.high.high.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001000 : formula43885.high.high.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.low.low checked43885_11100010000 checked43885_11100010001
private theorem checked43885_11100010010 : formula43885.high.high.high.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100010011 : formula43885.high.high.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001001 : formula43885.high.high.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.low.high checked43885_11100010010 checked43885_11100010011
private theorem checked43885_111000100 : formula43885.high.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.low checked43885_1110001000 checked43885_1110001001
private theorem checked43885_11100010100 : formula43885.high.high.high.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100010101 : formula43885.high.high.high.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001010 : formula43885.high.high.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.high.low checked43885_11100010100 checked43885_11100010101
private theorem checked43885_11100010110 : formula43885.high.high.high.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100010111 : formula43885.high.high.high.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001011 : formula43885.high.high.high.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.high.high checked43885_11100010110 checked43885_11100010111
private theorem checked43885_111000101 : formula43885.high.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low.high checked43885_1110001010 checked43885_1110001011
private theorem checked43885_11100010 : formula43885.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.low checked43885_111000100 checked43885_111000101
private theorem checked43885_11100011000 : formula43885.high.high.high.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100011001 : formula43885.high.high.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001100 : formula43885.high.high.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.low.low checked43885_11100011000 checked43885_11100011001
private theorem checked43885_11100011010 : formula43885.high.high.high.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100011011 : formula43885.high.high.high.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001101 : formula43885.high.high.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.low.high checked43885_11100011010 checked43885_11100011011
private theorem checked43885_111000110 : formula43885.high.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.low checked43885_1110001100 checked43885_1110001101
private theorem checked43885_11100011100 : formula43885.high.high.high.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11100011101 : formula43885.high.high.high.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001110 : formula43885.high.high.high.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.high.low checked43885_11100011100 checked43885_11100011101
private theorem checked43885_11100011110 : formula43885.high.high.high.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11100011111 : formula43885.high.high.high.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1110001111 : formula43885.high.high.high.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.high.high checked43885_11100011110 checked43885_11100011111
private theorem checked43885_111000111 : formula43885.high.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high.high checked43885_1110001110 checked43885_1110001111
private theorem checked43885_11100011 : formula43885.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high.high checked43885_111000110 checked43885_111000111
private theorem checked43885_1110001 : formula43885.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low.high checked43885_11100010 checked43885_11100011
theorem checked43885_111000 : formula43885.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.high.low.low.low checked43885_1110000 checked43885_1110001
