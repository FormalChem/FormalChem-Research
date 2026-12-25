module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11000000000 : formula43885.high.high.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000000001 : formula43885.high.high.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000000 : formula43885.high.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.low.low checked43885_11000000000 checked43885_11000000001
private theorem checked43885_11000000010 : formula43885.high.high.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000000011 : formula43885.high.high.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000001 : formula43885.high.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.low.high checked43885_11000000010 checked43885_11000000011
private theorem checked43885_110000000 : formula43885.high.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.low checked43885_1100000000 checked43885_1100000001
private theorem checked43885_11000000100 : formula43885.high.high.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000000101 : formula43885.high.high.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000010 : formula43885.high.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.high.low checked43885_11000000100 checked43885_11000000101
private theorem checked43885_11000000110 : formula43885.high.high.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000000111 : formula43885.high.high.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000011 : formula43885.high.high.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.high.high checked43885_11000000110 checked43885_11000000111
private theorem checked43885_110000001 : formula43885.high.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low.high checked43885_1100000010 checked43885_1100000011
private theorem checked43885_11000000 : formula43885.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.low checked43885_110000000 checked43885_110000001
private theorem checked43885_11000001000 : formula43885.high.high.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000001001 : formula43885.high.high.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000100 : formula43885.high.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.low.low checked43885_11000001000 checked43885_11000001001
private theorem checked43885_11000001010 : formula43885.high.high.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000001011 : formula43885.high.high.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000101 : formula43885.high.high.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.low.high checked43885_11000001010 checked43885_11000001011
private theorem checked43885_110000010 : formula43885.high.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.low checked43885_1100000100 checked43885_1100000101
private theorem checked43885_11000001100 : formula43885.high.high.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000001101 : formula43885.high.high.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000110 : formula43885.high.high.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.high.low checked43885_11000001100 checked43885_11000001101
private theorem checked43885_11000001110 : formula43885.high.high.low.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000001111 : formula43885.high.high.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100000111 : formula43885.high.high.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.high.high checked43885_11000001110 checked43885_11000001111
private theorem checked43885_110000011 : formula43885.high.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high.high checked43885_1100000110 checked43885_1100000111
private theorem checked43885_11000001 : formula43885.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low.high checked43885_110000010 checked43885_110000011
private theorem checked43885_1100000 : formula43885.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.low checked43885_11000000 checked43885_11000001
private theorem checked43885_11000010000 : formula43885.high.high.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000010001 : formula43885.high.high.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001000 : formula43885.high.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.low.low checked43885_11000010000 checked43885_11000010001
private theorem checked43885_11000010010 : formula43885.high.high.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000010011 : formula43885.high.high.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001001 : formula43885.high.high.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.low.high checked43885_11000010010 checked43885_11000010011
private theorem checked43885_110000100 : formula43885.high.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.low checked43885_1100001000 checked43885_1100001001
private theorem checked43885_11000010100 : formula43885.high.high.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000010101 : formula43885.high.high.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001010 : formula43885.high.high.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.high.low checked43885_11000010100 checked43885_11000010101
private theorem checked43885_11000010110 : formula43885.high.high.low.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000010111 : formula43885.high.high.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001011 : formula43885.high.high.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.high.high checked43885_11000010110 checked43885_11000010111
private theorem checked43885_110000101 : formula43885.high.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low.high checked43885_1100001010 checked43885_1100001011
private theorem checked43885_11000010 : formula43885.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.low checked43885_110000100 checked43885_110000101
private theorem checked43885_11000011000 : formula43885.high.high.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000011001 : formula43885.high.high.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001100 : formula43885.high.high.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.low.low checked43885_11000011000 checked43885_11000011001
private theorem checked43885_11000011010 : formula43885.high.high.low.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000011011 : formula43885.high.high.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001101 : formula43885.high.high.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.low.high checked43885_11000011010 checked43885_11000011011
private theorem checked43885_110000110 : formula43885.high.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.low checked43885_1100001100 checked43885_1100001101
private theorem checked43885_11000011100 : formula43885.high.high.low.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11000011101 : formula43885.high.high.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001110 : formula43885.high.high.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.high.low checked43885_11000011100 checked43885_11000011101
private theorem checked43885_11000011110 : formula43885.high.high.low.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11000011111 : formula43885.high.high.low.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100001111 : formula43885.high.high.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.high.high checked43885_11000011110 checked43885_11000011111
private theorem checked43885_110000111 : formula43885.high.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high.high checked43885_1100001110 checked43885_1100001111
private theorem checked43885_11000011 : formula43885.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high.high checked43885_110000110 checked43885_110000111
private theorem checked43885_1100001 : formula43885.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low.high checked43885_11000010 checked43885_11000011
theorem checked43885_110000 : formula43885.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.low.low checked43885_1100000 checked43885_1100001
