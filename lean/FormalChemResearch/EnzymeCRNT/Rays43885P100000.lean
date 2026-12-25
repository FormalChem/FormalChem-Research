module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10000000000 : formula43885.high.low.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000000001 : formula43885.high.low.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000000 : formula43885.high.low.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.low.low checked43885_10000000000 checked43885_10000000001
private theorem checked43885_10000000010 : formula43885.high.low.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000000011 : formula43885.high.low.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000001 : formula43885.high.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.low.high checked43885_10000000010 checked43885_10000000011
private theorem checked43885_100000000 : formula43885.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.low checked43885_1000000000 checked43885_1000000001
private theorem checked43885_10000000100 : formula43885.high.low.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000000101 : formula43885.high.low.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000010 : formula43885.high.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.high.low checked43885_10000000100 checked43885_10000000101
private theorem checked43885_10000000110 : formula43885.high.low.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000000111 : formula43885.high.low.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000011 : formula43885.high.low.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.high.high checked43885_10000000110 checked43885_10000000111
private theorem checked43885_100000001 : formula43885.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low.high checked43885_1000000010 checked43885_1000000011
private theorem checked43885_10000000 : formula43885.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.low checked43885_100000000 checked43885_100000001
private theorem checked43885_10000001000 : formula43885.high.low.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000001001 : formula43885.high.low.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000100 : formula43885.high.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.low.low checked43885_10000001000 checked43885_10000001001
private theorem checked43885_10000001010 : formula43885.high.low.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000001011 : formula43885.high.low.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000101 : formula43885.high.low.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.low.high checked43885_10000001010 checked43885_10000001011
private theorem checked43885_100000010 : formula43885.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.low checked43885_1000000100 checked43885_1000000101
private theorem checked43885_10000001100 : formula43885.high.low.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000001101 : formula43885.high.low.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000110 : formula43885.high.low.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.high.low checked43885_10000001100 checked43885_10000001101
private theorem checked43885_10000001110 : formula43885.high.low.low.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000001111 : formula43885.high.low.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000000111 : formula43885.high.low.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.high.high checked43885_10000001110 checked43885_10000001111
private theorem checked43885_100000011 : formula43885.high.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high.high checked43885_1000000110 checked43885_1000000111
private theorem checked43885_10000001 : formula43885.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low.high checked43885_100000010 checked43885_100000011
private theorem checked43885_1000000 : formula43885.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.low checked43885_10000000 checked43885_10000001
private theorem checked43885_10000010000 : formula43885.high.low.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000010001 : formula43885.high.low.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001000 : formula43885.high.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.low.low checked43885_10000010000 checked43885_10000010001
private theorem checked43885_10000010010 : formula43885.high.low.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000010011 : formula43885.high.low.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001001 : formula43885.high.low.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.low.high checked43885_10000010010 checked43885_10000010011
private theorem checked43885_100000100 : formula43885.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.low checked43885_1000001000 checked43885_1000001001
private theorem checked43885_10000010100 : formula43885.high.low.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000010101 : formula43885.high.low.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001010 : formula43885.high.low.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.high.low checked43885_10000010100 checked43885_10000010101
private theorem checked43885_10000010110 : formula43885.high.low.low.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000010111 : formula43885.high.low.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001011 : formula43885.high.low.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.high.high checked43885_10000010110 checked43885_10000010111
private theorem checked43885_100000101 : formula43885.high.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low.high checked43885_1000001010 checked43885_1000001011
private theorem checked43885_10000010 : formula43885.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.low checked43885_100000100 checked43885_100000101
private theorem checked43885_10000011000 : formula43885.high.low.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000011001 : formula43885.high.low.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001100 : formula43885.high.low.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.low.low checked43885_10000011000 checked43885_10000011001
private theorem checked43885_10000011010 : formula43885.high.low.low.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000011011 : formula43885.high.low.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001101 : formula43885.high.low.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.low.high checked43885_10000011010 checked43885_10000011011
private theorem checked43885_100000110 : formula43885.high.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.low checked43885_1000001100 checked43885_1000001101
private theorem checked43885_10000011100 : formula43885.high.low.low.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10000011101 : formula43885.high.low.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001110 : formula43885.high.low.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.high.low checked43885_10000011100 checked43885_10000011101
private theorem checked43885_10000011110 : formula43885.high.low.low.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10000011111 : formula43885.high.low.low.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1000001111 : formula43885.high.low.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.high.high checked43885_10000011110 checked43885_10000011111
private theorem checked43885_100000111 : formula43885.high.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high.high checked43885_1000001110 checked43885_1000001111
private theorem checked43885_10000011 : formula43885.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high.high checked43885_100000110 checked43885_100000111
private theorem checked43885_1000001 : formula43885.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low.high checked43885_10000010 checked43885_10000011
theorem checked43885_100000 : formula43885.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.low.low.low checked43885_1000000 checked43885_1000001
