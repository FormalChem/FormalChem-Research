module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01000000000 : formula43885.low.high.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000000001 : formula43885.low.high.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000000 : formula43885.low.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.low.low checked43885_01000000000 checked43885_01000000001
private theorem checked43885_01000000010 : formula43885.low.high.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000000011 : formula43885.low.high.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000001 : formula43885.low.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.low.high checked43885_01000000010 checked43885_01000000011
private theorem checked43885_010000000 : formula43885.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.low checked43885_0100000000 checked43885_0100000001
private theorem checked43885_01000000100 : formula43885.low.high.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000000101 : formula43885.low.high.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000010 : formula43885.low.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.high.low checked43885_01000000100 checked43885_01000000101
private theorem checked43885_01000000110 : formula43885.low.high.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000000111 : formula43885.low.high.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000011 : formula43885.low.high.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.high.high checked43885_01000000110 checked43885_01000000111
private theorem checked43885_010000001 : formula43885.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low.high checked43885_0100000010 checked43885_0100000011
private theorem checked43885_01000000 : formula43885.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.low checked43885_010000000 checked43885_010000001
private theorem checked43885_01000001000 : formula43885.low.high.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000001001 : formula43885.low.high.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000100 : formula43885.low.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.low.low checked43885_01000001000 checked43885_01000001001
private theorem checked43885_01000001010 : formula43885.low.high.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000001011 : formula43885.low.high.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000101 : formula43885.low.high.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.low.high checked43885_01000001010 checked43885_01000001011
private theorem checked43885_010000010 : formula43885.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.low checked43885_0100000100 checked43885_0100000101
private theorem checked43885_01000001100 : formula43885.low.high.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000001101 : formula43885.low.high.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000110 : formula43885.low.high.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.high.low checked43885_01000001100 checked43885_01000001101
private theorem checked43885_01000001110 : formula43885.low.high.low.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000001111 : formula43885.low.high.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100000111 : formula43885.low.high.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.high.high checked43885_01000001110 checked43885_01000001111
private theorem checked43885_010000011 : formula43885.low.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high.high checked43885_0100000110 checked43885_0100000111
private theorem checked43885_01000001 : formula43885.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low.high checked43885_010000010 checked43885_010000011
private theorem checked43885_0100000 : formula43885.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.low checked43885_01000000 checked43885_01000001
private theorem checked43885_01000010000 : formula43885.low.high.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000010001 : formula43885.low.high.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001000 : formula43885.low.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.low.low checked43885_01000010000 checked43885_01000010001
private theorem checked43885_01000010010 : formula43885.low.high.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000010011 : formula43885.low.high.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001001 : formula43885.low.high.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.low.high checked43885_01000010010 checked43885_01000010011
private theorem checked43885_010000100 : formula43885.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.low checked43885_0100001000 checked43885_0100001001
private theorem checked43885_01000010100 : formula43885.low.high.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000010101 : formula43885.low.high.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001010 : formula43885.low.high.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.high.low checked43885_01000010100 checked43885_01000010101
private theorem checked43885_01000010110 : formula43885.low.high.low.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000010111 : formula43885.low.high.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001011 : formula43885.low.high.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.high.high checked43885_01000010110 checked43885_01000010111
private theorem checked43885_010000101 : formula43885.low.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low.high checked43885_0100001010 checked43885_0100001011
private theorem checked43885_01000010 : formula43885.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.low checked43885_010000100 checked43885_010000101
private theorem checked43885_01000011000 : formula43885.low.high.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000011001 : formula43885.low.high.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001100 : formula43885.low.high.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.low.low checked43885_01000011000 checked43885_01000011001
private theorem checked43885_01000011010 : formula43885.low.high.low.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000011011 : formula43885.low.high.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001101 : formula43885.low.high.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.low.high checked43885_01000011010 checked43885_01000011011
private theorem checked43885_010000110 : formula43885.low.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.low checked43885_0100001100 checked43885_0100001101
private theorem checked43885_01000011100 : formula43885.low.high.low.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01000011101 : formula43885.low.high.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001110 : formula43885.low.high.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.high.low checked43885_01000011100 checked43885_01000011101
private theorem checked43885_01000011110 : formula43885.low.high.low.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01000011111 : formula43885.low.high.low.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100001111 : formula43885.low.high.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.high.high checked43885_01000011110 checked43885_01000011111
private theorem checked43885_010000111 : formula43885.low.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high.high checked43885_0100001110 checked43885_0100001111
private theorem checked43885_01000011 : formula43885.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high.high checked43885_010000110 checked43885_010000111
private theorem checked43885_0100001 : formula43885.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low.high checked43885_01000010 checked43885_01000011
theorem checked43885_010000 : formula43885.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.low.low checked43885_0100000 checked43885_0100001
