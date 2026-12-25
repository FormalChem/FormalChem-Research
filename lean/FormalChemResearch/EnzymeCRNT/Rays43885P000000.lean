module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00000000000 : formula43885.low.low.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000000001 : formula43885.low.low.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000000 : formula43885.low.low.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.low.low checked43885_00000000000 checked43885_00000000001
private theorem checked43885_00000000010 : formula43885.low.low.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000000011 : formula43885.low.low.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000001 : formula43885.low.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.low.high checked43885_00000000010 checked43885_00000000011
private theorem checked43885_000000000 : formula43885.low.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.low checked43885_0000000000 checked43885_0000000001
private theorem checked43885_00000000100 : formula43885.low.low.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000000101 : formula43885.low.low.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000010 : formula43885.low.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.high.low checked43885_00000000100 checked43885_00000000101
private theorem checked43885_00000000110 : formula43885.low.low.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000000111 : formula43885.low.low.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000011 : formula43885.low.low.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.high.high checked43885_00000000110 checked43885_00000000111
private theorem checked43885_000000001 : formula43885.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low.high checked43885_0000000010 checked43885_0000000011
private theorem checked43885_00000000 : formula43885.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.low checked43885_000000000 checked43885_000000001
private theorem checked43885_00000001000 : formula43885.low.low.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000001001 : formula43885.low.low.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000100 : formula43885.low.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.low.low checked43885_00000001000 checked43885_00000001001
private theorem checked43885_00000001010 : formula43885.low.low.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000001011 : formula43885.low.low.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000101 : formula43885.low.low.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.low.high checked43885_00000001010 checked43885_00000001011
private theorem checked43885_000000010 : formula43885.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.low checked43885_0000000100 checked43885_0000000101
private theorem checked43885_00000001100 : formula43885.low.low.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000001101 : formula43885.low.low.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000110 : formula43885.low.low.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.high.low checked43885_00000001100 checked43885_00000001101
private theorem checked43885_00000001110 : formula43885.low.low.low.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000001111 : formula43885.low.low.low.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000000111 : formula43885.low.low.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.high.high checked43885_00000001110 checked43885_00000001111
private theorem checked43885_000000011 : formula43885.low.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high.high checked43885_0000000110 checked43885_0000000111
private theorem checked43885_00000001 : formula43885.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low.high checked43885_000000010 checked43885_000000011
private theorem checked43885_0000000 : formula43885.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.low checked43885_00000000 checked43885_00000001
private theorem checked43885_00000010000 : formula43885.low.low.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000010001 : formula43885.low.low.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001000 : formula43885.low.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.low.low checked43885_00000010000 checked43885_00000010001
private theorem checked43885_00000010010 : formula43885.low.low.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000010011 : formula43885.low.low.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001001 : formula43885.low.low.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.low.high checked43885_00000010010 checked43885_00000010011
private theorem checked43885_000000100 : formula43885.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.low checked43885_0000001000 checked43885_0000001001
private theorem checked43885_00000010100 : formula43885.low.low.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000010101 : formula43885.low.low.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001010 : formula43885.low.low.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.high.low checked43885_00000010100 checked43885_00000010101
private theorem checked43885_00000010110 : formula43885.low.low.low.low.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000010111 : formula43885.low.low.low.low.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001011 : formula43885.low.low.low.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.high.high checked43885_00000010110 checked43885_00000010111
private theorem checked43885_000000101 : formula43885.low.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low.high checked43885_0000001010 checked43885_0000001011
private theorem checked43885_00000010 : formula43885.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.low checked43885_000000100 checked43885_000000101
private theorem checked43885_00000011000 : formula43885.low.low.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000011001 : formula43885.low.low.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001100 : formula43885.low.low.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.low.low checked43885_00000011000 checked43885_00000011001
private theorem checked43885_00000011010 : formula43885.low.low.low.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000011011 : formula43885.low.low.low.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001101 : formula43885.low.low.low.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.low.high checked43885_00000011010 checked43885_00000011011
private theorem checked43885_000000110 : formula43885.low.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.low checked43885_0000001100 checked43885_0000001101
private theorem checked43885_00000011100 : formula43885.low.low.low.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00000011101 : formula43885.low.low.low.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001110 : formula43885.low.low.low.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.high.low checked43885_00000011100 checked43885_00000011101
private theorem checked43885_00000011110 : formula43885.low.low.low.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00000011111 : formula43885.low.low.low.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0000001111 : formula43885.low.low.low.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.high.high checked43885_00000011110 checked43885_00000011111
private theorem checked43885_000000111 : formula43885.low.low.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high.high checked43885_0000001110 checked43885_0000001111
private theorem checked43885_00000011 : formula43885.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high.high checked43885_000000110 checked43885_000000111
private theorem checked43885_0000001 : formula43885.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low.high checked43885_00000010 checked43885_00000011
theorem checked43885_000000 : formula43885.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.low.low.low checked43885_0000000 checked43885_0000001
