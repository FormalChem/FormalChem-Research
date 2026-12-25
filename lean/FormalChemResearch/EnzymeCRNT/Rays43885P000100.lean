module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00010000000 : formula43885.low.low.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010000001 : formula43885.low.low.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000000 : formula43885.low.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.low.low checked43885_00010000000 checked43885_00010000001
private theorem checked43885_00010000010 : formula43885.low.low.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010000011 : formula43885.low.low.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000001 : formula43885.low.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.low.high checked43885_00010000010 checked43885_00010000011
private theorem checked43885_000100000 : formula43885.low.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.low checked43885_0001000000 checked43885_0001000001
private theorem checked43885_00010000100 : formula43885.low.low.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010000101 : formula43885.low.low.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000010 : formula43885.low.low.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.high.low checked43885_00010000100 checked43885_00010000101
private theorem checked43885_00010000110 : formula43885.low.low.low.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010000111 : formula43885.low.low.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000011 : formula43885.low.low.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.high.high checked43885_00010000110 checked43885_00010000111
private theorem checked43885_000100001 : formula43885.low.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low.high checked43885_0001000010 checked43885_0001000011
private theorem checked43885_00010000 : formula43885.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.low checked43885_000100000 checked43885_000100001
private theorem checked43885_00010001000 : formula43885.low.low.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010001001 : formula43885.low.low.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000100 : formula43885.low.low.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.low.low checked43885_00010001000 checked43885_00010001001
private theorem checked43885_00010001010 : formula43885.low.low.low.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010001011 : formula43885.low.low.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000101 : formula43885.low.low.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.low.high checked43885_00010001010 checked43885_00010001011
private theorem checked43885_000100010 : formula43885.low.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.low checked43885_0001000100 checked43885_0001000101
private theorem checked43885_00010001100 : formula43885.low.low.low.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010001101 : formula43885.low.low.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000110 : formula43885.low.low.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.high.low checked43885_00010001100 checked43885_00010001101
private theorem checked43885_00010001110 : formula43885.low.low.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010001111 : formula43885.low.low.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001000111 : formula43885.low.low.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.high.high checked43885_00010001110 checked43885_00010001111
private theorem checked43885_000100011 : formula43885.low.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high.high checked43885_0001000110 checked43885_0001000111
private theorem checked43885_00010001 : formula43885.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low.high checked43885_000100010 checked43885_000100011
private theorem checked43885_0001000 : formula43885.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.low checked43885_00010000 checked43885_00010001
private theorem checked43885_00010010000 : formula43885.low.low.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010010001 : formula43885.low.low.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001000 : formula43885.low.low.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.low.low checked43885_00010010000 checked43885_00010010001
private theorem checked43885_00010010010 : formula43885.low.low.low.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010010011 : formula43885.low.low.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001001 : formula43885.low.low.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.low.high checked43885_00010010010 checked43885_00010010011
private theorem checked43885_000100100 : formula43885.low.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.low checked43885_0001001000 checked43885_0001001001
private theorem checked43885_00010010100 : formula43885.low.low.low.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010010101 : formula43885.low.low.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001010 : formula43885.low.low.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.high.low checked43885_00010010100 checked43885_00010010101
private theorem checked43885_00010010110 : formula43885.low.low.low.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010010111 : formula43885.low.low.low.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001011 : formula43885.low.low.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.high.high checked43885_00010010110 checked43885_00010010111
private theorem checked43885_000100101 : formula43885.low.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low.high checked43885_0001001010 checked43885_0001001011
private theorem checked43885_00010010 : formula43885.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.low checked43885_000100100 checked43885_000100101
private theorem checked43885_00010011000 : formula43885.low.low.low.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010011001 : formula43885.low.low.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001100 : formula43885.low.low.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.low.low checked43885_00010011000 checked43885_00010011001
private theorem checked43885_00010011010 : formula43885.low.low.low.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010011011 : formula43885.low.low.low.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001101 : formula43885.low.low.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.low.high checked43885_00010011010 checked43885_00010011011
private theorem checked43885_000100110 : formula43885.low.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.low checked43885_0001001100 checked43885_0001001101
private theorem checked43885_00010011100 : formula43885.low.low.low.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010011101 : formula43885.low.low.low.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001110 : formula43885.low.low.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.high.low checked43885_00010011100 checked43885_00010011101
private theorem checked43885_00010011110 : formula43885.low.low.low.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010011111 : formula43885.low.low.low.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001001111 : formula43885.low.low.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.high.high checked43885_00010011110 checked43885_00010011111
private theorem checked43885_000100111 : formula43885.low.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high.high checked43885_0001001110 checked43885_0001001111
private theorem checked43885_00010011 : formula43885.low.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high.high checked43885_000100110 checked43885_000100111
private theorem checked43885_0001001 : formula43885.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low.high checked43885_00010010 checked43885_00010011
theorem checked43885_000100 : formula43885.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.low checked43885_0001000 checked43885_0001001
