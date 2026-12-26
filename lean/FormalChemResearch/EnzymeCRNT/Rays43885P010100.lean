module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01010000000 : formula43885.low.high.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010000001 : formula43885.low.high.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000000 : formula43885.low.high.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.low.low checked43885_01010000000 checked43885_01010000001
private theorem checked43885_01010000010 : formula43885.low.high.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010000011 : formula43885.low.high.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000001 : formula43885.low.high.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.low.high checked43885_01010000010 checked43885_01010000011
private theorem checked43885_010100000 : formula43885.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.low checked43885_0101000000 checked43885_0101000001
private theorem checked43885_01010000100 : formula43885.low.high.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010000101 : formula43885.low.high.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000010 : formula43885.low.high.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.high.low checked43885_01010000100 checked43885_01010000101
private theorem checked43885_01010000110 : formula43885.low.high.low.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010000111 : formula43885.low.high.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000011 : formula43885.low.high.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.high.high checked43885_01010000110 checked43885_01010000111
private theorem checked43885_010100001 : formula43885.low.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low.high checked43885_0101000010 checked43885_0101000011
private theorem checked43885_01010000 : formula43885.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.low checked43885_010100000 checked43885_010100001
private theorem checked43885_01010001000 : formula43885.low.high.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010001001 : formula43885.low.high.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000100 : formula43885.low.high.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.low.low checked43885_01010001000 checked43885_01010001001
private theorem checked43885_01010001010 : formula43885.low.high.low.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010001011 : formula43885.low.high.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000101 : formula43885.low.high.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.low.high checked43885_01010001010 checked43885_01010001011
private theorem checked43885_010100010 : formula43885.low.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.low checked43885_0101000100 checked43885_0101000101
private theorem checked43885_01010001100 : formula43885.low.high.low.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010001101 : formula43885.low.high.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000110 : formula43885.low.high.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.high.low checked43885_01010001100 checked43885_01010001101
private theorem checked43885_01010001110 : formula43885.low.high.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010001111 : formula43885.low.high.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101000111 : formula43885.low.high.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.high.high checked43885_01010001110 checked43885_01010001111
private theorem checked43885_010100011 : formula43885.low.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high.high checked43885_0101000110 checked43885_0101000111
private theorem checked43885_01010001 : formula43885.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low.high checked43885_010100010 checked43885_010100011
private theorem checked43885_0101000 : formula43885.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.low checked43885_01010000 checked43885_01010001
private theorem checked43885_01010010000 : formula43885.low.high.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010010001 : formula43885.low.high.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001000 : formula43885.low.high.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.low.low checked43885_01010010000 checked43885_01010010001
private theorem checked43885_01010010010 : formula43885.low.high.low.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010010011 : formula43885.low.high.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001001 : formula43885.low.high.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.low.high checked43885_01010010010 checked43885_01010010011
private theorem checked43885_010100100 : formula43885.low.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.low checked43885_0101001000 checked43885_0101001001
private theorem checked43885_01010010100 : formula43885.low.high.low.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010010101 : formula43885.low.high.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001010 : formula43885.low.high.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.high.low checked43885_01010010100 checked43885_01010010101
private theorem checked43885_01010010110 : formula43885.low.high.low.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010010111 : formula43885.low.high.low.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001011 : formula43885.low.high.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.high.high checked43885_01010010110 checked43885_01010010111
private theorem checked43885_010100101 : formula43885.low.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low.high checked43885_0101001010 checked43885_0101001011
private theorem checked43885_01010010 : formula43885.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.low checked43885_010100100 checked43885_010100101
private theorem checked43885_01010011000 : formula43885.low.high.low.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010011001 : formula43885.low.high.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001100 : formula43885.low.high.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.low.low checked43885_01010011000 checked43885_01010011001
private theorem checked43885_01010011010 : formula43885.low.high.low.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010011011 : formula43885.low.high.low.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001101 : formula43885.low.high.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.low.high checked43885_01010011010 checked43885_01010011011
private theorem checked43885_010100110 : formula43885.low.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.low checked43885_0101001100 checked43885_0101001101
private theorem checked43885_01010011100 : formula43885.low.high.low.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01010011101 : formula43885.low.high.low.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001110 : formula43885.low.high.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.high.low checked43885_01010011100 checked43885_01010011101
private theorem checked43885_01010011110 : formula43885.low.high.low.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01010011111 : formula43885.low.high.low.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101001111 : formula43885.low.high.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.high.high checked43885_01010011110 checked43885_01010011111
private theorem checked43885_010100111 : formula43885.low.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high.high checked43885_0101001110 checked43885_0101001111
private theorem checked43885_01010011 : formula43885.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high.high checked43885_010100110 checked43885_010100111
private theorem checked43885_0101001 : formula43885.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low.high checked43885_01010010 checked43885_01010011
theorem checked43885_010100 : formula43885.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.low.low checked43885_0101000 checked43885_0101001
