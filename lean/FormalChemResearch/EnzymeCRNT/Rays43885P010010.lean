module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01001000000 : formula43885.low.high.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001000001 : formula43885.low.high.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100000 : formula43885.low.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.low.low checked43885_01001000000 checked43885_01001000001
private theorem checked43885_01001000010 : formula43885.low.high.low.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001000011 : formula43885.low.high.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100001 : formula43885.low.high.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.low.high checked43885_01001000010 checked43885_01001000011
private theorem checked43885_010010000 : formula43885.low.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.low checked43885_0100100000 checked43885_0100100001
private theorem checked43885_01001000100 : formula43885.low.high.low.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001000101 : formula43885.low.high.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100010 : formula43885.low.high.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.high.low checked43885_01001000100 checked43885_01001000101
private theorem checked43885_01001000110 : formula43885.low.high.low.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001000111 : formula43885.low.high.low.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100011 : formula43885.low.high.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.high.high checked43885_01001000110 checked43885_01001000111
private theorem checked43885_010010001 : formula43885.low.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low.high checked43885_0100100010 checked43885_0100100011
private theorem checked43885_01001000 : formula43885.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.low checked43885_010010000 checked43885_010010001
private theorem checked43885_01001001000 : formula43885.low.high.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001001001 : formula43885.low.high.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100100 : formula43885.low.high.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.low.low checked43885_01001001000 checked43885_01001001001
private theorem checked43885_01001001010 : formula43885.low.high.low.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001001011 : formula43885.low.high.low.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100101 : formula43885.low.high.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.low.high checked43885_01001001010 checked43885_01001001011
private theorem checked43885_010010010 : formula43885.low.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.low checked43885_0100100100 checked43885_0100100101
private theorem checked43885_01001001100 : formula43885.low.high.low.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001001101 : formula43885.low.high.low.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100110 : formula43885.low.high.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.high.low checked43885_01001001100 checked43885_01001001101
private theorem checked43885_01001001110 : formula43885.low.high.low.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001001111 : formula43885.low.high.low.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100100111 : formula43885.low.high.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.high.high checked43885_01001001110 checked43885_01001001111
private theorem checked43885_010010011 : formula43885.low.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high.high checked43885_0100100110 checked43885_0100100111
private theorem checked43885_01001001 : formula43885.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low.high checked43885_010010010 checked43885_010010011
private theorem checked43885_0100100 : formula43885.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.low checked43885_01001000 checked43885_01001001
private theorem checked43885_01001010000 : formula43885.low.high.low.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001010001 : formula43885.low.high.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101000 : formula43885.low.high.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.low.low checked43885_01001010000 checked43885_01001010001
private theorem checked43885_01001010010 : formula43885.low.high.low.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001010011 : formula43885.low.high.low.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101001 : formula43885.low.high.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.low.high checked43885_01001010010 checked43885_01001010011
private theorem checked43885_010010100 : formula43885.low.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.low checked43885_0100101000 checked43885_0100101001
private theorem checked43885_01001010100 : formula43885.low.high.low.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001010101 : formula43885.low.high.low.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101010 : formula43885.low.high.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.high.low checked43885_01001010100 checked43885_01001010101
private theorem checked43885_01001010110 : formula43885.low.high.low.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001010111 : formula43885.low.high.low.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101011 : formula43885.low.high.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.high.high checked43885_01001010110 checked43885_01001010111
private theorem checked43885_010010101 : formula43885.low.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low.high checked43885_0100101010 checked43885_0100101011
private theorem checked43885_01001010 : formula43885.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.low checked43885_010010100 checked43885_010010101
private theorem checked43885_01001011000 : formula43885.low.high.low.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001011001 : formula43885.low.high.low.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101100 : formula43885.low.high.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.low.low checked43885_01001011000 checked43885_01001011001
private theorem checked43885_01001011010 : formula43885.low.high.low.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001011011 : formula43885.low.high.low.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101101 : formula43885.low.high.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.low.high checked43885_01001011010 checked43885_01001011011
private theorem checked43885_010010110 : formula43885.low.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.low checked43885_0100101100 checked43885_0100101101
private theorem checked43885_01001011100 : formula43885.low.high.low.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01001011101 : formula43885.low.high.low.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101110 : formula43885.low.high.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.high.low checked43885_01001011100 checked43885_01001011101
private theorem checked43885_01001011110 : formula43885.low.high.low.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01001011111 : formula43885.low.high.low.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0100101111 : formula43885.low.high.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.high.high checked43885_01001011110 checked43885_01001011111
private theorem checked43885_010010111 : formula43885.low.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high.high checked43885_0100101110 checked43885_0100101111
private theorem checked43885_01001011 : formula43885.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high.high checked43885_010010110 checked43885_010010111
private theorem checked43885_0100101 : formula43885.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low.high checked43885_01001010 checked43885_01001011
theorem checked43885_010010 : formula43885.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.low.high.low checked43885_0100100 checked43885_0100101
