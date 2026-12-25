module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11010000000 : formula43885.high.high.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010000001 : formula43885.high.high.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000000 : formula43885.high.high.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.low.low checked43885_11010000000 checked43885_11010000001
private theorem checked43885_11010000010 : formula43885.high.high.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010000011 : formula43885.high.high.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000001 : formula43885.high.high.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.low.high checked43885_11010000010 checked43885_11010000011
private theorem checked43885_110100000 : formula43885.high.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.low checked43885_1101000000 checked43885_1101000001
private theorem checked43885_11010000100 : formula43885.high.high.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010000101 : formula43885.high.high.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000010 : formula43885.high.high.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.high.low checked43885_11010000100 checked43885_11010000101
private theorem checked43885_11010000110 : formula43885.high.high.low.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010000111 : formula43885.high.high.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000011 : formula43885.high.high.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.high.high checked43885_11010000110 checked43885_11010000111
private theorem checked43885_110100001 : formula43885.high.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low.high checked43885_1101000010 checked43885_1101000011
private theorem checked43885_11010000 : formula43885.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.low checked43885_110100000 checked43885_110100001
private theorem checked43885_11010001000 : formula43885.high.high.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010001001 : formula43885.high.high.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000100 : formula43885.high.high.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.low.low checked43885_11010001000 checked43885_11010001001
private theorem checked43885_11010001010 : formula43885.high.high.low.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010001011 : formula43885.high.high.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000101 : formula43885.high.high.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.low.high checked43885_11010001010 checked43885_11010001011
private theorem checked43885_110100010 : formula43885.high.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.low checked43885_1101000100 checked43885_1101000101
private theorem checked43885_11010001100 : formula43885.high.high.low.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010001101 : formula43885.high.high.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000110 : formula43885.high.high.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.high.low checked43885_11010001100 checked43885_11010001101
private theorem checked43885_11010001110 : formula43885.high.high.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010001111 : formula43885.high.high.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101000111 : formula43885.high.high.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.high.high checked43885_11010001110 checked43885_11010001111
private theorem checked43885_110100011 : formula43885.high.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high.high checked43885_1101000110 checked43885_1101000111
private theorem checked43885_11010001 : formula43885.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low.high checked43885_110100010 checked43885_110100011
private theorem checked43885_1101000 : formula43885.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.low checked43885_11010000 checked43885_11010001
private theorem checked43885_11010010000 : formula43885.high.high.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010010001 : formula43885.high.high.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001000 : formula43885.high.high.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.low.low checked43885_11010010000 checked43885_11010010001
private theorem checked43885_11010010010 : formula43885.high.high.low.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010010011 : formula43885.high.high.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001001 : formula43885.high.high.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.low.high checked43885_11010010010 checked43885_11010010011
private theorem checked43885_110100100 : formula43885.high.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.low checked43885_1101001000 checked43885_1101001001
private theorem checked43885_11010010100 : formula43885.high.high.low.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010010101 : formula43885.high.high.low.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001010 : formula43885.high.high.low.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.high.low checked43885_11010010100 checked43885_11010010101
private theorem checked43885_11010010110 : formula43885.high.high.low.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010010111 : formula43885.high.high.low.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001011 : formula43885.high.high.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.high.high checked43885_11010010110 checked43885_11010010111
private theorem checked43885_110100101 : formula43885.high.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low.high checked43885_1101001010 checked43885_1101001011
private theorem checked43885_11010010 : formula43885.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.low checked43885_110100100 checked43885_110100101
private theorem checked43885_11010011000 : formula43885.high.high.low.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010011001 : formula43885.high.high.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001100 : formula43885.high.high.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.low.low checked43885_11010011000 checked43885_11010011001
private theorem checked43885_11010011010 : formula43885.high.high.low.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010011011 : formula43885.high.high.low.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001101 : formula43885.high.high.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.low.high checked43885_11010011010 checked43885_11010011011
private theorem checked43885_110100110 : formula43885.high.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.low checked43885_1101001100 checked43885_1101001101
private theorem checked43885_11010011100 : formula43885.high.high.low.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11010011101 : formula43885.high.high.low.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001110 : formula43885.high.high.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.high.low checked43885_11010011100 checked43885_11010011101
private theorem checked43885_11010011110 : formula43885.high.high.low.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11010011111 : formula43885.high.high.low.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1101001111 : formula43885.high.high.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.high.high checked43885_11010011110 checked43885_11010011111
private theorem checked43885_110100111 : formula43885.high.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high.high checked43885_1101001110 checked43885_1101001111
private theorem checked43885_11010011 : formula43885.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high.high checked43885_110100110 checked43885_110100111
private theorem checked43885_1101001 : formula43885.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low.high checked43885_11010010 checked43885_11010011
theorem checked43885_110100 : formula43885.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.high.low.low checked43885_1101000 checked43885_1101001
