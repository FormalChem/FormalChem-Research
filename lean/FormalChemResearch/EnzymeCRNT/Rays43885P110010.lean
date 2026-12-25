module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_11001000000 : formula43885.high.high.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001000001 : formula43885.high.high.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100000 : formula43885.high.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.low.low checked43885_11001000000 checked43885_11001000001
private theorem checked43885_11001000010 : formula43885.high.high.low.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001000011 : formula43885.high.high.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100001 : formula43885.high.high.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.low.high checked43885_11001000010 checked43885_11001000011
private theorem checked43885_110010000 : formula43885.high.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.low checked43885_1100100000 checked43885_1100100001
private theorem checked43885_11001000100 : formula43885.high.high.low.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001000101 : formula43885.high.high.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100010 : formula43885.high.high.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.high.low checked43885_11001000100 checked43885_11001000101
private theorem checked43885_11001000110 : formula43885.high.high.low.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001000111 : formula43885.high.high.low.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100011 : formula43885.high.high.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.high.high checked43885_11001000110 checked43885_11001000111
private theorem checked43885_110010001 : formula43885.high.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low.high checked43885_1100100010 checked43885_1100100011
private theorem checked43885_11001000 : formula43885.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.low checked43885_110010000 checked43885_110010001
private theorem checked43885_11001001000 : formula43885.high.high.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001001001 : formula43885.high.high.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100100 : formula43885.high.high.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.low.low checked43885_11001001000 checked43885_11001001001
private theorem checked43885_11001001010 : formula43885.high.high.low.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001001011 : formula43885.high.high.low.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100101 : formula43885.high.high.low.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.low.high checked43885_11001001010 checked43885_11001001011
private theorem checked43885_110010010 : formula43885.high.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.low checked43885_1100100100 checked43885_1100100101
private theorem checked43885_11001001100 : formula43885.high.high.low.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001001101 : formula43885.high.high.low.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100110 : formula43885.high.high.low.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.high.low checked43885_11001001100 checked43885_11001001101
private theorem checked43885_11001001110 : formula43885.high.high.low.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001001111 : formula43885.high.high.low.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100100111 : formula43885.high.high.low.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.high.high checked43885_11001001110 checked43885_11001001111
private theorem checked43885_110010011 : formula43885.high.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high.high checked43885_1100100110 checked43885_1100100111
private theorem checked43885_11001001 : formula43885.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low.high checked43885_110010010 checked43885_110010011
private theorem checked43885_1100100 : formula43885.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.low checked43885_11001000 checked43885_11001001
private theorem checked43885_11001010000 : formula43885.high.high.low.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001010001 : formula43885.high.high.low.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101000 : formula43885.high.high.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.low.low checked43885_11001010000 checked43885_11001010001
private theorem checked43885_11001010010 : formula43885.high.high.low.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001010011 : formula43885.high.high.low.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101001 : formula43885.high.high.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.low.high checked43885_11001010010 checked43885_11001010011
private theorem checked43885_110010100 : formula43885.high.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.low checked43885_1100101000 checked43885_1100101001
private theorem checked43885_11001010100 : formula43885.high.high.low.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001010101 : formula43885.high.high.low.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101010 : formula43885.high.high.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.high.low checked43885_11001010100 checked43885_11001010101
private theorem checked43885_11001010110 : formula43885.high.high.low.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001010111 : formula43885.high.high.low.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101011 : formula43885.high.high.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.high.high checked43885_11001010110 checked43885_11001010111
private theorem checked43885_110010101 : formula43885.high.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low.high checked43885_1100101010 checked43885_1100101011
private theorem checked43885_11001010 : formula43885.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.low checked43885_110010100 checked43885_110010101
private theorem checked43885_11001011000 : formula43885.high.high.low.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001011001 : formula43885.high.high.low.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101100 : formula43885.high.high.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.low.low checked43885_11001011000 checked43885_11001011001
private theorem checked43885_11001011010 : formula43885.high.high.low.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001011011 : formula43885.high.high.low.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101101 : formula43885.high.high.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.low.high checked43885_11001011010 checked43885_11001011011
private theorem checked43885_110010110 : formula43885.high.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.low checked43885_1100101100 checked43885_1100101101
private theorem checked43885_11001011100 : formula43885.high.high.low.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_11001011101 : formula43885.high.high.low.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101110 : formula43885.high.high.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.high.low checked43885_11001011100 checked43885_11001011101
private theorem checked43885_11001011110 : formula43885.high.high.low.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_11001011111 : formula43885.high.high.low.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1100101111 : formula43885.high.high.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.high.high checked43885_11001011110 checked43885_11001011111
private theorem checked43885_110010111 : formula43885.high.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high.high checked43885_1100101110 checked43885_1100101111
private theorem checked43885_11001011 : formula43885.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high.high checked43885_110010110 checked43885_110010111
private theorem checked43885_1100101 : formula43885.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low.high checked43885_11001010 checked43885_11001011
theorem checked43885_110010 : formula43885.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.high.low.low.high.low checked43885_1100100 checked43885_1100101
