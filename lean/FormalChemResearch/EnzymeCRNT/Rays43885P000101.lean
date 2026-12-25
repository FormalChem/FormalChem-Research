module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00010100000 : formula43885.low.low.low.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010100001 : formula43885.low.low.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010000 : formula43885.low.low.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.low.low checked43885_00010100000 checked43885_00010100001
private theorem checked43885_00010100010 : formula43885.low.low.low.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010100011 : formula43885.low.low.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010001 : formula43885.low.low.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.low.high checked43885_00010100010 checked43885_00010100011
private theorem checked43885_000101000 : formula43885.low.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.low checked43885_0001010000 checked43885_0001010001
private theorem checked43885_00010100100 : formula43885.low.low.low.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010100101 : formula43885.low.low.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010010 : formula43885.low.low.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.high.low checked43885_00010100100 checked43885_00010100101
private theorem checked43885_00010100110 : formula43885.low.low.low.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010100111 : formula43885.low.low.low.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010011 : formula43885.low.low.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.high.high checked43885_00010100110 checked43885_00010100111
private theorem checked43885_000101001 : formula43885.low.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low.high checked43885_0001010010 checked43885_0001010011
private theorem checked43885_00010100 : formula43885.low.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.low checked43885_000101000 checked43885_000101001
private theorem checked43885_00010101000 : formula43885.low.low.low.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010101001 : formula43885.low.low.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010100 : formula43885.low.low.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.low.low checked43885_00010101000 checked43885_00010101001
private theorem checked43885_00010101010 : formula43885.low.low.low.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010101011 : formula43885.low.low.low.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010101 : formula43885.low.low.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.low.high checked43885_00010101010 checked43885_00010101011
private theorem checked43885_000101010 : formula43885.low.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.low checked43885_0001010100 checked43885_0001010101
private theorem checked43885_00010101100 : formula43885.low.low.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010101101 : formula43885.low.low.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010110 : formula43885.low.low.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.high.low checked43885_00010101100 checked43885_00010101101
private theorem checked43885_00010101110 : formula43885.low.low.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010101111 : formula43885.low.low.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001010111 : formula43885.low.low.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.high.high checked43885_00010101110 checked43885_00010101111
private theorem checked43885_000101011 : formula43885.low.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high.high checked43885_0001010110 checked43885_0001010111
private theorem checked43885_00010101 : formula43885.low.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low.high checked43885_000101010 checked43885_000101011
private theorem checked43885_0001010 : formula43885.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.low checked43885_00010100 checked43885_00010101
private theorem checked43885_00010110000 : formula43885.low.low.low.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010110001 : formula43885.low.low.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011000 : formula43885.low.low.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.low.low checked43885_00010110000 checked43885_00010110001
private theorem checked43885_00010110010 : formula43885.low.low.low.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010110011 : formula43885.low.low.low.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011001 : formula43885.low.low.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.low.high checked43885_00010110010 checked43885_00010110011
private theorem checked43885_000101100 : formula43885.low.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.low checked43885_0001011000 checked43885_0001011001
private theorem checked43885_00010110100 : formula43885.low.low.low.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010110101 : formula43885.low.low.low.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011010 : formula43885.low.low.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.high.low checked43885_00010110100 checked43885_00010110101
private theorem checked43885_00010110110 : formula43885.low.low.low.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010110111 : formula43885.low.low.low.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011011 : formula43885.low.low.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.high.high checked43885_00010110110 checked43885_00010110111
private theorem checked43885_000101101 : formula43885.low.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low.high checked43885_0001011010 checked43885_0001011011
private theorem checked43885_00010110 : formula43885.low.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.low checked43885_000101100 checked43885_000101101
private theorem checked43885_00010111000 : formula43885.low.low.low.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010111001 : formula43885.low.low.low.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011100 : formula43885.low.low.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.low.low checked43885_00010111000 checked43885_00010111001
private theorem checked43885_00010111010 : formula43885.low.low.low.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010111011 : formula43885.low.low.low.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011101 : formula43885.low.low.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.low.high checked43885_00010111010 checked43885_00010111011
private theorem checked43885_000101110 : formula43885.low.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.low checked43885_0001011100 checked43885_0001011101
private theorem checked43885_00010111100 : formula43885.low.low.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00010111101 : formula43885.low.low.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011110 : formula43885.low.low.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.high.low checked43885_00010111100 checked43885_00010111101
private theorem checked43885_00010111110 : formula43885.low.low.low.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00010111111 : formula43885.low.low.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001011111 : formula43885.low.low.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.high.high checked43885_00010111110 checked43885_00010111111
private theorem checked43885_000101111 : formula43885.low.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high.high checked43885_0001011110 checked43885_0001011111
private theorem checked43885_00010111 : formula43885.low.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high.high checked43885_000101110 checked43885_000101111
private theorem checked43885_0001011 : formula43885.low.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high.high checked43885_00010110 checked43885_00010111
theorem checked43885_000101 : formula43885.low.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.low.high checked43885_0001010 checked43885_0001011
