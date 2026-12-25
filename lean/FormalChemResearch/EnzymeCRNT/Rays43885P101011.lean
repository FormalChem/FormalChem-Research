module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10101100000 : formula43885.high.low.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101100001 : formula43885.high.low.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110000 : formula43885.high.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.low.low checked43885_10101100000 checked43885_10101100001
private theorem checked43885_10101100010 : formula43885.high.low.high.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101100011 : formula43885.high.low.high.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110001 : formula43885.high.low.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.low.high checked43885_10101100010 checked43885_10101100011
private theorem checked43885_101011000 : formula43885.high.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.low checked43885_1010110000 checked43885_1010110001
private theorem checked43885_10101100100 : formula43885.high.low.high.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101100101 : formula43885.high.low.high.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110010 : formula43885.high.low.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.high.low checked43885_10101100100 checked43885_10101100101
private theorem checked43885_10101100110 : formula43885.high.low.high.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101100111 : formula43885.high.low.high.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110011 : formula43885.high.low.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.high.high checked43885_10101100110 checked43885_10101100111
private theorem checked43885_101011001 : formula43885.high.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low.high checked43885_1010110010 checked43885_1010110011
private theorem checked43885_10101100 : formula43885.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.low checked43885_101011000 checked43885_101011001
private theorem checked43885_10101101000 : formula43885.high.low.high.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101101001 : formula43885.high.low.high.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110100 : formula43885.high.low.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.low.low checked43885_10101101000 checked43885_10101101001
private theorem checked43885_10101101010 : formula43885.high.low.high.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101101011 : formula43885.high.low.high.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110101 : formula43885.high.low.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.low.high checked43885_10101101010 checked43885_10101101011
private theorem checked43885_101011010 : formula43885.high.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.low checked43885_1010110100 checked43885_1010110101
private theorem checked43885_10101101100 : formula43885.high.low.high.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101101101 : formula43885.high.low.high.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110110 : formula43885.high.low.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.high.low checked43885_10101101100 checked43885_10101101101
private theorem checked43885_10101101110 : formula43885.high.low.high.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101101111 : formula43885.high.low.high.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010110111 : formula43885.high.low.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.high.high checked43885_10101101110 checked43885_10101101111
private theorem checked43885_101011011 : formula43885.high.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high.high checked43885_1010110110 checked43885_1010110111
private theorem checked43885_10101101 : formula43885.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low.high checked43885_101011010 checked43885_101011011
private theorem checked43885_1010110 : formula43885.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.low checked43885_10101100 checked43885_10101101
private theorem checked43885_10101110000 : formula43885.high.low.high.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101110001 : formula43885.high.low.high.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111000 : formula43885.high.low.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.low.low checked43885_10101110000 checked43885_10101110001
private theorem checked43885_10101110010 : formula43885.high.low.high.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101110011 : formula43885.high.low.high.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111001 : formula43885.high.low.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.low.high checked43885_10101110010 checked43885_10101110011
private theorem checked43885_101011100 : formula43885.high.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.low checked43885_1010111000 checked43885_1010111001
private theorem checked43885_10101110100 : formula43885.high.low.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101110101 : formula43885.high.low.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111010 : formula43885.high.low.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.high.low checked43885_10101110100 checked43885_10101110101
private theorem checked43885_10101110110 : formula43885.high.low.high.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101110111 : formula43885.high.low.high.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111011 : formula43885.high.low.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.high.high checked43885_10101110110 checked43885_10101110111
private theorem checked43885_101011101 : formula43885.high.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low.high checked43885_1010111010 checked43885_1010111011
private theorem checked43885_10101110 : formula43885.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.low checked43885_101011100 checked43885_101011101
private theorem checked43885_10101111000 : formula43885.high.low.high.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101111001 : formula43885.high.low.high.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111100 : formula43885.high.low.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.low.low checked43885_10101111000 checked43885_10101111001
private theorem checked43885_10101111010 : formula43885.high.low.high.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101111011 : formula43885.high.low.high.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111101 : formula43885.high.low.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.low.high checked43885_10101111010 checked43885_10101111011
private theorem checked43885_101011110 : formula43885.high.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.low checked43885_1010111100 checked43885_1010111101
private theorem checked43885_10101111100 : formula43885.high.low.high.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10101111101 : formula43885.high.low.high.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111110 : formula43885.high.low.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.high.low checked43885_10101111100 checked43885_10101111101
private theorem checked43885_10101111110 : formula43885.high.low.high.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10101111111 : formula43885.high.low.high.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1010111111 : formula43885.high.low.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.high.high checked43885_10101111110 checked43885_10101111111
private theorem checked43885_101011111 : formula43885.high.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high.high checked43885_1010111110 checked43885_1010111111
private theorem checked43885_10101111 : formula43885.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high.high checked43885_101011110 checked43885_101011111
private theorem checked43885_1010111 : formula43885.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high.high checked43885_10101110 checked43885_10101111
theorem checked43885_101011 : formula43885.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.low.high.high checked43885_1010110 checked43885_1010111
