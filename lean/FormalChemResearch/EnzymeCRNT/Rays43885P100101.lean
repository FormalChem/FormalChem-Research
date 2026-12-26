module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10010100000 : formula43885.high.low.low.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010100001 : formula43885.high.low.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010000 : formula43885.high.low.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.low.low checked43885_10010100000 checked43885_10010100001
private theorem checked43885_10010100010 : formula43885.high.low.low.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010100011 : formula43885.high.low.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010001 : formula43885.high.low.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.low.high checked43885_10010100010 checked43885_10010100011
private theorem checked43885_100101000 : formula43885.high.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.low checked43885_1001010000 checked43885_1001010001
private theorem checked43885_10010100100 : formula43885.high.low.low.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010100101 : formula43885.high.low.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010010 : formula43885.high.low.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.high.low checked43885_10010100100 checked43885_10010100101
private theorem checked43885_10010100110 : formula43885.high.low.low.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010100111 : formula43885.high.low.low.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010011 : formula43885.high.low.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.high.high checked43885_10010100110 checked43885_10010100111
private theorem checked43885_100101001 : formula43885.high.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low.high checked43885_1001010010 checked43885_1001010011
private theorem checked43885_10010100 : formula43885.high.low.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.low checked43885_100101000 checked43885_100101001
private theorem checked43885_10010101000 : formula43885.high.low.low.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010101001 : formula43885.high.low.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010100 : formula43885.high.low.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.low.low checked43885_10010101000 checked43885_10010101001
private theorem checked43885_10010101010 : formula43885.high.low.low.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010101011 : formula43885.high.low.low.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010101 : formula43885.high.low.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.low.high checked43885_10010101010 checked43885_10010101011
private theorem checked43885_100101010 : formula43885.high.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.low checked43885_1001010100 checked43885_1001010101
private theorem checked43885_10010101100 : formula43885.high.low.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010101101 : formula43885.high.low.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010110 : formula43885.high.low.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.high.low checked43885_10010101100 checked43885_10010101101
private theorem checked43885_10010101110 : formula43885.high.low.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010101111 : formula43885.high.low.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001010111 : formula43885.high.low.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.high.high checked43885_10010101110 checked43885_10010101111
private theorem checked43885_100101011 : formula43885.high.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high.high checked43885_1001010110 checked43885_1001010111
private theorem checked43885_10010101 : formula43885.high.low.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low.high checked43885_100101010 checked43885_100101011
private theorem checked43885_1001010 : formula43885.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.low checked43885_10010100 checked43885_10010101
private theorem checked43885_10010110000 : formula43885.high.low.low.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010110001 : formula43885.high.low.low.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011000 : formula43885.high.low.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.low.low checked43885_10010110000 checked43885_10010110001
private theorem checked43885_10010110010 : formula43885.high.low.low.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010110011 : formula43885.high.low.low.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011001 : formula43885.high.low.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.low.high checked43885_10010110010 checked43885_10010110011
private theorem checked43885_100101100 : formula43885.high.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.low checked43885_1001011000 checked43885_1001011001
private theorem checked43885_10010110100 : formula43885.high.low.low.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010110101 : formula43885.high.low.low.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011010 : formula43885.high.low.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.high.low checked43885_10010110100 checked43885_10010110101
private theorem checked43885_10010110110 : formula43885.high.low.low.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010110111 : formula43885.high.low.low.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011011 : formula43885.high.low.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.high.high checked43885_10010110110 checked43885_10010110111
private theorem checked43885_100101101 : formula43885.high.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low.high checked43885_1001011010 checked43885_1001011011
private theorem checked43885_10010110 : formula43885.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.low checked43885_100101100 checked43885_100101101
private theorem checked43885_10010111000 : formula43885.high.low.low.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010111001 : formula43885.high.low.low.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011100 : formula43885.high.low.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.low.low checked43885_10010111000 checked43885_10010111001
private theorem checked43885_10010111010 : formula43885.high.low.low.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010111011 : formula43885.high.low.low.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011101 : formula43885.high.low.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.low.high checked43885_10010111010 checked43885_10010111011
private theorem checked43885_100101110 : formula43885.high.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.low checked43885_1001011100 checked43885_1001011101
private theorem checked43885_10010111100 : formula43885.high.low.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10010111101 : formula43885.high.low.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011110 : formula43885.high.low.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.high.low checked43885_10010111100 checked43885_10010111101
private theorem checked43885_10010111110 : formula43885.high.low.low.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10010111111 : formula43885.high.low.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001011111 : formula43885.high.low.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.high.high checked43885_10010111110 checked43885_10010111111
private theorem checked43885_100101111 : formula43885.high.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high.high checked43885_1001011110 checked43885_1001011111
private theorem checked43885_10010111 : formula43885.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high.high checked43885_100101110 checked43885_100101111
private theorem checked43885_1001011 : formula43885.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high.high checked43885_10010110 checked43885_10010111
theorem checked43885_100101 : formula43885.high.low.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.low.high checked43885_1001010 checked43885_1001011
