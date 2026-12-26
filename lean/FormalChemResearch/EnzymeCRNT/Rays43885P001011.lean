module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00101100000 : formula43885.low.low.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101100001 : formula43885.low.low.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110000 : formula43885.low.low.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.low.low checked43885_00101100000 checked43885_00101100001
private theorem checked43885_00101100010 : formula43885.low.low.high.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101100011 : formula43885.low.low.high.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110001 : formula43885.low.low.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.low.high checked43885_00101100010 checked43885_00101100011
private theorem checked43885_001011000 : formula43885.low.low.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.low checked43885_0010110000 checked43885_0010110001
private theorem checked43885_00101100100 : formula43885.low.low.high.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101100101 : formula43885.low.low.high.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110010 : formula43885.low.low.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.high.low checked43885_00101100100 checked43885_00101100101
private theorem checked43885_00101100110 : formula43885.low.low.high.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101100111 : formula43885.low.low.high.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110011 : formula43885.low.low.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.high.high checked43885_00101100110 checked43885_00101100111
private theorem checked43885_001011001 : formula43885.low.low.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low.high checked43885_0010110010 checked43885_0010110011
private theorem checked43885_00101100 : formula43885.low.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.low checked43885_001011000 checked43885_001011001
private theorem checked43885_00101101000 : formula43885.low.low.high.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101101001 : formula43885.low.low.high.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110100 : formula43885.low.low.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.low.low checked43885_00101101000 checked43885_00101101001
private theorem checked43885_00101101010 : formula43885.low.low.high.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101101011 : formula43885.low.low.high.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110101 : formula43885.low.low.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.low.high checked43885_00101101010 checked43885_00101101011
private theorem checked43885_001011010 : formula43885.low.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.low checked43885_0010110100 checked43885_0010110101
private theorem checked43885_00101101100 : formula43885.low.low.high.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101101101 : formula43885.low.low.high.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110110 : formula43885.low.low.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.high.low checked43885_00101101100 checked43885_00101101101
private theorem checked43885_00101101110 : formula43885.low.low.high.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101101111 : formula43885.low.low.high.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010110111 : formula43885.low.low.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.high.high checked43885_00101101110 checked43885_00101101111
private theorem checked43885_001011011 : formula43885.low.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high.high checked43885_0010110110 checked43885_0010110111
private theorem checked43885_00101101 : formula43885.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low.high checked43885_001011010 checked43885_001011011
private theorem checked43885_0010110 : formula43885.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.low checked43885_00101100 checked43885_00101101
private theorem checked43885_00101110000 : formula43885.low.low.high.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101110001 : formula43885.low.low.high.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111000 : formula43885.low.low.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.low.low checked43885_00101110000 checked43885_00101110001
private theorem checked43885_00101110010 : formula43885.low.low.high.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101110011 : formula43885.low.low.high.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111001 : formula43885.low.low.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.low.high checked43885_00101110010 checked43885_00101110011
private theorem checked43885_001011100 : formula43885.low.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.low checked43885_0010111000 checked43885_0010111001
private theorem checked43885_00101110100 : formula43885.low.low.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101110101 : formula43885.low.low.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111010 : formula43885.low.low.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.high.low checked43885_00101110100 checked43885_00101110101
private theorem checked43885_00101110110 : formula43885.low.low.high.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101110111 : formula43885.low.low.high.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111011 : formula43885.low.low.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.high.high checked43885_00101110110 checked43885_00101110111
private theorem checked43885_001011101 : formula43885.low.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low.high checked43885_0010111010 checked43885_0010111011
private theorem checked43885_00101110 : formula43885.low.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.low checked43885_001011100 checked43885_001011101
private theorem checked43885_00101111000 : formula43885.low.low.high.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101111001 : formula43885.low.low.high.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111100 : formula43885.low.low.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.low.low checked43885_00101111000 checked43885_00101111001
private theorem checked43885_00101111010 : formula43885.low.low.high.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101111011 : formula43885.low.low.high.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111101 : formula43885.low.low.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.low.high checked43885_00101111010 checked43885_00101111011
private theorem checked43885_001011110 : formula43885.low.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.low checked43885_0010111100 checked43885_0010111101
private theorem checked43885_00101111100 : formula43885.low.low.high.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00101111101 : formula43885.low.low.high.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111110 : formula43885.low.low.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.high.low checked43885_00101111100 checked43885_00101111101
private theorem checked43885_00101111110 : formula43885.low.low.high.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00101111111 : formula43885.low.low.high.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0010111111 : formula43885.low.low.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.high.high checked43885_00101111110 checked43885_00101111111
private theorem checked43885_001011111 : formula43885.low.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high.high checked43885_0010111110 checked43885_0010111111
private theorem checked43885_00101111 : formula43885.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high.high checked43885_001011110 checked43885_001011111
private theorem checked43885_0010111 : formula43885.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high.high checked43885_00101110 checked43885_00101111
theorem checked43885_001011 : formula43885.low.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.high.low.high.high checked43885_0010110 checked43885_0010111
