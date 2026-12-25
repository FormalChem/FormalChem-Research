module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01011100000 : formula43885.low.high.low.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011100001 : formula43885.low.high.low.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110000 : formula43885.low.high.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.low.low checked43885_01011100000 checked43885_01011100001
private theorem checked43885_01011100010 : formula43885.low.high.low.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011100011 : formula43885.low.high.low.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110001 : formula43885.low.high.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.low.high checked43885_01011100010 checked43885_01011100011
private theorem checked43885_010111000 : formula43885.low.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.low checked43885_0101110000 checked43885_0101110001
private theorem checked43885_01011100100 : formula43885.low.high.low.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011100101 : formula43885.low.high.low.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110010 : formula43885.low.high.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.high.low checked43885_01011100100 checked43885_01011100101
private theorem checked43885_01011100110 : formula43885.low.high.low.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011100111 : formula43885.low.high.low.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110011 : formula43885.low.high.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.high.high checked43885_01011100110 checked43885_01011100111
private theorem checked43885_010111001 : formula43885.low.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low.high checked43885_0101110010 checked43885_0101110011
private theorem checked43885_01011100 : formula43885.low.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.low checked43885_010111000 checked43885_010111001
private theorem checked43885_01011101000 : formula43885.low.high.low.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011101001 : formula43885.low.high.low.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110100 : formula43885.low.high.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.low.low checked43885_01011101000 checked43885_01011101001
private theorem checked43885_01011101010 : formula43885.low.high.low.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011101011 : formula43885.low.high.low.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110101 : formula43885.low.high.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.low.high checked43885_01011101010 checked43885_01011101011
private theorem checked43885_010111010 : formula43885.low.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.low checked43885_0101110100 checked43885_0101110101
private theorem checked43885_01011101100 : formula43885.low.high.low.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011101101 : formula43885.low.high.low.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110110 : formula43885.low.high.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.high.low checked43885_01011101100 checked43885_01011101101
private theorem checked43885_01011101110 : formula43885.low.high.low.high.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011101111 : formula43885.low.high.low.high.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101110111 : formula43885.low.high.low.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.high.high checked43885_01011101110 checked43885_01011101111
private theorem checked43885_010111011 : formula43885.low.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high.high checked43885_0101110110 checked43885_0101110111
private theorem checked43885_01011101 : formula43885.low.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low.high checked43885_010111010 checked43885_010111011
private theorem checked43885_0101110 : formula43885.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.low checked43885_01011100 checked43885_01011101
private theorem checked43885_01011110000 : formula43885.low.high.low.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011110001 : formula43885.low.high.low.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111000 : formula43885.low.high.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.low.low checked43885_01011110000 checked43885_01011110001
private theorem checked43885_01011110010 : formula43885.low.high.low.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011110011 : formula43885.low.high.low.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111001 : formula43885.low.high.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.low.high checked43885_01011110010 checked43885_01011110011
private theorem checked43885_010111100 : formula43885.low.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.low checked43885_0101111000 checked43885_0101111001
private theorem checked43885_01011110100 : formula43885.low.high.low.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011110101 : formula43885.low.high.low.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111010 : formula43885.low.high.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.high.low checked43885_01011110100 checked43885_01011110101
private theorem checked43885_01011110110 : formula43885.low.high.low.high.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011110111 : formula43885.low.high.low.high.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111011 : formula43885.low.high.low.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.high.high checked43885_01011110110 checked43885_01011110111
private theorem checked43885_010111101 : formula43885.low.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low.high checked43885_0101111010 checked43885_0101111011
private theorem checked43885_01011110 : formula43885.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.low checked43885_010111100 checked43885_010111101
private theorem checked43885_01011111000 : formula43885.low.high.low.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011111001 : formula43885.low.high.low.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111100 : formula43885.low.high.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.low.low checked43885_01011111000 checked43885_01011111001
private theorem checked43885_01011111010 : formula43885.low.high.low.high.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011111011 : formula43885.low.high.low.high.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111101 : formula43885.low.high.low.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.low.high checked43885_01011111010 checked43885_01011111011
private theorem checked43885_010111110 : formula43885.low.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.low checked43885_0101111100 checked43885_0101111101
private theorem checked43885_01011111100 : formula43885.low.high.low.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01011111101 : formula43885.low.high.low.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111110 : formula43885.low.high.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.high.low checked43885_01011111100 checked43885_01011111101
private theorem checked43885_01011111110 : formula43885.low.high.low.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01011111111 : formula43885.low.high.low.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0101111111 : formula43885.low.high.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.high.high checked43885_01011111110 checked43885_01011111111
private theorem checked43885_010111111 : formula43885.low.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high.high checked43885_0101111110 checked43885_0101111111
private theorem checked43885_01011111 : formula43885.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high.high checked43885_010111110 checked43885_010111111
private theorem checked43885_0101111 : formula43885.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high.high checked43885_01011110 checked43885_01011111
theorem checked43885_010111 : formula43885.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.low.high.high.high checked43885_0101110 checked43885_0101111
