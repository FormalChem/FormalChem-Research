module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01110100000 : formula43885.low.high.high.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110100001 : formula43885.low.high.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010000 : formula43885.low.high.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.low.low checked43885_01110100000 checked43885_01110100001
private theorem checked43885_01110100010 : formula43885.low.high.high.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110100011 : formula43885.low.high.high.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010001 : formula43885.low.high.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.low.high checked43885_01110100010 checked43885_01110100011
private theorem checked43885_011101000 : formula43885.low.high.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.low checked43885_0111010000 checked43885_0111010001
private theorem checked43885_01110100100 : formula43885.low.high.high.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110100101 : formula43885.low.high.high.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010010 : formula43885.low.high.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.high.low checked43885_01110100100 checked43885_01110100101
private theorem checked43885_01110100110 : formula43885.low.high.high.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110100111 : formula43885.low.high.high.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010011 : formula43885.low.high.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.high.high checked43885_01110100110 checked43885_01110100111
private theorem checked43885_011101001 : formula43885.low.high.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low.high checked43885_0111010010 checked43885_0111010011
private theorem checked43885_01110100 : formula43885.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.low checked43885_011101000 checked43885_011101001
private theorem checked43885_01110101000 : formula43885.low.high.high.high.low.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110101001 : formula43885.low.high.high.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010100 : formula43885.low.high.high.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.low.low checked43885_01110101000 checked43885_01110101001
private theorem checked43885_01110101010 : formula43885.low.high.high.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110101011 : formula43885.low.high.high.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010101 : formula43885.low.high.high.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.low.high checked43885_01110101010 checked43885_01110101011
private theorem checked43885_011101010 : formula43885.low.high.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.low checked43885_0111010100 checked43885_0111010101
private theorem checked43885_01110101100 : formula43885.low.high.high.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110101101 : formula43885.low.high.high.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010110 : formula43885.low.high.high.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.high.low checked43885_01110101100 checked43885_01110101101
private theorem checked43885_01110101110 : formula43885.low.high.high.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110101111 : formula43885.low.high.high.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111010111 : formula43885.low.high.high.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.high.high checked43885_01110101110 checked43885_01110101111
private theorem checked43885_011101011 : formula43885.low.high.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high.high checked43885_0111010110 checked43885_0111010111
private theorem checked43885_01110101 : formula43885.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low.high checked43885_011101010 checked43885_011101011
private theorem checked43885_0111010 : formula43885.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.low checked43885_01110100 checked43885_01110101
private theorem checked43885_01110110000 : formula43885.low.high.high.high.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110110001 : formula43885.low.high.high.high.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011000 : formula43885.low.high.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.low.low checked43885_01110110000 checked43885_01110110001
private theorem checked43885_01110110010 : formula43885.low.high.high.high.low.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110110011 : formula43885.low.high.high.high.low.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011001 : formula43885.low.high.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.low.high checked43885_01110110010 checked43885_01110110011
private theorem checked43885_011101100 : formula43885.low.high.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.low checked43885_0111011000 checked43885_0111011001
private theorem checked43885_01110110100 : formula43885.low.high.high.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110110101 : formula43885.low.high.high.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011010 : formula43885.low.high.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.high.low checked43885_01110110100 checked43885_01110110101
private theorem checked43885_01110110110 : formula43885.low.high.high.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110110111 : formula43885.low.high.high.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011011 : formula43885.low.high.high.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.high.high checked43885_01110110110 checked43885_01110110111
private theorem checked43885_011101101 : formula43885.low.high.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low.high checked43885_0111011010 checked43885_0111011011
private theorem checked43885_01110110 : formula43885.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.low checked43885_011101100 checked43885_011101101
private theorem checked43885_01110111000 : formula43885.low.high.high.high.low.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110111001 : formula43885.low.high.high.high.low.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011100 : formula43885.low.high.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.low.low checked43885_01110111000 checked43885_01110111001
private theorem checked43885_01110111010 : formula43885.low.high.high.high.low.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110111011 : formula43885.low.high.high.high.low.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011101 : formula43885.low.high.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.low.high checked43885_01110111010 checked43885_01110111011
private theorem checked43885_011101110 : formula43885.low.high.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.low checked43885_0111011100 checked43885_0111011101
private theorem checked43885_01110111100 : formula43885.low.high.high.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01110111101 : formula43885.low.high.high.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011110 : formula43885.low.high.high.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.high.low checked43885_01110111100 checked43885_01110111101
private theorem checked43885_01110111110 : formula43885.low.high.high.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01110111111 : formula43885.low.high.high.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111011111 : formula43885.low.high.high.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.high.high checked43885_01110111110 checked43885_01110111111
private theorem checked43885_011101111 : formula43885.low.high.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high.high checked43885_0111011110 checked43885_0111011111
private theorem checked43885_01110111 : formula43885.low.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high.high checked43885_011101110 checked43885_011101111
private theorem checked43885_0111011 : formula43885.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high.high checked43885_01110110 checked43885_01110111
theorem checked43885_011101 : formula43885.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.low.high checked43885_0111010 checked43885_0111011
