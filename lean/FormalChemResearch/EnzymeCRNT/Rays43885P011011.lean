module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01101100000 : formula43885.low.high.high.low.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101100001 : formula43885.low.high.high.low.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110000 : formula43885.low.high.high.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.low.low checked43885_01101100000 checked43885_01101100001
private theorem checked43885_01101100010 : formula43885.low.high.high.low.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101100011 : formula43885.low.high.high.low.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110001 : formula43885.low.high.high.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.low.high checked43885_01101100010 checked43885_01101100011
private theorem checked43885_011011000 : formula43885.low.high.high.low.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.low checked43885_0110110000 checked43885_0110110001
private theorem checked43885_01101100100 : formula43885.low.high.high.low.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101100101 : formula43885.low.high.high.low.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110010 : formula43885.low.high.high.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.high.low checked43885_01101100100 checked43885_01101100101
private theorem checked43885_01101100110 : formula43885.low.high.high.low.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101100111 : formula43885.low.high.high.low.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110011 : formula43885.low.high.high.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.high.high checked43885_01101100110 checked43885_01101100111
private theorem checked43885_011011001 : formula43885.low.high.high.low.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low.high checked43885_0110110010 checked43885_0110110011
private theorem checked43885_01101100 : formula43885.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.low checked43885_011011000 checked43885_011011001
private theorem checked43885_01101101000 : formula43885.low.high.high.low.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101101001 : formula43885.low.high.high.low.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110100 : formula43885.low.high.high.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.low.low checked43885_01101101000 checked43885_01101101001
private theorem checked43885_01101101010 : formula43885.low.high.high.low.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101101011 : formula43885.low.high.high.low.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110101 : formula43885.low.high.high.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.low.high checked43885_01101101010 checked43885_01101101011
private theorem checked43885_011011010 : formula43885.low.high.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.low checked43885_0110110100 checked43885_0110110101
private theorem checked43885_01101101100 : formula43885.low.high.high.low.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101101101 : formula43885.low.high.high.low.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110110 : formula43885.low.high.high.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.high.low checked43885_01101101100 checked43885_01101101101
private theorem checked43885_01101101110 : formula43885.low.high.high.low.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101101111 : formula43885.low.high.high.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110110111 : formula43885.low.high.high.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.high.high checked43885_01101101110 checked43885_01101101111
private theorem checked43885_011011011 : formula43885.low.high.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high.high checked43885_0110110110 checked43885_0110110111
private theorem checked43885_01101101 : formula43885.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low.high checked43885_011011010 checked43885_011011011
private theorem checked43885_0110110 : formula43885.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.low checked43885_01101100 checked43885_01101101
private theorem checked43885_01101110000 : formula43885.low.high.high.low.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101110001 : formula43885.low.high.high.low.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111000 : formula43885.low.high.high.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.low.low checked43885_01101110000 checked43885_01101110001
private theorem checked43885_01101110010 : formula43885.low.high.high.low.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101110011 : formula43885.low.high.high.low.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111001 : formula43885.low.high.high.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.low.high checked43885_01101110010 checked43885_01101110011
private theorem checked43885_011011100 : formula43885.low.high.high.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.low checked43885_0110111000 checked43885_0110111001
private theorem checked43885_01101110100 : formula43885.low.high.high.low.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101110101 : formula43885.low.high.high.low.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111010 : formula43885.low.high.high.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.high.low checked43885_01101110100 checked43885_01101110101
private theorem checked43885_01101110110 : formula43885.low.high.high.low.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101110111 : formula43885.low.high.high.low.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111011 : formula43885.low.high.high.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.high.high checked43885_01101110110 checked43885_01101110111
private theorem checked43885_011011101 : formula43885.low.high.high.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low.high checked43885_0110111010 checked43885_0110111011
private theorem checked43885_01101110 : formula43885.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.low checked43885_011011100 checked43885_011011101
private theorem checked43885_01101111000 : formula43885.low.high.high.low.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101111001 : formula43885.low.high.high.low.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111100 : formula43885.low.high.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.low.low checked43885_01101111000 checked43885_01101111001
private theorem checked43885_01101111010 : formula43885.low.high.high.low.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101111011 : formula43885.low.high.high.low.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111101 : formula43885.low.high.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.low.high checked43885_01101111010 checked43885_01101111011
private theorem checked43885_011011110 : formula43885.low.high.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.low checked43885_0110111100 checked43885_0110111101
private theorem checked43885_01101111100 : formula43885.low.high.high.low.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01101111101 : formula43885.low.high.high.low.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111110 : formula43885.low.high.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.high.low checked43885_01101111100 checked43885_01101111101
private theorem checked43885_01101111110 : formula43885.low.high.high.low.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01101111111 : formula43885.low.high.high.low.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0110111111 : formula43885.low.high.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.high.high checked43885_01101111110 checked43885_01101111111
private theorem checked43885_011011111 : formula43885.low.high.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high.high checked43885_0110111110 checked43885_0110111111
private theorem checked43885_01101111 : formula43885.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high.high checked43885_011011110 checked43885_011011111
private theorem checked43885_0110111 : formula43885.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high.high checked43885_01101110 checked43885_01101111
theorem checked43885_011011 : formula43885.low.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.low.high.high checked43885_0110110 checked43885_0110111
