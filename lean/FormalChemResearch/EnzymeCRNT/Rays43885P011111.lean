module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_01111100000 : formula43885.low.high.high.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111100001 : formula43885.low.high.high.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110000 : formula43885.low.high.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.low.low checked43885_01111100000 checked43885_01111100001
private theorem checked43885_01111100010 : formula43885.low.high.high.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111100011 : formula43885.low.high.high.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110001 : formula43885.low.high.high.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.low.high checked43885_01111100010 checked43885_01111100011
private theorem checked43885_011111000 : formula43885.low.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.low checked43885_0111110000 checked43885_0111110001
private theorem checked43885_01111100100 : formula43885.low.high.high.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111100101 : formula43885.low.high.high.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110010 : formula43885.low.high.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.high.low checked43885_01111100100 checked43885_01111100101
private theorem checked43885_01111100110 : formula43885.low.high.high.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111100111 : formula43885.low.high.high.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110011 : formula43885.low.high.high.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.high.high checked43885_01111100110 checked43885_01111100111
private theorem checked43885_011111001 : formula43885.low.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low.high checked43885_0111110010 checked43885_0111110011
private theorem checked43885_01111100 : formula43885.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.low checked43885_011111000 checked43885_011111001
private theorem checked43885_01111101000 : formula43885.low.high.high.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111101001 : formula43885.low.high.high.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110100 : formula43885.low.high.high.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.low.low checked43885_01111101000 checked43885_01111101001
private theorem checked43885_01111101010 : formula43885.low.high.high.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111101011 : formula43885.low.high.high.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110101 : formula43885.low.high.high.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.low.high checked43885_01111101010 checked43885_01111101011
private theorem checked43885_011111010 : formula43885.low.high.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.low checked43885_0111110100 checked43885_0111110101
private theorem checked43885_01111101100 : formula43885.low.high.high.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111101101 : formula43885.low.high.high.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110110 : formula43885.low.high.high.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.high.low checked43885_01111101100 checked43885_01111101101
private theorem checked43885_01111101110 : formula43885.low.high.high.high.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111101111 : formula43885.low.high.high.high.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111110111 : formula43885.low.high.high.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.high.high checked43885_01111101110 checked43885_01111101111
private theorem checked43885_011111011 : formula43885.low.high.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high.high checked43885_0111110110 checked43885_0111110111
private theorem checked43885_01111101 : formula43885.low.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low.high checked43885_011111010 checked43885_011111011
private theorem checked43885_0111110 : formula43885.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.low checked43885_01111100 checked43885_01111101
private theorem checked43885_01111110000 : formula43885.low.high.high.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111110001 : formula43885.low.high.high.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111000 : formula43885.low.high.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.low.low checked43885_01111110000 checked43885_01111110001
private theorem checked43885_01111110010 : formula43885.low.high.high.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111110011 : formula43885.low.high.high.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111001 : formula43885.low.high.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.low.high checked43885_01111110010 checked43885_01111110011
private theorem checked43885_011111100 : formula43885.low.high.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.low checked43885_0111111000 checked43885_0111111001
private theorem checked43885_01111110100 : formula43885.low.high.high.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111110101 : formula43885.low.high.high.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111010 : formula43885.low.high.high.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.high.low checked43885_01111110100 checked43885_01111110101
private theorem checked43885_01111110110 : formula43885.low.high.high.high.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111110111 : formula43885.low.high.high.high.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111011 : formula43885.low.high.high.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.high.high checked43885_01111110110 checked43885_01111110111
private theorem checked43885_011111101 : formula43885.low.high.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low.high checked43885_0111111010 checked43885_0111111011
private theorem checked43885_01111110 : formula43885.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.low checked43885_011111100 checked43885_011111101
private theorem checked43885_01111111000 : formula43885.low.high.high.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111111001 : formula43885.low.high.high.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111100 : formula43885.low.high.high.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.low.low checked43885_01111111000 checked43885_01111111001
private theorem checked43885_01111111010 : formula43885.low.high.high.high.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111111011 : formula43885.low.high.high.high.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111101 : formula43885.low.high.high.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.low.high checked43885_01111111010 checked43885_01111111011
private theorem checked43885_011111110 : formula43885.low.high.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.low checked43885_0111111100 checked43885_0111111101
private theorem checked43885_01111111100 : formula43885.low.high.high.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_01111111101 : formula43885.low.high.high.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111110 : formula43885.low.high.high.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.high.low checked43885_01111111100 checked43885_01111111101
private theorem checked43885_01111111110 : formula43885.low.high.high.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_01111111111 : formula43885.low.high.high.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0111111111 : formula43885.low.high.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.high.high checked43885_01111111110 checked43885_01111111111
private theorem checked43885_011111111 : formula43885.low.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high.high checked43885_0111111110 checked43885_0111111111
private theorem checked43885_01111111 : formula43885.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high.high checked43885_011111110 checked43885_011111111
private theorem checked43885_0111111 : formula43885.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high.high checked43885_01111110 checked43885_01111111
theorem checked43885_011111 : formula43885.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.high.high.high.high.high checked43885_0111110 checked43885_0111111
