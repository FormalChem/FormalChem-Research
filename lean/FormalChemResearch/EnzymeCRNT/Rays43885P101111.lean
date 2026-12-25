module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10111100000 : formula43885.high.low.high.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111100001 : formula43885.high.low.high.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110000 : formula43885.high.low.high.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.low.low checked43885_10111100000 checked43885_10111100001
private theorem checked43885_10111100010 : formula43885.high.low.high.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111100011 : formula43885.high.low.high.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110001 : formula43885.high.low.high.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.low.high checked43885_10111100010 checked43885_10111100011
private theorem checked43885_101111000 : formula43885.high.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.low checked43885_1011110000 checked43885_1011110001
private theorem checked43885_10111100100 : formula43885.high.low.high.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111100101 : formula43885.high.low.high.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110010 : formula43885.high.low.high.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.high.low checked43885_10111100100 checked43885_10111100101
private theorem checked43885_10111100110 : formula43885.high.low.high.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111100111 : formula43885.high.low.high.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110011 : formula43885.high.low.high.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.high.high checked43885_10111100110 checked43885_10111100111
private theorem checked43885_101111001 : formula43885.high.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low.high checked43885_1011110010 checked43885_1011110011
private theorem checked43885_10111100 : formula43885.high.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.low checked43885_101111000 checked43885_101111001
private theorem checked43885_10111101000 : formula43885.high.low.high.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111101001 : formula43885.high.low.high.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110100 : formula43885.high.low.high.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.low.low checked43885_10111101000 checked43885_10111101001
private theorem checked43885_10111101010 : formula43885.high.low.high.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111101011 : formula43885.high.low.high.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110101 : formula43885.high.low.high.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.low.high checked43885_10111101010 checked43885_10111101011
private theorem checked43885_101111010 : formula43885.high.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.low checked43885_1011110100 checked43885_1011110101
private theorem checked43885_10111101100 : formula43885.high.low.high.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111101101 : formula43885.high.low.high.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110110 : formula43885.high.low.high.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.high.low checked43885_10111101100 checked43885_10111101101
private theorem checked43885_10111101110 : formula43885.high.low.high.high.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111101111 : formula43885.high.low.high.high.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011110111 : formula43885.high.low.high.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.high.high checked43885_10111101110 checked43885_10111101111
private theorem checked43885_101111011 : formula43885.high.low.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high.high checked43885_1011110110 checked43885_1011110111
private theorem checked43885_10111101 : formula43885.high.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low.high checked43885_101111010 checked43885_101111011
private theorem checked43885_1011110 : formula43885.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.low checked43885_10111100 checked43885_10111101
private theorem checked43885_10111110000 : formula43885.high.low.high.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111110001 : formula43885.high.low.high.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111000 : formula43885.high.low.high.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.low.low checked43885_10111110000 checked43885_10111110001
private theorem checked43885_10111110010 : formula43885.high.low.high.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111110011 : formula43885.high.low.high.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111001 : formula43885.high.low.high.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.low.high checked43885_10111110010 checked43885_10111110011
private theorem checked43885_101111100 : formula43885.high.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.low checked43885_1011111000 checked43885_1011111001
private theorem checked43885_10111110100 : formula43885.high.low.high.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111110101 : formula43885.high.low.high.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111010 : formula43885.high.low.high.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.high.low checked43885_10111110100 checked43885_10111110101
private theorem checked43885_10111110110 : formula43885.high.low.high.high.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111110111 : formula43885.high.low.high.high.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111011 : formula43885.high.low.high.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.high.high checked43885_10111110110 checked43885_10111110111
private theorem checked43885_101111101 : formula43885.high.low.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low.high checked43885_1011111010 checked43885_1011111011
private theorem checked43885_10111110 : formula43885.high.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.low checked43885_101111100 checked43885_101111101
private theorem checked43885_10111111000 : formula43885.high.low.high.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111111001 : formula43885.high.low.high.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111100 : formula43885.high.low.high.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.low.low checked43885_10111111000 checked43885_10111111001
private theorem checked43885_10111111010 : formula43885.high.low.high.high.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111111011 : formula43885.high.low.high.high.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111101 : formula43885.high.low.high.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.low.high checked43885_10111111010 checked43885_10111111011
private theorem checked43885_101111110 : formula43885.high.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.low checked43885_1011111100 checked43885_1011111101
private theorem checked43885_10111111100 : formula43885.high.low.high.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10111111101 : formula43885.high.low.high.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111110 : formula43885.high.low.high.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.high.low checked43885_10111111100 checked43885_10111111101
private theorem checked43885_10111111110 : formula43885.high.low.high.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10111111111 : formula43885.high.low.high.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1011111111 : formula43885.high.low.high.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.high.high checked43885_10111111110 checked43885_10111111111
private theorem checked43885_101111111 : formula43885.high.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high.high checked43885_1011111110 checked43885_1011111111
private theorem checked43885_10111111 : formula43885.high.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high.high checked43885_101111110 checked43885_101111111
private theorem checked43885_1011111 : formula43885.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high.high checked43885_10111110 checked43885_10111111
theorem checked43885_101111 : formula43885.high.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.high.high.high.high checked43885_1011110 checked43885_1011111
