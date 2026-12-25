module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_10011100000 : formula43885.high.low.low.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011100001 : formula43885.high.low.low.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110000 : formula43885.high.low.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.low.low checked43885_10011100000 checked43885_10011100001
private theorem checked43885_10011100010 : formula43885.high.low.low.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011100011 : formula43885.high.low.low.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110001 : formula43885.high.low.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.low.high checked43885_10011100010 checked43885_10011100011
private theorem checked43885_100111000 : formula43885.high.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.low checked43885_1001110000 checked43885_1001110001
private theorem checked43885_10011100100 : formula43885.high.low.low.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011100101 : formula43885.high.low.low.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110010 : formula43885.high.low.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.high.low checked43885_10011100100 checked43885_10011100101
private theorem checked43885_10011100110 : formula43885.high.low.low.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011100111 : formula43885.high.low.low.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110011 : formula43885.high.low.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.high.high checked43885_10011100110 checked43885_10011100111
private theorem checked43885_100111001 : formula43885.high.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low.high checked43885_1001110010 checked43885_1001110011
private theorem checked43885_10011100 : formula43885.high.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.low checked43885_100111000 checked43885_100111001
private theorem checked43885_10011101000 : formula43885.high.low.low.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011101001 : formula43885.high.low.low.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110100 : formula43885.high.low.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.low.low checked43885_10011101000 checked43885_10011101001
private theorem checked43885_10011101010 : formula43885.high.low.low.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011101011 : formula43885.high.low.low.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110101 : formula43885.high.low.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.low.high checked43885_10011101010 checked43885_10011101011
private theorem checked43885_100111010 : formula43885.high.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.low checked43885_1001110100 checked43885_1001110101
private theorem checked43885_10011101100 : formula43885.high.low.low.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011101101 : formula43885.high.low.low.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110110 : formula43885.high.low.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.high.low checked43885_10011101100 checked43885_10011101101
private theorem checked43885_10011101110 : formula43885.high.low.low.high.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011101111 : formula43885.high.low.low.high.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001110111 : formula43885.high.low.low.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.high.high checked43885_10011101110 checked43885_10011101111
private theorem checked43885_100111011 : formula43885.high.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high.high checked43885_1001110110 checked43885_1001110111
private theorem checked43885_10011101 : formula43885.high.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low.high checked43885_100111010 checked43885_100111011
private theorem checked43885_1001110 : formula43885.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.low checked43885_10011100 checked43885_10011101
private theorem checked43885_10011110000 : formula43885.high.low.low.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011110001 : formula43885.high.low.low.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111000 : formula43885.high.low.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.low.low checked43885_10011110000 checked43885_10011110001
private theorem checked43885_10011110010 : formula43885.high.low.low.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011110011 : formula43885.high.low.low.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111001 : formula43885.high.low.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.low.high checked43885_10011110010 checked43885_10011110011
private theorem checked43885_100111100 : formula43885.high.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.low checked43885_1001111000 checked43885_1001111001
private theorem checked43885_10011110100 : formula43885.high.low.low.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011110101 : formula43885.high.low.low.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111010 : formula43885.high.low.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.high.low checked43885_10011110100 checked43885_10011110101
private theorem checked43885_10011110110 : formula43885.high.low.low.high.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011110111 : formula43885.high.low.low.high.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111011 : formula43885.high.low.low.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.high.high checked43885_10011110110 checked43885_10011110111
private theorem checked43885_100111101 : formula43885.high.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low.high checked43885_1001111010 checked43885_1001111011
private theorem checked43885_10011110 : formula43885.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.low checked43885_100111100 checked43885_100111101
private theorem checked43885_10011111000 : formula43885.high.low.low.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011111001 : formula43885.high.low.low.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111100 : formula43885.high.low.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.low.low checked43885_10011111000 checked43885_10011111001
private theorem checked43885_10011111010 : formula43885.high.low.low.high.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011111011 : formula43885.high.low.low.high.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111101 : formula43885.high.low.low.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.low.high checked43885_10011111010 checked43885_10011111011
private theorem checked43885_100111110 : formula43885.high.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.low checked43885_1001111100 checked43885_1001111101
private theorem checked43885_10011111100 : formula43885.high.low.low.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_10011111101 : formula43885.high.low.low.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111110 : formula43885.high.low.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.high.low checked43885_10011111100 checked43885_10011111101
private theorem checked43885_10011111110 : formula43885.high.low.low.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_10011111111 : formula43885.high.low.low.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_1001111111 : formula43885.high.low.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.high.high checked43885_10011111110 checked43885_10011111111
private theorem checked43885_100111111 : formula43885.high.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high.high checked43885_1001111110 checked43885_1001111111
private theorem checked43885_10011111 : formula43885.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high.high checked43885_100111110 checked43885_100111111
private theorem checked43885_1001111 : formula43885.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high.high checked43885_10011110 checked43885_10011111
theorem checked43885_100111 : formula43885.high.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.high.low.low.high.high.high checked43885_1001110 checked43885_1001111
