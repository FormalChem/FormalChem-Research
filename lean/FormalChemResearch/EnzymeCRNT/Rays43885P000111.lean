module

public import FormalChemResearch.EnzymeCRNT.RayData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked43885_00011100000 : formula43885.low.low.low.high.high.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011100001 : formula43885.low.low.low.high.high.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110000 : formula43885.low.low.low.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.low.low checked43885_00011100000 checked43885_00011100001
private theorem checked43885_00011100010 : formula43885.low.low.low.high.high.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011100011 : formula43885.low.low.low.high.high.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110001 : formula43885.low.low.low.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.low.high checked43885_00011100010 checked43885_00011100011
private theorem checked43885_000111000 : formula43885.low.low.low.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.low checked43885_0001110000 checked43885_0001110001
private theorem checked43885_00011100100 : formula43885.low.low.low.high.high.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011100101 : formula43885.low.low.low.high.high.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110010 : formula43885.low.low.low.high.high.high.low.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.high.low checked43885_00011100100 checked43885_00011100101
private theorem checked43885_00011100110 : formula43885.low.low.low.high.high.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011100111 : formula43885.low.low.low.high.high.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110011 : formula43885.low.low.low.high.high.high.low.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.high.high checked43885_00011100110 checked43885_00011100111
private theorem checked43885_000111001 : formula43885.low.low.low.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low.high checked43885_0001110010 checked43885_0001110011
private theorem checked43885_00011100 : formula43885.low.low.low.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.low checked43885_000111000 checked43885_000111001
private theorem checked43885_00011101000 : formula43885.low.low.low.high.high.high.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011101001 : formula43885.low.low.low.high.high.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110100 : formula43885.low.low.low.high.high.high.low.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.low.low checked43885_00011101000 checked43885_00011101001
private theorem checked43885_00011101010 : formula43885.low.low.low.high.high.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011101011 : formula43885.low.low.low.high.high.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110101 : formula43885.low.low.low.high.high.high.low.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.low.high checked43885_00011101010 checked43885_00011101011
private theorem checked43885_000111010 : formula43885.low.low.low.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.low checked43885_0001110100 checked43885_0001110101
private theorem checked43885_00011101100 : formula43885.low.low.low.high.high.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011101101 : formula43885.low.low.low.high.high.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110110 : formula43885.low.low.low.high.high.high.low.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.high.low checked43885_00011101100 checked43885_00011101101
private theorem checked43885_00011101110 : formula43885.low.low.low.high.high.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011101111 : formula43885.low.low.low.high.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001110111 : formula43885.low.low.low.high.high.high.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.high.high checked43885_00011101110 checked43885_00011101111
private theorem checked43885_000111011 : formula43885.low.low.low.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high.high checked43885_0001110110 checked43885_0001110111
private theorem checked43885_00011101 : formula43885.low.low.low.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low.high checked43885_000111010 checked43885_000111011
private theorem checked43885_0001110 : formula43885.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.low checked43885_00011100 checked43885_00011101
private theorem checked43885_00011110000 : formula43885.low.low.low.high.high.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011110001 : formula43885.low.low.low.high.high.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111000 : formula43885.low.low.low.high.high.high.high.low.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.low.low checked43885_00011110000 checked43885_00011110001
private theorem checked43885_00011110010 : formula43885.low.low.low.high.high.high.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011110011 : formula43885.low.low.low.high.high.high.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111001 : formula43885.low.low.low.high.high.high.high.low.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.low.high checked43885_00011110010 checked43885_00011110011
private theorem checked43885_000111100 : formula43885.low.low.low.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.low checked43885_0001111000 checked43885_0001111001
private theorem checked43885_00011110100 : formula43885.low.low.low.high.high.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011110101 : formula43885.low.low.low.high.high.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111010 : formula43885.low.low.low.high.high.high.high.low.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.high.low checked43885_00011110100 checked43885_00011110101
private theorem checked43885_00011110110 : formula43885.low.low.low.high.high.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011110111 : formula43885.low.low.low.high.high.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111011 : formula43885.low.low.low.high.high.high.high.low.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.high.high checked43885_00011110110 checked43885_00011110111
private theorem checked43885_000111101 : formula43885.low.low.low.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low.high checked43885_0001111010 checked43885_0001111011
private theorem checked43885_00011110 : formula43885.low.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.low checked43885_000111100 checked43885_000111101
private theorem checked43885_00011111000 : formula43885.low.low.low.high.high.high.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011111001 : formula43885.low.low.low.high.high.high.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111100 : formula43885.low.low.low.high.high.high.high.high.low.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.low.low checked43885_00011111000 checked43885_00011111001
private theorem checked43885_00011111010 : formula43885.low.low.low.high.high.high.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011111011 : formula43885.low.low.low.high.high.high.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111101 : formula43885.low.low.low.high.high.high.high.high.low.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.low.high checked43885_00011111010 checked43885_00011111011
private theorem checked43885_000111110 : formula43885.low.low.low.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.low checked43885_0001111100 checked43885_0001111101
private theorem checked43885_00011111100 : formula43885.low.low.low.high.high.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem checked43885_00011111101 : formula43885.low.low.low.high.high.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111110 : formula43885.low.low.low.high.high.high.high.high.high.low.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.high.low checked43885_00011111100 checked43885_00011111101
private theorem checked43885_00011111110 : formula43885.low.low.low.high.high.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem checked43885_00011111111 : formula43885.low.low.low.high.high.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem checked43885_0001111111 : formula43885.low.low.low.high.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.high.high checked43885_00011111110 checked43885_00011111111
private theorem checked43885_000111111 : formula43885.low.low.low.high.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high.high checked43885_0001111110 checked43885_0001111111
private theorem checked43885_00011111 : formula43885.low.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high.high checked43885_000111110 checked43885_000111111
private theorem checked43885_0001111 : formula43885.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high.high checked43885_00011110 checked43885_00011111
theorem checked43885_000111 : formula43885.low.low.low.high.high.high.nonneg = true :=
  Tree.join formula43885.low.low.low.high.high.high checked43885_0001110 checked43885_0001111
