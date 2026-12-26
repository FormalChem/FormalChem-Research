module

public import FormalChemResearch.EnzymeCRNT.Rays47917P0000
public import FormalChemResearch.EnzymeCRNT.Rays47917P0001
public import FormalChemResearch.EnzymeCRNT.Rays47917P0010
public import FormalChemResearch.EnzymeCRNT.Rays47917P0011
public import FormalChemResearch.EnzymeCRNT.Rays47917P0100
public import FormalChemResearch.EnzymeCRNT.Rays47917P0101
public import FormalChemResearch.EnzymeCRNT.Rays47917P0110
public import FormalChemResearch.EnzymeCRNT.Rays47917P0111
public import FormalChemResearch.EnzymeCRNT.Rays47917P1000
public import FormalChemResearch.EnzymeCRNT.Rays47917P1001
public import FormalChemResearch.EnzymeCRNT.Rays47917P1010
public import FormalChemResearch.EnzymeCRNT.Rays47917P1011
public import FormalChemResearch.EnzymeCRNT.Rays47917P1100
public import FormalChemResearch.EnzymeCRNT.Rays47917P1101
public import FormalChemResearch.EnzymeCRNT.Rays47917P1110
public import FormalChemResearch.EnzymeCRNT.Rays47917P1111

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem checked47917_000 : formula47917.low.low.low.nonneg = true :=
  Tree.join formula47917.low.low.low checked47917_0000 checked47917_0001
private theorem checked47917_001 : formula47917.low.low.high.nonneg = true :=
  Tree.join formula47917.low.low.high checked47917_0010 checked47917_0011
private theorem checked47917_00 : formula47917.low.low.nonneg = true :=
  Tree.join formula47917.low.low checked47917_000 checked47917_001
private theorem checked47917_010 : formula47917.low.high.low.nonneg = true :=
  Tree.join formula47917.low.high.low checked47917_0100 checked47917_0101
private theorem checked47917_011 : formula47917.low.high.high.nonneg = true :=
  Tree.join formula47917.low.high.high checked47917_0110 checked47917_0111
private theorem checked47917_01 : formula47917.low.high.nonneg = true :=
  Tree.join formula47917.low.high checked47917_010 checked47917_011
private theorem checked47917_0 : formula47917.low.nonneg = true :=
  Tree.join formula47917.low checked47917_00 checked47917_01
private theorem checked47917_100 : formula47917.high.low.low.nonneg = true :=
  Tree.join formula47917.high.low.low checked47917_1000 checked47917_1001
private theorem checked47917_101 : formula47917.high.low.high.nonneg = true :=
  Tree.join formula47917.high.low.high checked47917_1010 checked47917_1011
private theorem checked47917_10 : formula47917.high.low.nonneg = true :=
  Tree.join formula47917.high.low checked47917_100 checked47917_101
private theorem checked47917_110 : formula47917.high.high.low.nonneg = true :=
  Tree.join formula47917.high.high.low checked47917_1100 checked47917_1101
private theorem checked47917_111 : formula47917.high.high.high.nonneg = true :=
  Tree.join formula47917.high.high.high checked47917_1110 checked47917_1111
private theorem checked47917_11 : formula47917.high.high.nonneg = true :=
  Tree.join formula47917.high.high checked47917_110 checked47917_111
private theorem checked47917_1 : formula47917.high.nonneg = true :=
  Tree.join formula47917.high checked47917_10 checked47917_11
theorem checked47917_all : formula47917.nonneg = true :=
  Tree.join formula47917 checked47917_0 checked47917_1
