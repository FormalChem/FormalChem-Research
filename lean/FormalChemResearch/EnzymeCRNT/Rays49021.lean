module

public import FormalChemResearch.EnzymeCRNT.Rays49021P0
public import FormalChemResearch.EnzymeCRNT.Rays49021P1

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem checked49021_all : formula49021.nonneg = true :=
  Tree.join formula49021 checked49021_0 checked49021_1
