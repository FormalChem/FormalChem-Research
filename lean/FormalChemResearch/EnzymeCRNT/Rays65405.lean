module

public import FormalChemResearch.EnzymeCRNT.Rays65405P0
public import FormalChemResearch.EnzymeCRNT.Rays65405P1

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem checked65405_all : formula65405.nonneg = true :=
  Tree.join formula65405 checked65405_0 checked65405_1
