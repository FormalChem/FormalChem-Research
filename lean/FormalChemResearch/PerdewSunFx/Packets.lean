module

public import FormalChemResearch.PerdewSunFx.Blocks.B00
public import FormalChemResearch.PerdewSunFx.Blocks.B01
public import FormalChemResearch.PerdewSunFx.Blocks.B02
public import FormalChemResearch.PerdewSunFx.Blocks.B03
public import FormalChemResearch.PerdewSunFx.Blocks.B04
public import FormalChemResearch.PerdewSunFx.Blocks.B05
public import FormalChemResearch.PerdewSunFx.Blocks.B06
public import FormalChemResearch.PerdewSunFx.Blocks.B07
public import FormalChemResearch.PerdewSunFx.Blocks.B08
public import FormalChemResearch.PerdewSunFx.Blocks.B09
public import FormalChemResearch.PerdewSunFx.Blocks.B10
public import FormalChemResearch.PerdewSunFx.Blocks.B11
public import FormalChemResearch.PerdewSunFx.Blocks.B12
public import FormalChemResearch.PerdewSunFx.Blocks.B13
public import FormalChemResearch.PerdewSunFx.Blocks.B14
public import FormalChemResearch.PerdewSunFx.Blocks.B15
public import FormalChemResearch.PerdewSunFx.Blocks.B16

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def packets : List (ℕ × List ℕ) :=
  group00 ++
  group01 ++
  group02 ++
  group03 ++
  group04 ++
  group05 ++
  group06 ++
  group07 ++
  group08 ++
  group09 ++
  group10 ++
  group11 ++
  group12 ++
  group13 ++
  group14 ++
  group15 ++
  group16

theorem packets_valid : Batch packets :=
  join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (join_rows (batch00) batch01) batch02) batch03) batch04) batch05) batch06) batch07) batch08) batch09) batch10) batch11) batch12) batch13) batch14) batch15) batch16

theorem packets_complete : packets.map Prod.fst = openIds := by decide +kernel

theorem remaining_of_packets (h : Positive packets) : outstanding :=
  replay packets_valid packets_complete h

end FormalChemResearch.PerdewSunFx.D128.Blocks
