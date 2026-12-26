module

public import FormalChemResearch.RefinedBMV.Stream.Row15_4
public import FormalChemResearch.RefinedBMV.Stream.Row15_5
public import FormalChemResearch.RefinedBMV.Stream.Row15_6
public import FormalChemResearch.RefinedBMV.Stream.Row15_7
public import FormalChemResearch.RefinedBMV.Stream.Row15_8
public import FormalChemResearch.RefinedBMV.Stream.Row15_9
public import FormalChemResearch.RefinedBMV.Stream.Row15_10
public import FormalChemResearch.RefinedBMV.Stream.Row15_11
public import FormalChemResearch.RefinedBMV.Stream.Row15_12
public import FormalChemResearch.RefinedBMV.Stream.Row15_13
public import FormalChemResearch.RefinedBMV.Stream.Row15_14
public import FormalChemResearch.RefinedBMV.Stream.Row15_15
public import FormalChemResearch.RefinedBMV.Stream.Row15_16
public import FormalChemResearch.RefinedBMV.Stream.Row15_17
public import FormalChemResearch.RefinedBMV.Stream.Row15_18
public import FormalChemResearch.RefinedBMV.Stream.Row15_19
public import FormalChemResearch.RefinedBMV.Stream.Row15_20
public import FormalChemResearch.RefinedBMV.Stream.Row15_21
public import FormalChemResearch.RefinedBMV.Stream.Row15_22
public import FormalChemResearch.RefinedBMV.Stream.Row15_23
public import FormalChemResearch.RefinedBMV.Stream.Row15_24
public import FormalChemResearch.RefinedBMV.Stream.Row15_25
public import FormalChemResearch.RefinedBMV.Stream.Row15_26
public import FormalChemResearch.RefinedBMV.Stream.Row15_27
public import FormalChemResearch.RefinedBMV.Stream.Row15_28
public import FormalChemResearch.RefinedBMV.Stream.Row15_29
public import FormalChemResearch.RefinedBMV.Stream.Row15_30
public import FormalChemResearch.RefinedBMV.Stream.Row15_31
public import FormalChemResearch.RefinedBMV.Stream.Row15_32
public import FormalChemResearch.RefinedBMV.Stream.Row15_33
public import FormalChemResearch.RefinedBMV.Stream.Row15_34
public import FormalChemResearch.RefinedBMV.Stream.Row15_35
public import FormalChemResearch.RefinedBMV.Stream.Row15_36
public import FormalChemResearch.RefinedBMV.Stream.Row15_37

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table15
open Newton Sweep

set_option maxHeartbeats 5000000 in
theorem outside : Outside rates5 panel15Y panel15 (fun _ _ => false) := by
  intro i hi lo
  have he : i < 38 := hi
  interval_cases i
  · exact Row4.closed
  · exact Row5.closed
  · exact Row6.closed
  · exact Row7.closed
  · exact Row8.closed
  · exact Row9.closed
  · exact Row10.closed
  · exact Row11.closed
  · exact Row12.closed
  · exact Row13.closed
  · exact Row14.closed
  · exact Row15.closed
  · exact Row16.closed
  · exact Row17.closed
  · exact Row18.closed
  · exact Row19.closed
  · exact Row20.closed
  · exact Row21.closed
  · exact Row22.closed
  · exact Row23.closed
  · exact Row24.closed
  · exact Row25.closed
  · exact Row26.closed
  · exact Row27.closed
  · exact Row28.closed
  · exact Row29.closed
  · exact Row30.closed
  · exact Row31.closed
  · exact Row32.closed
  · exact Row33.closed
  · exact Row34.closed
  · exact Row35.closed
  · exact Row36.closed
  · exact Row37.closed

end FormalChemResearch.RefinedBMV.Stream.Table15
