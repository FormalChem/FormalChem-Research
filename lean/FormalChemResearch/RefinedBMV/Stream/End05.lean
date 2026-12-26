module

public import FormalChemResearch.RefinedBMV.Stream.Row05_4
public import FormalChemResearch.RefinedBMV.Stream.Row05_5
public import FormalChemResearch.RefinedBMV.Stream.Row05_6
public import FormalChemResearch.RefinedBMV.Stream.Row05_7
public import FormalChemResearch.RefinedBMV.Stream.Row05_8
public import FormalChemResearch.RefinedBMV.Stream.Row05_9
public import FormalChemResearch.RefinedBMV.Stream.Row05_10
public import FormalChemResearch.RefinedBMV.Stream.Row05_11
public import FormalChemResearch.RefinedBMV.Stream.Row05_12
public import FormalChemResearch.RefinedBMV.Stream.Row05_13
public import FormalChemResearch.RefinedBMV.Stream.Row05_14
public import FormalChemResearch.RefinedBMV.Stream.Row05_15
public import FormalChemResearch.RefinedBMV.Stream.Row05_16
public import FormalChemResearch.RefinedBMV.Stream.Row05_17
public import FormalChemResearch.RefinedBMV.Stream.Row05_18
public import FormalChemResearch.RefinedBMV.Stream.Row05_19
public import FormalChemResearch.RefinedBMV.Stream.Row05_20
public import FormalChemResearch.RefinedBMV.Stream.Row05_21
public import FormalChemResearch.RefinedBMV.Stream.Row05_22
public import FormalChemResearch.RefinedBMV.Stream.Row05_23
public import FormalChemResearch.RefinedBMV.Stream.Row05_24
public import FormalChemResearch.RefinedBMV.Stream.Row05_25
public import FormalChemResearch.RefinedBMV.Stream.Row05_26
public import FormalChemResearch.RefinedBMV.Stream.Row05_27
public import FormalChemResearch.RefinedBMV.Stream.Row05_28
public import FormalChemResearch.RefinedBMV.Stream.Row05_29
public import FormalChemResearch.RefinedBMV.Stream.Row05_30
public import FormalChemResearch.RefinedBMV.Stream.Row05_31
public import FormalChemResearch.RefinedBMV.Stream.Row05_32
public import FormalChemResearch.RefinedBMV.Stream.Row05_33
public import FormalChemResearch.RefinedBMV.Stream.Row05_34
public import FormalChemResearch.RefinedBMV.Stream.Row05_35
public import FormalChemResearch.RefinedBMV.Stream.Row05_36
public import FormalChemResearch.RefinedBMV.Stream.Row05_37

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table05
open Newton Sweep

set_option maxHeartbeats 5000000 in
theorem outside : Outside rates5 panel05Y panel05 (fun _ _ => false) := by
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

end FormalChemResearch.RefinedBMV.Stream.Table05
