module

public import FormalChemResearch.RefinedBMV.Stream.Row13_4
public import FormalChemResearch.RefinedBMV.Stream.Row13_5
public import FormalChemResearch.RefinedBMV.Stream.Row13_6
public import FormalChemResearch.RefinedBMV.Stream.Row13_7
public import FormalChemResearch.RefinedBMV.Stream.Row13_8
public import FormalChemResearch.RefinedBMV.Stream.Row13_9
public import FormalChemResearch.RefinedBMV.Stream.Row13_10
public import FormalChemResearch.RefinedBMV.Stream.Row13_11
public import FormalChemResearch.RefinedBMV.Stream.Row13_12
public import FormalChemResearch.RefinedBMV.Stream.Row13_13
public import FormalChemResearch.RefinedBMV.Stream.Row13_14
public import FormalChemResearch.RefinedBMV.Stream.Row13_15
public import FormalChemResearch.RefinedBMV.Stream.Row13_16
public import FormalChemResearch.RefinedBMV.Stream.Row13_17
public import FormalChemResearch.RefinedBMV.Stream.Row13_18
public import FormalChemResearch.RefinedBMV.Stream.Row13_19
public import FormalChemResearch.RefinedBMV.Stream.Row13_20
public import FormalChemResearch.RefinedBMV.Stream.Row13_21
public import FormalChemResearch.RefinedBMV.Stream.Row13_22
public import FormalChemResearch.RefinedBMV.Stream.Row13_23
public import FormalChemResearch.RefinedBMV.Stream.Row13_24
public import FormalChemResearch.RefinedBMV.Stream.Row13_25
public import FormalChemResearch.RefinedBMV.Stream.Row13_26
public import FormalChemResearch.RefinedBMV.Stream.Row13_27
public import FormalChemResearch.RefinedBMV.Stream.Row13_28
public import FormalChemResearch.RefinedBMV.Stream.Row13_29
public import FormalChemResearch.RefinedBMV.Stream.Row13_30
public import FormalChemResearch.RefinedBMV.Stream.Row13_31
public import FormalChemResearch.RefinedBMV.Stream.Row13_32
public import FormalChemResearch.RefinedBMV.Stream.Row13_33
public import FormalChemResearch.RefinedBMV.Stream.Row13_34
public import FormalChemResearch.RefinedBMV.Stream.Row13_35
public import FormalChemResearch.RefinedBMV.Stream.Row13_36
public import FormalChemResearch.RefinedBMV.Stream.Row13_37
public import FormalChemResearch.RefinedBMV.Stream.Row13_38
public import FormalChemResearch.RefinedBMV.Stream.Row13_39
public import FormalChemResearch.RefinedBMV.Stream.Row13_40
public import FormalChemResearch.RefinedBMV.Stream.Row13_41
public import FormalChemResearch.RefinedBMV.Stream.Row13_42
public import FormalChemResearch.RefinedBMV.Stream.Row13_43
public import FormalChemResearch.RefinedBMV.Stream.Row13_44
public import FormalChemResearch.RefinedBMV.Stream.Row13_45
public import FormalChemResearch.RefinedBMV.Stream.Row13_46
public import FormalChemResearch.RefinedBMV.Stream.Row13_47
public import FormalChemResearch.RefinedBMV.Stream.Row13_48
public import FormalChemResearch.RefinedBMV.Stream.Row13_49
public import FormalChemResearch.RefinedBMV.Stream.Row13_50
public import FormalChemResearch.RefinedBMV.Stream.Row13_51

public section
namespace FormalChemResearch.RefinedBMV.Stream.Table13
open Newton Sweep

set_option maxHeartbeats 5000000 in
theorem outside : Outside rates4 panel13Y panel13 (fun _ _ => false) := by
  intro i hi lo
  have he : i < 52 := hi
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
  · exact Row38.closed
  · exact Row39.closed
  · exact Row40.closed
  · exact Row41.closed
  · exact Row42.closed
  · exact Row43.closed
  · exact Row44.closed
  · exact Row45.closed
  · exact Row46.closed
  · exact Row47.closed
  · exact Row48.closed
  · exact Row49.closed
  · exact Row50.closed
  · exact Row51.closed

end FormalChemResearch.RefinedBMV.Stream.Table13
