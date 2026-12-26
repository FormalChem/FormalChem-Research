module

public import FormalChemResearch.PerdewSunFx.Replay.T00
public import FormalChemResearch.PerdewSunFx.Replay.T01
public import FormalChemResearch.PerdewSunFx.Replay.T02
public import FormalChemResearch.PerdewSunFx.Replay.T03
public import FormalChemResearch.PerdewSunFx.Replay.T04
public import FormalChemResearch.PerdewSunFx.Replay.T05
public import FormalChemResearch.PerdewSunFx.Replay.T06
public import FormalChemResearch.PerdewSunFx.Replay.T07
public import FormalChemResearch.PerdewSunFx.Replay.T08
public import FormalChemResearch.PerdewSunFx.Replay.T09
public import FormalChemResearch.PerdewSunFx.Replay.T10
public import FormalChemResearch.PerdewSunFx.Replay.T11
public import FormalChemResearch.PerdewSunFx.Replay.T12
public import FormalChemResearch.PerdewSunFx.Replay.T13
public import FormalChemResearch.PerdewSunFx.Replay.T14
public import FormalChemResearch.PerdewSunFx.Replay.T15
public import FormalChemResearch.PerdewSunFx.Replay.T16
public import FormalChemResearch.PerdewSunFx.Replay.T17
public import FormalChemResearch.PerdewSunFx.Replay.T18
public import FormalChemResearch.PerdewSunFx.Replay.T19
public import FormalChemResearch.PerdewSunFx.Replay.T20
public import FormalChemResearch.PerdewSunFx.Replay.T21
public import FormalChemResearch.PerdewSunFx.Replay.T22
public import FormalChemResearch.PerdewSunFx.Replay.T23
public import FormalChemResearch.PerdewSunFx.Replay.T24
public import FormalChemResearch.PerdewSunFx.Replay.T25
public import FormalChemResearch.PerdewSunFx.Replay.T26
public import FormalChemResearch.PerdewSunFx.Replay.T27
public import FormalChemResearch.PerdewSunFx.Replay.T28
public import FormalChemResearch.PerdewSunFx.Replay.T29
public import FormalChemResearch.PerdewSunFx.Replay.T30
public import FormalChemResearch.PerdewSunFx.Replay.T31
public import FormalChemResearch.PerdewSunFx.Replay.T32
public import FormalChemResearch.PerdewSunFx.Replay.T33
public import FormalChemResearch.PerdewSunFx.Replay.T34
public import FormalChemResearch.PerdewSunFx.Replay.T35
public import FormalChemResearch.PerdewSunFx.Replay.T36
public import FormalChemResearch.PerdewSunFx.Replay.T37
public import FormalChemResearch.PerdewSunFx.Replay.T38
public import FormalChemResearch.PerdewSunFx.Replay.T39
public import FormalChemResearch.PerdewSunFx.Replay.T40
public import FormalChemResearch.PerdewSunFx.Replay.T41
public import FormalChemResearch.PerdewSunFx.Replay.T42
public import FormalChemResearch.PerdewSunFx.Replay.T43
public import FormalChemResearch.PerdewSunFx.Replay.T44
public import FormalChemResearch.PerdewSunFx.Replay.T45
public import FormalChemResearch.PerdewSunFx.Replay.T46
public import FormalChemResearch.PerdewSunFx.Replay.T47

public section
namespace FormalChemResearch.PerdewSunFx.D128
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Replay
@[expose] def checkedIds : List ℕ :=
  (((((ids00 ++ (ids01 ++ ids02)) ++ (ids03 ++ (ids04 ++ ids05))) ++
    ((ids06 ++ (ids07 ++ ids08)) ++ (ids09 ++ (ids10 ++ ids11)))) ++
    (((ids12 ++ (ids13 ++ ids14)) ++ (ids15 ++ (ids16 ++ ids17))) ++
    ((ids18 ++ (ids19 ++ ids20)) ++ (ids21 ++ (ids22 ++ ids23))))) ++
    ((((ids24 ++ (ids25 ++ ids26)) ++ (ids27 ++ (ids28 ++ ids29))) ++
    ((ids30 ++ (ids31 ++ ids32)) ++ (ids33 ++ (ids34 ++ ids35)))) ++
    (((ids36 ++ (ids37 ++ ids38)) ++ (ids39 ++ (ids40 ++ ids41))) ++
    ((ids42 ++ (ids43 ++ ids44)) ++ (ids45 ++ (ids46 ++ ids47))))))

theorem checked_complete : Complete checkedIds :=
  (join (join (join (join (join done00 (join done01 done02)) (join done03 (join done04 done05)))
    (join (join done06 (join done07 done08)) (join done09 (join done10 done11))))
    (join (join (join done12 (join done13 done14)) (join done15 (join done16 done17)))
    (join (join done18 (join done19 done20)) (join done21 (join done22 done23)))))
    (join (join (join (join done24 (join done25 done26)) (join done27 (join done28 done29)))
    (join (join done30 (join done31 done32)) (join done33 (join done34 done35))))
    (join (join (join done36 (join done37 done38)) (join done39 (join done40 done41)))
    (join (join done42 (join done43 done44)) (join done45 (join done46 done47))))))

theorem checked_exact : checkedIds = unsolved := by decide +kernel
end Replay

theorem packets_paid : Pending packets := by
  apply Replay.all_pending
  rw [← Replay.checked_exact]
  exact Replay.checked_complete

end FormalChemResearch.PerdewSunFx.D128
