import Stage7CClosure.SignBasis015
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignBasis022
import Stage7CClosure.SignBasis030
import Stage7CClosure.SignColumns070009
import Stage7CClosure.SignColumns070010
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0222 : Job table070 :=
  ⟨radial0181, some columns070_037, values070% radial0181, 0, (0,0,1), 77021327903393818357037146, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0222 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0222 = true := by decide +kernel

def job070_0223 : Job table070 :=
  ⟨radial0182, some columns070_038, values070% radial0182, 0, (0,0,1), 97435887125943190573966950, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0223 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0223 = true := by decide +kernel

def job070_0224 : Job table070 :=
  ⟨radial0137, some columns070_039, values070% radial0137, 0, (0,0,1), 51181055347167300427952284, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0224 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0224 = true := by decide +kernel

def job070_0225 : Job table070 :=
  ⟨radial0095, some columns070_040, values070% radial0095, 0, (0,0,1), 84974594995318324589913702, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0225 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0225 = true := by decide +kernel

def job070_0226 : Job table070 :=
  ⟨radial0183, some columns070_041, values070% radial0183, 0, (0,0,1), 31125055599477382539397134, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0226 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0226 = true := by decide +kernel

def job070_0227 : Job table070 :=
  ⟨radial0107, some columns070_042, values070% radial0107, 0, (0,0,1), 60052010734068592621807206, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0227 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0227 = true := by decide +kernel


end Stage7C.Sign
