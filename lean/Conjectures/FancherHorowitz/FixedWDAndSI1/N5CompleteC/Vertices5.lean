import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c281 : Chart := ⟨five 1 0 3 0 1, three (0,2) (2,4) (4,3)⟩

def f281 : List Witness :=
  [⟨five 700 706 677 1077 2602, (three 0 (-1) (-1))⟩,
   ⟨five 700 732 677 1077 2602, (three 2 (-1) (-1))⟩,
   ⟨five 1950 1956 1927 2327 2602, (three 0 (-1) 1)⟩,
   ⟨five 1950 732 1927 2327 2602, (three 3 (-1) 1)⟩,
   ⟨five 725 731 677 1077 2602, (three (-1) 1 (-2))⟩,
   ⟨five 725 731 677 2352 2602, (three (-1) 2 (-1))⟩,
   ⟨five 725 732 677 1077 2602, (three 1 1 (-2))⟩,
   ⟨five 725 732 677 2352 2602, (three 1 2 (-1))⟩,
   ⟨five 1975 1981 1927 2352 2602, (three 0 1 1)⟩,
   ⟨five 1975 732 1927 2352 2602, (three 2 1 1)⟩]

theorem valid281 : c281.Valid edges281 := by decide +kernel
theorem exposed281 : f281.all (fun f => f.check edges281 c281) = true := by decide +kernel

def c282 : Chart := ⟨five 1 0 3 1 1, three (0,2) (2,4) (3,4)⟩

def f282 : List Witness :=
  [⟨five 825 831 802 1077 3077, (three (-1) (-2) (-1))⟩,
   ⟨five 825 831 802 1077 2727, (three (-1) (-1) (-2))⟩,
   ⟨five 825 832 802 1077 3077, (three 1 (-2) (-1))⟩,
   ⟨five 825 832 802 1077 2727, (three 1 (-1) (-2))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 850 856 802 1077 2727, (three (-1) 1 (-1))⟩,
   ⟨five 850 857 802 1077 2727, (three 1 1 (-1))⟩,
   ⟨five 1225 1231 1177 1077 3102, (three (-1) 1 1)⟩,
   ⟨five 1225 1232 1177 1077 3102, (three 1 1 1)⟩]

theorem valid282 : c282.Valid edges282 := by decide +kernel
theorem exposed282 : f282.all (fun f => f.check edges282 c282) = true := by decide +kernel

def c285 : Chart := ⟨five 1 0 3 0 0, three (0,2) (3,4) (4,2)⟩

def f285 : List Witness :=
  [⟨five 75 81 52 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 1325 1331 1302 1702 3077, (three 0 (-1) 1)⟩,
   ⟨five 1325 1331 1802 1702 3077, (three 0 1 2)⟩,
   ⟨five 575 581 552 452 3077, (three 0 1 (-1))⟩,
   ⟨five 575 581 1802 1702 3077, (three 0 2 1)⟩]

theorem valid285 : c285.Valid edges285 := by decide +kernel
theorem exposed285 : f285.all (fun f => f.check edges285 c285) = true := by decide +kernel

def c286 : Chart := ⟨five 1 0 3 0 1, three (0,2) (3,4) (4,2)⟩

def f286 : List Witness :=
  [⟨five 700 706 677 1077 3077, (three 0 (-1) (-1))⟩,
   ⟨five 700 1207 677 1077 3077, (three 2 (-1) (-1))⟩,
   ⟨five 1325 1331 1302 1702 3077, (three 0 (-1) 1)⟩,
   ⟨five 1325 1331 1802 1702 3077, (three 0 1 2)⟩,
   ⟨five 1325 1207 1302 1702 3077, (three 3 (-1) 1)⟩,
   ⟨five 1325 1207 1802 1702 3077, (three 2 1 2)⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) 1 (-1))⟩,
   ⟨five 1200 1206 1802 1702 3077, (three (-1) 2 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 1 (-1))⟩,
   ⟨five 1200 1207 1802 1702 3077, (three 1 2 1)⟩]

theorem valid286 : c286.Valid edges286 := by decide +kernel
theorem exposed286 : f286.all (fun f => f.check edges286 c286) = true := by decide +kernel

def c287 : Chart := ⟨five 1 0 3 1 0, three (0,2) (3,4) (4,1)⟩

def f287 : List Witness :=
  [⟨five 200 206 177 452 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 200 207 177 452 3077, (three 1 (-1) (-1))⟩,
   ⟨five 825 831 802 1077 3077, (three (-1) (-1) 1)⟩,
   ⟨five 825 832 802 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 575 581 552 452 3077, (three 0 1 (-1))⟩,
   ⟨five 575 207 552 452 3077, (three 2 1 (-2))⟩,
   ⟨five 575 1207 552 452 3077, (three 2 2 (-1))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) 1 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 1 1)⟩]

theorem valid287 : c287.Valid edges287 := by decide +kernel
theorem exposed287 : f287.all (fun f => f.check edges287 c287) = true := by decide +kernel

def c288 : Chart := ⟨five 1 0 3 1 0, three (0,2) (3,4) (4,2)⟩

def f288 : List Witness :=
  [⟨five 200 206 177 452 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 200 207 177 452 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1450 1456 1427 1702 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1450 1456 1802 1702 3077, (three (-1) 1 2)⟩,
   ⟨five 1450 1457 1427 1702 3077, (three 1 (-1) 1)⟩,
   ⟨five 1450 1457 1802 1702 3077, (three 1 1 2)⟩,
   ⟨five 575 581 552 452 3077, (three 0 1 (-1))⟩,
   ⟨five 575 581 1802 1702 3077, (three 0 2 1)⟩,
   ⟨five 575 207 552 452 3077, (three 2 1 (-1))⟩,
   ⟨five 575 1457 1802 1702 3077, (three 2 2 1)⟩]

theorem valid288 : c288.Valid edges288 := by decide +kernel
theorem exposed288 : f288.all (fun f => f.check edges288 c288) = true := by decide +kernel

def c289 : Chart := ⟨five 1 0 3 1 1, three (0,2) (3,4) (4,2)⟩

def f289 : List Witness :=
  [⟨five 825 831 802 1077 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 825 832 802 1077 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1450 1456 1427 1702 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1450 1456 1802 1702 3077, (three (-1) 1 2)⟩,
   ⟨five 1450 1457 1427 1702 3077, (three 1 (-1) 1)⟩,
   ⟨five 1450 1457 1802 1702 3077, (three 1 1 2)⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) 1 (-1))⟩,
   ⟨five 1200 1206 1802 1702 3077, (three (-1) 2 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 1 (-1))⟩,
   ⟨five 1200 1207 1802 1702 3077, (three 1 2 1)⟩]

theorem valid289 : c289.Valid edges289 := by decide +kernel
theorem exposed289 : f289.all (fun f => f.check edges289 c289) = true := by decide +kernel

def c290 : Chart := ⟨five 1 2 3 0 0, three (0,2) (1,3) (2,4)⟩

def f290 : List Witness :=
  [⟨five 85 81 61 461 2611, (three (-1) (-1) (-1))⟩,
   ⟨five 85 81 62 462 2612, (three 1 (-1) (-1))⟩,
   ⟨five 110 106 61 461 2611, (three (-1) (-2) 1)⟩,
   ⟨five 110 106 61 491 2611, (three (-1) (-1) 2)⟩,
   ⟨five 110 106 62 491 2612, (three 1 (-1) 3)⟩,
   ⟨five 110 106 62 462 2612, (three 1 (-1) 1)⟩,
   ⟨five 90 81 61 466 2611, (three (-2) 1 (-1))⟩,
   ⟨five 90 81 67 466 2617, (three (-1) 2 (-1))⟩,
   ⟨five 90 81 67 467 2617, (three 1 1 (-1))⟩,
   ⟨five 115 106 61 491 2611, (three (-2) 1 1)⟩,
   ⟨five 115 106 67 491 2617, (three 0 1 1)⟩,
   ⟨five 115 106 67 467 2617, (three 2 1 1)⟩]

theorem valid290 : c290.Valid edges290 := by decide +kernel
theorem exposed290 : f290.all (fun f => f.check edges290 c290) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
