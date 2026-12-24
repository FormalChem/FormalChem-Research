import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c254 : Chart := ⟨five 1 0 3 4 0, three (0,2) (1,3) (4,2)⟩

def f254 : List Witness :=
  [⟨five 575 581 1816 466 3091, (three (-3) (-1) (-1))⟩,
   ⟨five 575 581 1816 1716 3091, (three (-2) (-1) 1)⟩,
   ⟨five 575 581 552 466 3091, (three (-2) (-1) (-2))⟩,
   ⟨five 575 581 552 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 575 581 1802 1702 3077, (three 0 (-1) 1)⟩,
   ⟨five 590 581 1816 466 3091, (three (-2) 1 (-1))⟩,
   ⟨five 590 581 1816 1716 3091, (three (-1) 1 1)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 1 (-2))⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 (-1))⟩,
   ⟨five 590 581 1817 1717 3092, (three 1 1 1)⟩]

theorem valid254 : c254.Valid edges254 := by decide +kernel
theorem exposed254 : f254.all (fun f => f.check edges254 c254) = true := by decide +kernel

def c256 : Chart := ⟨five 1 0 3 4 1, three (0,2) (1,3) (4,2)⟩

def f256 : List Witness :=
  [⟨five 1200 1206 1816 1091 3091, (three (-2) 0 (-1))⟩,
   ⟨five 1200 1206 1816 1716 3091, (three (-1) 0 1)⟩,
   ⟨five 1200 1206 1177 1091 3091, (three (-1) 0 (-2))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) (-2) (-1))⟩,
   ⟨five 1200 1206 1802 1702 3077, (three (-1) (-2) 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1200 1207 1177 1092 3092, (three 1 1 (-2))⟩,
   ⟨five 1200 1207 1802 1702 3077, (three 1 (-1) 1)⟩,
   ⟨five 1200 1207 1817 1092 3092, (three 1 2 (-1))⟩,
   ⟨five 1200 1207 1817 1717 3092, (three 1 1 1)⟩]

theorem valid256 : c256.Valid edges256 := by decide +kernel
theorem exposed256 : f256.all (fun f => f.check edges256 c256) = true := by decide +kernel

def c262 : Chart := ⟨five 1 0 1 0 1, three (0,2) (2,3) (3,4)⟩

def f262 : List Witness :=
  [⟨five 650 656 677 1077 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 650 657 677 1077 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1150 1156 1177 1077 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1150 1157 1177 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 700 706 677 1077 3077, (three 0 1 (-1))⟩,
   ⟨five 700 657 677 1077 3077, (three 2 1 (-2))⟩,
   ⟨five 700 1207 677 1077 3077, (three 2 2 (-1))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) 1 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 1 1)⟩]

theorem valid262 : c262.Valid edges262 := by decide +kernel
theorem exposed262 : f262.all (fun f => f.check edges262 c262) = true := by decide +kernel

def c265 : Chart := ⟨five 1 0 1 1 0, three (0,2) (2,3) (3,4)⟩

def f265 : List Witness :=
  [⟨five 150 156 177 452 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 150 157 177 452 3077, (three 1 (-1) (-1))⟩,
   ⟨five 525 531 552 452 3077, (three (-1) (-1) 1)⟩,
   ⟨five 525 532 552 452 3077, (three 1 (-1) 1)⟩,
   ⟨five 200 206 177 452 3077, (three (-1) 1 (-1))⟩,
   ⟨five 200 207 177 452 3077, (three 1 1 (-1))⟩,
   ⟨five 575 581 552 452 3077, (three 0 1 1)⟩,
   ⟨five 575 532 552 452 3077, (three 2 1 2)⟩,
   ⟨five 575 207 552 452 3077, (three 2 2 1)⟩]

theorem valid265 : c265.Valid edges265 := by decide +kernel
theorem exposed265 : f265.all (fun f => f.check edges265 c265) = true := by decide +kernel

def c269 : Chart := ⟨five 1 0 1 4 0, three (0,2) (2,3) (4,1)⟩

def f269 : List Witness :=
  [⟨five 525 531 552 452 3077, (three (-1) (-1) (-1))⟩,
   ⟨five 525 532 552 452 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1150 1156 1177 1077 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1150 1157 1177 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 575 581 552 452 3077, (three 0 1 (-1))⟩,
   ⟨five 575 532 552 452 3077, (three 2 1 (-2))⟩,
   ⟨five 575 1207 552 452 3077, (three 2 2 (-1))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) 1 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 1 1)⟩]

theorem valid269 : c269.Valid edges269 := by decide +kernel
theorem exposed269 : f269.all (fun f => f.check edges269 c269) = true := by decide +kernel

def c276 : Chart := ⟨five 1 0 3 0 1, three (0,2) (2,4) (3,1)⟩

def f276 : List Witness :=
  [⟨five 700 706 677 1077 2602, (three 0 (-1) (-1))⟩,
   ⟨five 700 832 677 1077 2602, (three 2 (-2) (-1))⟩,
   ⟨five 700 732 677 1077 2602, (three 2 (-1) (-2))⟩,
   ⟨five 825 831 802 1077 2727, (three (-1) (-1) 1)⟩,
   ⟨five 825 832 802 1077 2727, (three 1 (-1) 1)⟩,
   ⟨five 725 731 677 1077 2602, (three (-1) 1 (-1))⟩,
   ⟨five 725 732 677 1077 2602, (three 1 1 (-1))⟩,
   ⟨five 850 856 802 1077 2727, (three (-1) 1 1)⟩,
   ⟨five 850 857 802 1077 2727, (three 1 1 1)⟩]

theorem valid276 : c276.Valid edges276 := by decide +kernel
theorem exposed276 : f276.all (fun f => f.check edges276 c276) = true := by decide +kernel

def c279 : Chart := ⟨five 1 0 3 0 0, three (0,2) (2,4) (3,4)⟩

def f279 : List Witness :=
  [⟨five 75 81 52 452 3077, (three 0 (-2) (-1))⟩,
   ⟨five 75 81 52 452 2602, (three 0 (-1) (-2))⟩,
   ⟨five 575 581 552 452 3077, (three 0 (-1) 1)⟩,
   ⟨five 100 106 52 452 2602, (three 0 1 (-1))⟩,
   ⟨five 600 606 552 452 3102, (three 0 1 1)⟩]

theorem valid279 : c279.Valid edges279 := by decide +kernel
theorem exposed279 : f279.all (fun f => f.check edges279 c279) = true := by decide +kernel

def c280 : Chart := ⟨five 1 0 3 0 1, three (0,2) (2,4) (3,4)⟩

def f280 : List Witness :=
  [⟨five 700 706 677 1077 3077, (three 0 (-2) (-1))⟩,
   ⟨five 700 706 677 1077 2602, (three 0 (-1) (-2))⟩,
   ⟨five 700 1207 677 1077 3077, (three 2 (-2) (-1))⟩,
   ⟨five 700 732 677 1077 2602, (three 2 (-1) (-2))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) (-1) 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 725 731 677 1077 2602, (three (-1) 1 (-1))⟩,
   ⟨five 725 732 677 1077 2602, (three 1 1 (-1))⟩,
   ⟨five 1225 1231 1177 1077 3102, (three (-1) 1 1)⟩,
   ⟨five 1225 1232 1177 1077 3102, (three 1 1 1)⟩]

theorem valid280 : c280.Valid edges280 := by decide +kernel
theorem exposed280 : f280.all (fun f => f.check edges280 c280) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
