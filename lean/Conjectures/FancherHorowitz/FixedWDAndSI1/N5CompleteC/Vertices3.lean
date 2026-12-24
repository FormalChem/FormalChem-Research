import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c181 : Chart := ⟨five 1 2 4 4 0, three (0,2) (0,3) (4,1)⟩

def f181 : List Witness :=
  [⟨five 610 606 561 488 3111, (three (-1) (-1) (-1))⟩,
   ⟨five 610 606 561 488 3113, (three (-1) 1 (-2))⟩,
   ⟨five 610 606 562 488 3112, (three 1 0 (-2))⟩,
   ⟨five 610 606 562 488 3113, (three 1 2 (-3))⟩,
   ⟨five 610 1231 1186 488 3111, (three (-1) (-1) 1)⟩,
   ⟨five 610 1232 562 488 3112, (three 2 0 (-1))⟩,
   ⟨five 610 1232 1187 488 3112, (three 1 0 1)⟩,
   ⟨five 610 1233 562 488 3113, (three 2 3 (-2))⟩,
   ⟨five 610 1233 1188 488 3113, (three 0 1 0)⟩]

theorem valid181 : c181.Valid edges181 := by decide +kernel
theorem exposed181 : f181.all (fun f => f.check edges181 c181) = true := by decide +kernel

def c231 : Chart := ⟨five 1 0 1 0 3, three (0,2) (1,3) (2,4)⟩

def f231 : List Witness :=
  [⟨five 1900 1906 1927 2291 2602, (three (-1) (-1) (-1))⟩,
   ⟨five 1900 1906 1927 2352 2602, (three (-1) (-3) (-1))⟩,
   ⟨five 1900 1907 1927 2352 2602, (three 1 (-2) (-1))⟩,
   ⟨five 1900 1907 1927 2292 2602, (three 1 (-1) (-2))⟩,
   ⟨five 1975 1981 1927 2366 2602, (three (-2) (-1) 1)⟩,
   ⟨five 1975 1981 1927 2352 2602, (three 0 (-1) 1)⟩,
   ⟨five 1975 1907 1927 2352 2602, (three 2 (-1) 1)⟩,
   ⟨five 1915 1906 1942 2291 2617, (three (-1) 1 (-1))⟩,
   ⟨five 1915 1907 1942 2292 2617, (three 1 1 (-1))⟩,
   ⟨five 1990 1981 1942 2366 2617, (three (-1) 1 1)⟩,
   ⟨five 1990 1981 1942 2367 2617, (three 1 1 2)⟩,
   ⟨five 1990 1907 1942 2367 2617, (three 2 1 1)⟩]

theorem valid231 : c231.Valid edges231 := by decide +kernel
theorem exposed231 : f231.all (fun f => f.check edges231 c231) = true := by decide +kernel

def c236 : Chart := ⟨five 1 0 1 4 0, three (0,2) (1,3) (2,4)⟩

def f236 : List Witness :=
  [⟨five 525 531 552 416 3041, (three (-1) (-1) (-1))⟩,
   ⟨five 525 531 552 416 3102, (three (-1) (-3) (-1))⟩,
   ⟨five 525 532 552 417 3102, (three 1 (-2) (-1))⟩,
   ⟨five 525 532 552 417 3042, (three 1 (-1) (-2))⟩,
   ⟨five 600 606 552 491 3116, (three (-2) (-1) 1)⟩,
   ⟨five 600 606 552 491 3102, (three 0 (-1) 1)⟩,
   ⟨five 600 532 552 417 3102, (three 2 (-1) 1)⟩,
   ⟨five 540 531 567 416 3041, (three (-1) 1 (-1))⟩,
   ⟨five 540 532 567 417 3042, (three 1 1 (-1))⟩,
   ⟨five 615 606 567 491 3116, (three (-1) 1 1)⟩,
   ⟨five 615 606 567 491 3117, (three 1 1 2)⟩,
   ⟨five 615 532 567 417 3117, (three 2 1 1)⟩]

theorem valid236 : c236.Valid edges236 := by decide +kernel
theorem exposed236 : f236.all (fun f => f.check edges236 c236) = true := by decide +kernel

def c239 : Chart := ⟨five 1 0 1 2 0, three (0,2) (1,3) (3,4)⟩

def f239 : List Witness :=
  [⟨five 275 281 316 416 3041, (three (-1) 0 (-1))⟩,
   ⟨five 275 281 302 416 3041, (three (-1) (-2) (-1))⟩,
   ⟨five 275 282 302 417 3042, (three 1 (-1) (-1))⟩,
   ⟨five 275 282 317 417 3042, (three 1 1 (-2))⟩,
   ⟨five 525 531 316 416 3041, (three (-3) (-1) 1)⟩,
   ⟨five 525 531 552 416 3041, (three (-1) (-1) 1)⟩,
   ⟨five 525 532 552 417 3042, (three 1 (-1) 1)⟩,
   ⟨five 540 281 316 416 3041, (three (-1) 2 (-1))⟩,
   ⟨five 540 531 316 416 3041, (three (-2) 1 1)⟩,
   ⟨five 540 531 567 416 3041, (three (-1) 1 2)⟩,
   ⟨five 540 282 317 417 3042, (three 1 2 (-1))⟩,
   ⟨five 540 532 567 417 3042, (three 1 1 1)⟩]

theorem valid239 : c239.Valid edges239 := by decide +kernel
theorem exposed239 : f239.all (fun f => f.check edges239 c239) = true := by decide +kernel

def c244 : Chart := ⟨five 1 0 1 4 0, three (0,2) (1,3) (4,2)⟩

def f244 : List Witness :=
  [⟨five 525 531 1816 416 3041, (three (-3) (-1) (-1))⟩,
   ⟨five 525 531 552 416 3041, (three (-1) (-1) (-1))⟩,
   ⟨five 525 532 552 417 3042, (three 1 (-1) (-1))⟩,
   ⟨five 1775 1781 1816 1666 3041, (three (-1) 0 1)⟩,
   ⟨five 1775 1781 1802 1666 3041, (three (-1) (-2) 1)⟩,
   ⟨five 1775 1782 1802 1667 3042, (three 1 (-1) 1)⟩,
   ⟨five 1775 1782 1817 1667 3042, (three 1 1 2)⟩,
   ⟨five 540 531 1816 416 3041, (three (-2) 1 (-1))⟩,
   ⟨five 540 531 567 416 3041, (three (-1) 1 (-2))⟩,
   ⟨five 540 1781 1816 1666 3041, (three (-1) 2 1)⟩,
   ⟨five 540 532 567 417 3042, (three 1 1 (-1))⟩,
   ⟨five 540 1782 1817 1667 3042, (three 1 2 1)⟩]

theorem valid244 : c244.Valid edges244 := by decide +kernel
theorem exposed244 : f244.all (fun f => f.check edges244 c244) = true := by decide +kernel

def c251 : Chart := ⟨five 1 0 3 4 0, three (0,2) (1,3) (2,4)⟩

def f251 : List Witness :=
  [⟨five 575 581 552 466 3091, (three (-2) (-1) (-1))⟩,
   ⟨five 575 581 552 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 600 606 552 491 3116, (three (-2) (-1) 1)⟩,
   ⟨five 600 606 552 491 3102, (three 0 (-1) 2)⟩,
   ⟨five 600 606 552 452 3102, (three 0 (-2) 1)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 1 (-1))⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 (-1))⟩,
   ⟨five 615 606 567 491 3116, (three (-1) 1 1)⟩,
   ⟨five 615 606 567 491 3117, (three 1 1 2)⟩,
   ⟨five 615 606 567 467 3117, (three 2 1 1)⟩]

theorem valid251 : c251.Valid edges251 := by decide +kernel
theorem exposed251 : f251.all (fun f => f.check edges251 c251) = true := by decide +kernel

def c252 : Chart := ⟨five 1 0 3 4 1, three (0,2) (1,3) (2,4)⟩

def f252 : List Witness :=
  [⟨five 1200 1206 1177 1091 3091, (three (-1) 0 (-1))⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) (-2) (-1))⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 (-1) (-1))⟩,
   ⟨five 1200 1207 1177 1092 3092, (three 1 1 (-1))⟩,
   ⟨five 1225 1231 1177 1116 3116, (three (-1) 0 1)⟩,
   ⟨five 1225 1231 1177 1116 3102, (three (-1) (-2) 2)⟩,
   ⟨five 1225 1231 1177 1077 3102, (three (-1) (-3) 1)⟩,
   ⟨five 1225 1232 1177 1077 3102, (three 1 (-2) 1)⟩,
   ⟨five 1225 1232 1177 1117 3102, (three 1 (-1) 2)⟩,
   ⟨five 1225 1232 1177 1117 3117, (three 1 1 1)⟩]

theorem valid252 : c252.Valid edges252 := by decide +kernel
theorem exposed252 : f252.all (fun f => f.check edges252 c252) = true := by decide +kernel

def c253 : Chart := ⟨five 1 0 3 4 0, three (0,2) (1,3) (4,1)⟩

def f253 : List Witness :=
  [⟨five 575 581 552 466 3091, (three (-2) (-1) (-1))⟩,
   ⟨five 575 581 552 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 575 1207 552 452 3077, (three 2 (-1) (-1))⟩,
   ⟨five 1200 1206 1177 1091 3091, (three (-1) 0 1)⟩,
   ⟨five 1200 1206 1177 1077 3077, (three (-1) (-2) 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 (-1) 1)⟩,
   ⟨five 1200 1207 1177 1092 3092, (three 1 1 2)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 1 (-1))⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 (-2))⟩,
   ⟨five 590 1206 567 1091 3091, (three (-1) 2 1)⟩,
   ⟨five 590 1207 567 467 3092, (three 2 1 (-1))⟩,
   ⟨five 590 1207 567 1092 3092, (three 1 2 1)⟩]

theorem valid253 : c253.Valid edges253 := by decide +kernel
theorem exposed253 : f253.all (fun f => f.check edges253 c253) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
