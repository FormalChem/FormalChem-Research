import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c135 : Chart := ⟨five 1 0 1 1 3, three (0,2) (0,3) (2,4)⟩

def f135 : List Witness :=
  [⟨five 2025 2031 2052 2352 2727, (three (-1) (-3) (-1))⟩,
   ⟨five 2025 2031 2052 2278 2727, (three (-1) (-1) (-1))⟩,
   ⟨five 2025 2032 2052 2352 2727, (three 1 (-1) (-1))⟩,
   ⟨five 2025 2032 2052 2278 2727, (three 1 0 (-2))⟩,
   ⟨five 2025 2033 2052 2278 2727, (three 0 1 (-1))⟩,
   ⟨five 2100 2106 2052 2352 2727, (three (-1) (-2) 1)⟩,
   ⟨five 2100 2106 2052 2353 2727, (three (-2) (-1) 1)⟩,
   ⟨five 2100 2107 2052 2352 2727, (three 1 0 1)⟩,
   ⟨five 2100 2108 2052 2353 2727, (three 0 1 1)⟩]

theorem valid135 : c135.Valid edges135 := by decide +kernel
theorem exposed135 : f135.all (fun f => f.check edges135 c135) = true := by decide +kernel

def c141 : Chart := ⟨five 1 0 1 4 1, three (0,2) (0,3) (2,4)⟩

def f141 : List Witness :=
  [⟨five 1150 1156 1177 1028 3102, (three (-1) (-3) (-1))⟩,
   ⟨five 1150 1156 1177 1028 3028, (three (-1) (-1) (-1))⟩,
   ⟨five 1150 1157 1177 1028 3102, (three 1 (-1) (-1))⟩,
   ⟨five 1150 1157 1177 1028 3028, (three 1 0 (-2))⟩,
   ⟨five 1150 1158 1177 1028 3028, (three 0 1 (-1))⟩,
   ⟨five 1225 1231 1177 1103 3102, (three (-1) (-2) 1)⟩,
   ⟨five 1225 1231 1177 1103 3103, (three (-2) (-1) 1)⟩,
   ⟨five 1225 1232 1177 1103 3102, (three 1 0 1)⟩,
   ⟨five 1225 1233 1177 1103 3103, (three 0 1 1)⟩]

theorem valid141 : c141.Valid edges141 := by decide +kernel
theorem exposed141 : f141.all (fun f => f.check edges141 c141) = true := by decide +kernel

def c144 : Chart := ⟨five 1 0 1 2 1, three (0,2) (0,3) (3,4)⟩

def f144 : List Witness :=
  [⟨five 900 906 927 1028 3028, (three (-1) (-2) (-1))⟩,
   ⟨five 900 906 928 1028 3028, (three (-2) (-1) (-1))⟩,
   ⟨five 900 907 927 1028 3028, (three 1 0 (-1))⟩,
   ⟨five 900 908 928 1028 3028, (three 0 1 (-1))⟩,
   ⟨five 1150 1156 1177 1028 3028, (three (-1) (-1) 1)⟩,
   ⟨five 1150 1156 928 1028 3028, (three (-3) (-1) 1)⟩,
   ⟨five 1150 1157 1177 1028 3028, (three 1 0 1)⟩,
   ⟨five 1150 1158 1177 1028 3028, (three 0 1 2)⟩,
   ⟨five 1150 1158 928 1028 3028, (three (-1) 1 1)⟩]

theorem valid144 : c144.Valid edges144 := by decide +kernel
theorem exposed144 : f144.all (fun f => f.check edges144 c144) = true := by decide +kernel

def c150 : Chart := ⟨five 1 0 1 4 1, three (0,2) (0,3) (4,2)⟩

def f150 : List Witness :=
  [⟨five 1150 1156 1177 1028 3028, (three (-1) (-1) (-1))⟩,
   ⟨five 1150 1156 1803 1028 3028, (three (-3) (-1) (-1))⟩,
   ⟨five 1150 1157 1177 1028 3028, (three 1 0 (-1))⟩,
   ⟨five 1150 1158 1177 1028 3028, (three 0 1 (-2))⟩,
   ⟨five 1150 1158 1803 1028 3028, (three (-1) 1 (-1))⟩,
   ⟨five 1775 1781 1802 1653 3028, (three (-1) (-2) 1)⟩,
   ⟨five 1775 1781 1803 1653 3028, (three (-2) (-1) 1)⟩,
   ⟨five 1775 1782 1802 1653 3028, (three 1 0 1)⟩,
   ⟨five 1775 1783 1803 1653 3028, (three 0 1 1)⟩]

theorem valid150 : c150.Valid edges150 := by decide +kernel
theorem exposed150 : f150.all (fun f => f.check edges150 c150) = true := by decide +kernel

def c155 : Chart := ⟨five 1 0 3 4 0, three (0,2) (0,3) (2,4)⟩

def f155 : List Witness :=
  [⟨five 575 581 552 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 575 581 552 453 3078, (three (-1) 0 (-1))⟩,
   ⟨five 600 606 552 452 3102, (three 0 (-2) 1)⟩,
   ⟨five 600 606 552 478 3102, (three 0 (-1) 2)⟩,
   ⟨five 600 606 552 478 3103, (three (-1) 0 1)⟩]

theorem valid155 : c155.Valid edges155 := by decide +kernel
theorem exposed155 : f155.all (fun f => f.check edges155 c155) = true := by decide +kernel

def c156 : Chart := ⟨five 1 0 3 4 1, three (0,2) (0,3) (2,4)⟩

def f156 : List Witness :=
  [⟨five 1200 1206 1177 1077 3077, (three (-1) (-2) (-1))⟩,
   ⟨five 1200 1206 1177 1078 3078, (three (-2) (-1) (-1))⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 0 (-1))⟩,
   ⟨five 1200 1208 1177 1078 3078, (three 0 1 (-1))⟩,
   ⟨five 1225 1231 1177 1077 3102, (three (-1) (-3) 1)⟩,
   ⟨five 1225 1231 1177 1103 3102, (three (-1) (-2) 2)⟩,
   ⟨five 1225 1231 1177 1103 3103, (three (-2) (-1) 1)⟩,
   ⟨five 1225 1232 1177 1077 3102, (three 1 (-1) 1)⟩,
   ⟨five 1225 1232 1177 1103 3102, (three 1 0 2)⟩,
   ⟨five 1225 1233 1177 1103 3103, (three 0 1 1)⟩]

theorem valid156 : c156.Valid edges156 := by decide +kernel
theorem exposed156 : f156.all (fun f => f.check edges156 c156) = true := by decide +kernel

def c158 : Chart := ⟨five 1 0 3 4 0, three (0,2) (0,3) (4,2)⟩

def f158 : List Witness :=
  [⟨five 575 581 552 452 3077, (three 0 (-1) (-1))⟩,
   ⟨five 575 581 552 453 3078, (three (-1) 0 (-2))⟩,
   ⟨five 575 581 1802 1702 3077, (three 0 (-1) 1)⟩,
   ⟨five 575 581 1803 453 3078, (three (-2) 0 (-1))⟩,
   ⟨five 575 581 1803 1703 3078, (three (-1) 0 1)⟩]

theorem valid158 : c158.Valid edges158 := by decide +kernel
theorem exposed158 : f158.all (fun f => f.check edges158 c158) = true := by decide +kernel

def c160 : Chart := ⟨five 1 0 3 4 1, three (0,2) (0,3) (4,2)⟩

def f160 : List Witness :=
  [⟨five 1200 1206 1177 1077 3077, (three (-1) (-2) (-1))⟩,
   ⟨five 1200 1206 1177 1078 3078, (three (-2) (-1) (-2))⟩,
   ⟨five 1200 1206 1802 1702 3077, (three (-1) (-2) 1)⟩,
   ⟨five 1200 1206 1803 1078 3078, (three (-3) (-1) (-1))⟩,
   ⟨five 1200 1206 1803 1703 3078, (three (-2) (-1) 1)⟩,
   ⟨five 1200 1207 1177 1077 3077, (three 1 0 (-1))⟩,
   ⟨five 1200 1207 1802 1702 3077, (three 1 0 1)⟩,
   ⟨five 1200 1208 1177 1078 3078, (three 0 1 (-2))⟩,
   ⟨five 1200 1208 1803 1078 3078, (three (-1) 1 (-1))⟩,
   ⟨five 1200 1208 1803 1703 3078, (three 0 1 1)⟩]

theorem valid160 : c160.Valid edges160 := by decide +kernel
theorem exposed160 : f160.all (fun f => f.check edges160 c160) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
