import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c300 : Chart := ⟨five 1 2 4 0 1, three (0,2) (1,3) (3,4)⟩

def f300 : List Witness :=
  [⟨five 740 731 686 1116 2611, (three (-1) 0 (-1))⟩,
   ⟨five 740 731 686 1116 3116, (three (-3) 2 (-1))⟩,
   ⟨five 740 731 692 1116 3116, (three (-2) 3 (-1))⟩,
   ⟨five 740 731 692 1116 2617, (three (-1) 2 (-2))⟩,
   ⟨five 740 1231 1186 1116 3111, (three (-1) (-1) 1)⟩,
   ⟨five 740 1231 1186 1116 3116, (three (-1) 1 1)⟩,
   ⟨five 740 1231 692 1116 3116, (three (-1) 3 1)⟩,
   ⟨five 740 732 687 1117 2612, (three 1 (-1) (-1))⟩,
   ⟨five 740 732 692 1117 2617, (three 1 1 (-1))⟩,
   ⟨five 740 1232 1187 1117 3112, (three 1 (-1) 1)⟩,
   ⟨five 740 1232 1187 1117 3117, (three 1 1 2)⟩,
   ⟨five 740 1232 692 1117 3117, (three 1 2 1)⟩]

theorem valid300 : c300.Valid edges300 := by decide +kernel
theorem exposed300 : f300.all (fun f => f.check edges300 c300) = true := by decide +kernel

def c301 : Chart := ⟨five 1 2 4 0 0, three (0,2) (1,3) (4,3)⟩

def f301 : List Witness :=
  [⟨five 110 106 61 2361 2611, (three (-1) (-2) (-1))⟩,
   ⟨five 110 106 61 491 2611, (three (-1) (-1) (-2))⟩,
   ⟨five 110 106 62 491 2612, (three 1 (-1) (-3))⟩,
   ⟨five 110 106 62 2362 2612, (three 1 (-1) (-1))⟩,
   ⟨five 1985 1981 1936 2361 2611, (three (-1) (-1) 1)⟩,
   ⟨five 1985 1981 1937 2362 2612, (three 1 (-1) 1)⟩,
   ⟨five 115 106 61 491 2611, (three (-2) 1 (-1))⟩,
   ⟨five 115 106 67 491 2617, (three 0 1 (-1))⟩,
   ⟨five 115 106 67 2367 2617, (three 2 1 (-1))⟩,
   ⟨five 1990 1981 1936 2366 2611, (three (-2) 1 1)⟩,
   ⟨five 1990 1981 1942 2366 2617, (three (-1) 2 1)⟩,
   ⟨five 1990 1981 1942 2367 2617, (three 1 1 1)⟩]

theorem valid301 : c301.Valid edges301 := by decide +kernel
theorem exposed301 : f301.all (fun f => f.check edges301 c301) = true := by decide +kernel

def c302 : Chart := ⟨five 1 2 4 0 1, three (0,2) (1,3) (4,3)⟩

def f302 : List Witness :=
  [⟨five 1985 731 686 2361 2611, (three (-1) (-2) (-1))⟩,
   ⟨five 1985 1981 1936 2361 2611, (three (-1) (-1) 1)⟩,
   ⟨five 1985 1981 1937 2362 2612, (three 1 (-1) 2)⟩,
   ⟨five 1985 732 687 2362 2612, (three 1 (-2) (-1))⟩,
   ⟨five 1985 732 1937 2362 2612, (three 2 (-1) 1)⟩,
   ⟨five 740 731 686 1116 2611, (three (-1) 0 (-1))⟩,
   ⟨five 740 731 692 1116 2617, (three (-1) 2 (-1))⟩,
   ⟨five 740 732 687 1117 2612, (three 1 (-1) (-2))⟩,
   ⟨five 740 732 692 1117 2617, (three 1 1 (-1))⟩,
   ⟨five 1990 1981 1936 2366 2611, (three (-2) 1 1)⟩,
   ⟨five 1990 1981 1942 2366 2617, (three (-1) 2 1)⟩,
   ⟨five 1990 1981 1942 2367 2617, (three 1 1 2)⟩,
   ⟨five 1990 732 1942 2367 2617, (three 2 1 1)⟩]

theorem valid302 : c302.Valid edges302 := by decide +kernel
theorem exposed302 : f302.all (fun f => f.check edges302 c302) = true := by decide +kernel

def c303 : Chart := ⟨five 1 2 4 2 0, three (0,2) (1,3) (4,3)⟩

def f303 : List Witness :=
  [⟨five 360 356 311 2361 2861, (three (-1) (-2) (-1))⟩,
   ⟨five 360 356 311 491 2861, (three (-1) (-1) (-2))⟩,
   ⟨five 360 356 2186 2361 2861, (three (-1) (-1) 1)⟩,
   ⟨five 360 356 312 491 2862, (three 1 (-1) (-3))⟩,
   ⟨five 360 356 312 2362 2862, (three 1 (-1) (-1))⟩,
   ⟨five 360 356 2187 2362 2862, (three 1 (-1) 1)⟩,
   ⟨five 365 356 316 491 2866, (three (-1) 1 (-1))⟩,
   ⟨five 365 356 2191 2366 2866, (three (-1) 1 1)⟩,
   ⟨five 365 356 317 491 2867, (three 1 1 (-2))⟩,
   ⟨five 365 356 317 2367 2867, (three 2 1 (-1))⟩,
   ⟨five 365 356 2192 2367 2867, (three 1 1 1)⟩]

theorem valid303 : c303.Valid edges303 := by decide +kernel
theorem exposed303 : f303.all (fun f => f.check edges303 c303) = true := by decide +kernel

def c304 : Chart := ⟨five 1 2 3 0 1, three (0,2) (3,4) (4,2)⟩

def f304 : List Witness :=
  [⟨five 710 706 686 1086 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 710 706 687 1087 3087, (three 1 (-2) (-1))⟩,
   ⟨five 710 1206 1186 1086 3086, (three (-1) 1 (-1))⟩,
   ⟨five 710 1207 687 1087 3087, (three 2 (-1) (-1))⟩,
   ⟨five 710 1207 1187 1087 3087, (three 1 1 (-1))⟩,
   ⟨five 1335 1331 1311 1711 3086, (three (-1) (-1) 1)⟩,
   ⟨five 1335 1331 1811 1711 3086, (three (-1) 1 2)⟩,
   ⟨five 1335 1331 1312 1712 3087, (three 1 (-1) 1)⟩,
   ⟨five 1335 1331 1812 1712 3087, (three 1 1 3)⟩,
   ⟨five 1335 1206 1811 1711 3086, (three (-1) 2 1)⟩,
   ⟨five 1335 1207 1312 1712 3087, (three 3 (-1) 1)⟩,
   ⟨five 1335 1207 1812 1712 3087, (three 1 1 1)⟩]

theorem valid304 : c304.Valid edges304 := by decide +kernel
theorem exposed304 : f304.all (fun f => f.check edges304 c304) = true := by decide +kernel

def c305 : Chart := ⟨five 1 3 3 0 0, three (0,2) (1,4) (2,4)⟩

def f305 : List Witness :=
  [⟨five 90 81 67 466 2596, (three (-1) (-1) (-1))⟩,
   ⟨five 90 81 67 466 2617, (three (-1) (-3) (-1))⟩,
   ⟨five 90 81 67 467 2596, (three 1 (-1) (-3))⟩,
   ⟨five 90 81 67 467 2617, (three 1 (-1) (-1))⟩,
   ⟨five 115 106 67 491 2621, (three (-2) (-1) 1)⟩,
   ⟨five 115 106 67 491 2617, (three 0 (-1) 1)⟩,
   ⟨five 115 106 67 467 2617, (three 2 (-1) 1)⟩,
   ⟨five 95 81 72 466 2596, (three (-2) 1 (-1))⟩,
   ⟨five 95 81 72 472 2596, (three 0 1 (-1))⟩,
   ⟨five 95 81 72 472 2622, (three 2 1 (-1))⟩,
   ⟨five 120 106 72 491 2621, (three (-1) 1 1)⟩,
   ⟨five 120 106 72 491 2622, (three 1 1 3)⟩,
   ⟨five 120 106 72 472 2621, (three (-1) 3 1)⟩,
   ⟨five 120 106 72 472 2622, (three 1 1 1)⟩]

theorem valid305 : c305.Valid edges305 := by decide +kernel
theorem exposed305 : f305.all (fun f => f.check edges305 c305) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
