import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c291 : Chart := ⟨five 1 2 3 0 1, three (0,2) (1,3) (2,4)⟩

def f291 : List Witness :=
  [⟨five 710 706 686 1086 2611, (three (-1) (-1) (-1))⟩,
   ⟨five 710 706 687 1087 2612, (three 1 (-1) (-2))⟩,
   ⟨five 710 731 686 1086 2611, (three (-1) (-2) 1)⟩,
   ⟨five 710 732 687 1087 2612, (three 1 (-1) 0)⟩,
   ⟨five 715 706 686 1091 2611, (three (-2) 1 (-1))⟩,
   ⟨five 715 706 692 1091 2617, (three (-1) 2 (-1))⟩,
   ⟨five 715 706 692 1092 2617, (three 1 1 (-2))⟩,
   ⟨five 715 732 692 1092 2617, (three 2 1 (-1))⟩,
   ⟨five 740 731 686 1116 2611, (three (-1) 0 1)⟩,
   ⟨five 740 731 692 1116 2617, (three (-1) 2 1)⟩,
   ⟨five 740 732 687 1117 2612, (three 1 (-1) 2)⟩,
   ⟨five 740 732 692 1117 2617, (three 1 1 1)⟩]

theorem valid291 : c291.Valid edges291 := by decide +kernel
theorem exposed291 : f291.all (fun f => f.check edges291 c291) = true := by decide +kernel

def c292 : Chart := ⟨five 1 2 3 0 3, three (0,2) (1,3) (2,4)⟩

def f292 : List Witness :=
  [⟨five 1960 1956 1936 2336 2611, (three (-1) (-1) (-1))⟩,
   ⟨five 1960 1956 1937 2337 2612, (three 1 (-1) (-1))⟩,
   ⟨five 1985 1981 1936 2361 2611, (three (-1) (-1) 1)⟩,
   ⟨five 1985 1981 1937 2362 2612, (three 1 (-1) 1)⟩,
   ⟨five 1965 1956 1936 2341 2611, (three (-2) 1 (-1))⟩,
   ⟨five 1965 1956 1942 2341 2617, (three (-1) 2 (-1))⟩,
   ⟨five 1965 1956 1942 2342 2617, (three 1 1 (-1))⟩,
   ⟨five 1990 1981 1936 2366 2611, (three (-2) 1 1)⟩,
   ⟨five 1990 1981 1942 2366 2617, (three (-1) 2 1)⟩,
   ⟨five 1990 1981 1942 2367 2617, (three 1 1 1)⟩]

theorem valid292 : c292.Valid edges292 := by decide +kernel
theorem exposed292 : f292.all (fun f => f.check edges292 c292) = true := by decide +kernel

def c293 : Chart := ⟨five 1 2 3 4 0, three (0,2) (1,3) (2,4)⟩

def f293 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 585 581 562 462 3087, (three 1 (-1) (-1))⟩,
   ⟨five 610 606 561 461 3111, (three (-1) (-2) 1)⟩,
   ⟨five 610 606 561 491 3111, (three (-1) (-1) 2)⟩,
   ⟨five 610 606 562 491 3112, (three 1 (-1) 3)⟩,
   ⟨five 610 606 562 462 3112, (three 1 (-1) 1)⟩,
   ⟨five 590 581 561 466 3091, (three (-2) 1 (-1))⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 2 (-1))⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 (-1))⟩,
   ⟨five 615 606 561 491 3116, (three (-2) 1 1)⟩,
   ⟨five 615 606 567 491 3116, (three (-1) 2 1)⟩,
   ⟨five 615 606 567 491 3117, (three 1 1 2)⟩,
   ⟨five 615 606 567 467 3117, (three 2 1 1)⟩]

theorem valid293 : c293.Valid edges293 := by decide +kernel
theorem exposed293 : f293.all (fun f => f.check edges293 c293) = true := by decide +kernel

def c294 : Chart := ⟨five 1 2 3 0 0, three (0,2) (1,3) (3,4)⟩

def f294 : List Witness :=
  [⟨five 85 81 61 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 85 81 62 462 3087, (three 1 (-1) (-1))⟩,
   ⟨five 585 581 561 461 3086, (three (-1) (-1) 1)⟩,
   ⟨five 585 581 562 462 3087, (three 1 (-1) 1)⟩,
   ⟨five 90 81 61 466 3091, (three (-2) 1 (-1))⟩,
   ⟨five 90 81 67 466 3091, (three (-1) 2 (-1))⟩,
   ⟨five 90 81 67 467 3092, (three 1 1 (-1))⟩,
   ⟨five 590 581 561 466 3091, (three (-2) 1 1)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 2 1)⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 1)⟩]

theorem valid294 : c294.Valid edges294 := by decide +kernel
theorem exposed294 : f294.all (fun f => f.check edges294 c294) = true := by decide +kernel

def c295 : Chart := ⟨five 1 2 3 0 1, three (0,2) (1,3) (3,4)⟩

def f295 : List Witness :=
  [⟨five 710 706 686 1086 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 710 706 687 1087 3087, (three 1 (-1) (-2))⟩,
   ⟨five 710 1206 1186 1086 3086, (three (-1) (-1) 1)⟩,
   ⟨five 710 1207 687 1087 3087, (three 2 (-1) (-1))⟩,
   ⟨five 710 1207 1187 1087 3087, (three 1 (-1) 1)⟩,
   ⟨five 715 706 686 1091 3091, (three (-2) 1 (-1))⟩,
   ⟨five 715 706 692 1091 3091, (three (-1) 2 (-1))⟩,
   ⟨five 715 706 692 1092 3092, (three 1 1 (-2))⟩,
   ⟨five 715 1206 1186 1091 3091, (three (-1) 1 1)⟩,
   ⟨five 715 1206 692 1091 3091, (three (-1) 3 1)⟩,
   ⟨five 715 1207 1187 1092 3092, (three 1 1 2)⟩,
   ⟨five 715 1207 692 1092 3092, (three 1 1 0)⟩]

theorem valid295 : c295.Valid edges295 := by decide +kernel
theorem exposed295 : f295.all (fun f => f.check edges295 c295) = true := by decide +kernel

def c296 : Chart := ⟨five 1 2 3 0 2, three (0,2) (1,3) (3,4)⟩

def f296 : List Witness :=
  [⟨five 1335 1331 1311 1711 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 1335 1331 1811 1711 3086, (three (-1) (-1) 1)⟩,
   ⟨five 1335 1331 1312 1712 3087, (three 1 (-1) (-1))⟩,
   ⟨five 1335 1331 1812 1712 3087, (three 1 (-1) 1)⟩,
   ⟨five 1340 1331 1311 1716 3091, (three (-2) 1 (-2))⟩,
   ⟨five 1340 1331 1816 1716 3091, (three (-1) 1 0)⟩,
   ⟨five 1340 1331 1317 1716 3091, (three (-1) 2 (-2))⟩,
   ⟨five 1340 1331 1317 1717 3092, (three 1 1 (-1))⟩,
   ⟨five 1340 1331 1817 1717 3092, (three 1 1 1)⟩]

theorem valid296 : c296.Valid edges296 := by decide +kernel
theorem exposed296 : f296.all (fun f => f.check edges296 c296) = true := by decide +kernel

def c297 : Chart := ⟨five 1 2 3 4 0, three (0,2) (1,3) (4,2)⟩

def f297 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 585 581 1811 1711 3086, (three (-1) (-1) 1)⟩,
   ⟨five 585 581 562 462 3087, (three 1 (-1) (-1))⟩,
   ⟨five 585 581 1812 1712 3087, (three 1 (-1) 1)⟩,
   ⟨five 590 581 561 466 3091, (three (-2) 1 (-2))⟩,
   ⟨five 590 581 1816 466 3091, (three (-2) 2 (-1))⟩,
   ⟨five 590 581 1816 1716 3091, (three (-1) 1 1)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 2 (-2))⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 (-1))⟩,
   ⟨five 590 581 1817 1717 3092, (three 1 1 1)⟩]

theorem valid297 : c297.Valid edges297 := by decide +kernel
theorem exposed297 : f297.all (fun f => f.check edges297 c297) = true := by decide +kernel

def c299 : Chart := ⟨five 1 2 4 0 0, three (0,2) (1,3) (3,4)⟩

def f299 : List Witness :=
  [⟨five 110 106 61 491 2611, (three (-1) (-1) (-1))⟩,
   ⟨five 110 106 62 491 2612, (three 1 (-1) (-1))⟩,
   ⟨five 610 606 561 491 3111, (three (-1) (-1) 1)⟩,
   ⟨five 610 606 562 491 3112, (three 1 (-1) 1)⟩,
   ⟨five 115 106 61 491 2611, (three (-2) 1 (-2))⟩,
   ⟨five 115 106 61 491 3116, (three (-3) 2 (-1))⟩,
   ⟨five 115 106 67 491 3116, (three (-2) 3 (-1))⟩,
   ⟨five 115 106 67 491 2617, (three 0 1 (-1))⟩,
   ⟨five 615 606 561 491 3116, (three (-2) 1 1)⟩,
   ⟨five 615 606 567 491 3116, (three (-1) 2 1)⟩,
   ⟨five 615 606 567 491 3117, (three 1 1 1)⟩]

theorem valid299 : c299.Valid edges299 := by decide +kernel
theorem exposed299 : f299.all (fun f => f.check edges299 c299) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
