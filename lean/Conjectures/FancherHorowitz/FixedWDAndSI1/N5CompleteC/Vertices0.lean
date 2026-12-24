import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c52 : Chart := ⟨five 1 2 3 4 0, three (0,2) (1,3) (0,0)⟩

def f52 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) 0)⟩,
   ⟨five 585 581 562 462 3087, (three 1 (-1) 0)⟩,
   ⟨five 590 581 561 466 3091, (three (-2) 1 0)⟩,
   ⟨five 590 581 567 466 3091, (three (-1) 2 0)⟩,
   ⟨five 590 581 567 467 3092, (three 1 1 0)⟩]

theorem valid52 : c52.Valid edges52 := by decide +kernel
theorem exposed52 : f52.all (fun f => f.check edges52 c52) = true := by decide +kernel

def c55 : Chart := ⟨five 1 2 4 0 3, three (0,2) (1,3) (0,0)⟩

def f55 : List Witness :=
  [⟨five 1985 1981 1936 2361 2611, (three (-1) (-1) 0)⟩,
   ⟨five 1985 1981 1937 2362 2612, (three 1 (-1) 0)⟩,
   ⟨five 1990 1981 1936 2366 2611, (three (-2) 1 0)⟩,
   ⟨five 1990 1981 1942 2366 2617, (three (-1) 2 0)⟩,
   ⟨five 1990 1981 1942 2367 2617, (three 1 1 0)⟩]

theorem valid55 : c55.Valid edges55 := by decide +kernel
theorem exposed55 : f55.all (fun f => f.check edges55 c55) = true := by decide +kernel

def c57 : Chart := ⟨five 1 2 4 4 0, three (0,2) (1,3) (0,0)⟩

def f57 : List Witness :=
  [⟨five 610 606 561 491 3111, (three (-1) (-1) 0)⟩,
   ⟨five 610 606 562 491 3112, (three 1 (-1) 0)⟩,
   ⟨five 615 606 561 491 3116, (three (-2) 1 0)⟩,
   ⟨five 615 606 567 491 3116, (three (-1) 2 0)⟩,
   ⟨five 615 606 567 491 3117, (three 1 1 0)⟩]

theorem valid57 : c57.Valid edges57 := by decide +kernel
theorem exposed57 : f57.all (fun f => f.check edges57 c57) = true := by decide +kernel

def c61 : Chart := ⟨five 1 2 3 0 1, three (0,2) (3,4) (0,0)⟩

def f61 : List Witness :=
  [⟨five 710 706 686 1086 3086, (three (-1) (-1) 0)⟩,
   ⟨five 710 706 687 1087 3087, (three 1 (-2) 0)⟩,
   ⟨five 710 1206 1186 1086 3086, (three (-1) 1 0)⟩,
   ⟨five 710 1207 687 1087 3087, (three 2 (-1) 0)⟩,
   ⟨five 710 1207 1187 1087 3087, (three 1 1 0)⟩]

theorem valid61 : c61.Valid edges61 := by decide +kernel
theorem exposed61 : f61.all (fun f => f.check edges61 c61) = true := by decide +kernel

def c63 : Chart := ⟨five 1 2 3 1 0, three (0,2) (3,4) (0,0)⟩

def f63 : List Witness :=
  [⟨five 585 206 186 461 3086, (three (-1) (-1) 0)⟩,
   ⟨five 585 581 561 461 3086, (three (-1) 1 0)⟩,
   ⟨five 585 581 562 462 3087, (three 1 2 0)⟩,
   ⟨five 585 207 187 462 3087, (three 1 (-1) 0)⟩,
   ⟨five 585 207 562 462 3087, (three 2 1 0)⟩]

theorem valid63 : c63.Valid edges63 := by decide +kernel
theorem exposed63 : f63.all (fun f => f.check edges63 c63) = true := by decide +kernel

def c65 : Chart := ⟨five 1 3 3 0 2, three (0,2) (1,4) (0,0)⟩

def f65 : List Witness :=
  [⟨five 1340 1331 1321 1716 2596, (three (-2) (-1) 0)⟩,
   ⟨five 1340 1331 1317 1716 2596, (three (-1) (-2) 0)⟩,
   ⟨five 1340 1331 1317 1717 2596, (three 1 (-1) 0)⟩,
   ⟨five 1345 1331 1321 1721 2596, (three (-1) 1 0)⟩,
   ⟨five 1345 1331 1322 1722 2596, (three 1 1 0)⟩]

theorem valid65 : c65.Valid edges65 := by decide +kernel
theorem exposed65 : f65.all (fun f => f.check edges65 c65) = true := by decide +kernel

def c113 : Chart := ⟨five 1 0 1 2 3, three (0,2) (0,3) (1,4)⟩

def f113 : List Witness :=
  [⟨five 2150 2156 2196 2296 2796, (three (-1) (-1) 0)⟩,
   ⟨five 2150 2156 2177 2296 2796, (three (-1) (-3) (-2))⟩,
   ⟨five 2150 2156 2177 2278 2796, (three (-1) (-2) (-3))⟩,
   ⟨five 2150 2156 2178 2278 2796, (three (-2) (-1) (-2))⟩,
   ⟨five 2150 2157 2177 2297 2797, (three 1 (-1) (-1))⟩,
   ⟨five 2150 2157 2177 2278 2797, (three 1 0 (-2))⟩,
   ⟨five 2150 2157 2197 2297 2797, (three 1 0 1)⟩,
   ⟨five 2150 2158 2178 2278 2798, (three 0 1 (-1))⟩,
   ⟨five 2150 2158 2198 2298 2798, (three 0 1 1)⟩]

theorem valid113 : c113.Valid edges113 := by decide +kernel
theorem exposed113 : f113.all (fun f => f.check edges113 c113) = true := by decide +kernel

def c116 : Chart := ⟨five 1 0 1 4 2, three (0,2) (0,3) (1,4)⟩

def f116 : List Witness :=
  [⟨five 1775 1781 1821 1653 3046, (three (-1) (-1) 0)⟩,
   ⟨five 1775 1781 1802 1653 3046, (three (-1) (-3) (-2))⟩,
   ⟨five 1775 1781 1802 1653 3028, (three (-1) (-2) (-3))⟩,
   ⟨five 1775 1781 1803 1653 3028, (three (-2) (-1) (-2))⟩,
   ⟨five 1775 1782 1802 1653 3047, (three 1 (-1) (-1))⟩,
   ⟨five 1775 1782 1802 1653 3028, (three 1 0 (-2))⟩,
   ⟨five 1775 1782 1822 1653 3047, (three 1 0 1)⟩,
   ⟨five 1775 1783 1803 1653 3028, (three 0 1 (-1))⟩,
   ⟨five 1775 1783 1823 1653 3048, (three 0 1 1)⟩]

theorem valid116 : c116.Valid edges116 := by decide +kernel
theorem exposed116 : f116.all (fun f => f.check edges116 c116) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
