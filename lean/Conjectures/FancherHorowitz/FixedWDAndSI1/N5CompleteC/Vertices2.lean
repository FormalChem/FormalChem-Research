import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Catalogue
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Families

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def c171 : Chart := ⟨five 1 2 3 1 0, three (0,2) (0,3) (1,4)⟩

def f171 : List Witness :=
  [⟨five 220 206 186 461 2721, (three (-1) (-1) 0)⟩,
   ⟨five 220 206 186 473 2721, (three (-3) (-1) 2)⟩,
   ⟨five 220 206 197 472 2721, (three (-1) (-2) 2)⟩,
   ⟨five 220 206 197 473 2721, (three (-2) (-1) 3)⟩,
   ⟨five 220 207 187 462 2722, (three 1 0 (-1))⟩,
   ⟨five 220 207 197 472 2722, (three 1 0 1)⟩,
   ⟨five 220 208 197 473 2723, (three 0 1 2)⟩,
   ⟨five 220 208 188 463 2723, (three 0 1 (-1))⟩,
   ⟨five 220 208 188 473 2723, (three (-1) 1 1)⟩]

theorem valid171 : c171.Valid edges171 := by decide +kernel
theorem exposed171 : f171.all (fun f => f.check edges171 c171) = true := by decide +kernel

def c172 : Chart := ⟨five 1 2 3 4 0, three (0,2) (0,3) (1,4)⟩

def f172 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 585 581 561 463 3088, (three (-1) 1 (-1))⟩,
   ⟨five 585 581 562 462 3087, (three 1 0 (-1))⟩,
   ⟨five 585 581 562 463 3088, (three 1 2 (-1))⟩,
   ⟨five 595 581 561 461 3096, (three (-2) (-2) 1)⟩,
   ⟨five 595 581 561 473 3096, (three (-3) (-1) 2)⟩,
   ⟨five 595 581 561 473 3098, (three (-2) 1 1)⟩,
   ⟨five 595 581 572 472 3096, (three (-1) (-2) 2)⟩,
   ⟨five 595 581 572 472 3097, (three 1 0 1)⟩,
   ⟨five 595 581 572 473 3096, (three (-2) (-1) 3)⟩,
   ⟨five 595 581 572 473 3098, (three 0 1 1)⟩]

theorem valid172 : c172.Valid edges172 := by decide +kernel
theorem exposed172 : f172.all (fun f => f.check edges172 c172) = true := by decide +kernel

def c173 : Chart := ⟨five 1 2 4 1 0, three (0,2) (0,3) (1,4)⟩

def f173 : List Witness :=
  [⟨five 235 231 186 488 2736, (three (-1) (-1) (-1))⟩,
   ⟨five 235 231 187 488 2737, (three 1 (-1) (-1))⟩,
   ⟨five 235 233 187 488 2737, (three 2 1 (-1))⟩,
   ⟨five 235 233 188 488 2738, (three 0 1 (-1))⟩,
   ⟨five 245 231 186 498 2746, (three (-2) (-1) 1)⟩,
   ⟨five 245 231 197 498 2746, (three (-1) (-1) 2)⟩,
   ⟨five 245 231 197 498 2747, (three 1 (-1) 1)⟩,
   ⟨five 245 233 197 498 2747, (three 2 1 1)⟩,
   ⟨five 245 233 197 498 2748, (three 0 1 2)⟩,
   ⟨five 245 233 188 498 2748, (three (-1) 1 1)⟩]

theorem valid173 : c173.Valid edges173 := by decide +kernel
theorem exposed173 : f173.all (fun f => f.check edges173 c173) = true := by decide +kernel

def c174 : Chart := ⟨five 1 2 4 2 0, three (0,2) (0,3) (1,4)⟩

def f174 : List Witness :=
  [⟨five 360 356 311 488 2861, (three (-1) (-1) (-1))⟩,
   ⟨five 360 356 312 488 2862, (three 1 0 (-1))⟩,
   ⟨five 360 356 313 488 2863, (three 0 1 (-1))⟩,
   ⟨five 370 356 311 498 2871, (three (-2) (-2) 1)⟩,
   ⟨five 370 356 322 498 2871, (three (-1) (-2) 2)⟩,
   ⟨five 370 356 322 498 2872, (three 1 0 1)⟩,
   ⟨five 370 356 323 498 2871, (three (-2) (-1) 2)⟩,
   ⟨five 370 356 323 498 2873, (three 0 1 1)⟩]

theorem valid174 : c174.Valid edges174 := by decide +kernel
theorem exposed174 : f174.all (fun f => f.check edges174 c174) = true := by decide +kernel

def c175 : Chart := ⟨five 1 2 4 4 0, three (0,2) (0,3) (1,4)⟩

def f175 : List Witness :=
  [⟨five 610 606 561 488 3111, (three (-1) (-1) (-1))⟩,
   ⟨five 610 606 561 488 3113, (three (-1) 1 (-1))⟩,
   ⟨five 610 606 562 488 3112, (three 1 0 (-1))⟩,
   ⟨five 610 606 562 488 3113, (three 1 2 (-1))⟩,
   ⟨five 620 606 561 498 3121, (three (-2) (-1) 1)⟩,
   ⟨five 620 606 561 498 3123, (three (-2) 1 1)⟩,
   ⟨five 620 606 572 498 3121, (three (-1) (-1) 2)⟩,
   ⟨five 620 606 572 498 3122, (three 1 0 1)⟩,
   ⟨five 620 606 572 498 3123, (three 0 1 1)⟩]

theorem valid175 : c175.Valid edges175 := by decide +kernel
theorem exposed175 : f175.all (fun f => f.check edges175 c175) = true := by decide +kernel

def c176 : Chart := ⟨five 1 2 3 4 0, three (0,2) (0,3) (4,1)⟩

def f176 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 585 581 561 463 3088, (three (-1) 1 (-2))⟩,
   ⟨five 585 581 562 462 3087, (three 1 0 (-2))⟩,
   ⟨five 585 581 562 463 3088, (three 1 2 (-3))⟩,
   ⟨five 585 1206 1186 1086 3086, (three (-1) (-1) 1)⟩,
   ⟨five 585 1207 562 462 3087, (three 2 0 (-1))⟩,
   ⟨five 585 1207 1187 1087 3087, (three 1 0 1)⟩,
   ⟨five 585 1208 562 463 3088, (three 2 3 (-2))⟩,
   ⟨five 585 1208 1188 463 3088, (three 0 2 (-1))⟩,
   ⟨five 585 1208 1188 1088 3088, (three 0 1 1)⟩]

theorem valid176 : c176.Valid edges176 := by decide +kernel
theorem exposed176 : f176.all (fun f => f.check edges176 c176) = true := by decide +kernel

def c177 : Chart := ⟨five 1 2 3 4 0, three (0,2) (0,3) (4,2)⟩

def f177 : List Witness :=
  [⟨five 585 581 561 461 3086, (three (-1) (-1) (-1))⟩,
   ⟨five 585 581 561 463 3088, (three (-1) 1 (-2))⟩,
   ⟨five 585 581 1811 1711 3086, (three (-1) (-1) 1)⟩,
   ⟨five 585 581 562 462 3087, (three 1 0 (-1))⟩,
   ⟨five 585 581 562 463 3088, (three 1 2 (-2))⟩,
   ⟨five 585 581 1812 1712 3087, (three 1 0 1)⟩,
   ⟨five 585 581 1813 463 3088, (three 0 2 (-1))⟩,
   ⟨five 585 581 1813 1713 3088, (three 0 1 1)⟩]

theorem valid177 : c177.Valid edges177 := by decide +kernel
theorem exposed177 : f177.all (fun f => f.check edges177 c177) = true := by decide +kernel

def c179 : Chart := ⟨five 1 2 4 2 0, three (0,2) (0,3) (4,1)⟩

def f179 : List Witness :=
  [⟨five 360 356 311 488 2861, (three (-1) (-1) (-1))⟩,
   ⟨five 360 356 312 488 2862, (three 1 0 (-2))⟩,
   ⟨five 360 356 313 488 2863, (three 0 1 (-2))⟩,
   ⟨five 360 981 936 488 2861, (three (-1) (-1) 1)⟩,
   ⟨five 360 982 312 488 2862, (three 2 0 (-1))⟩,
   ⟨five 360 982 937 488 2862, (three 1 0 1)⟩,
   ⟨five 360 983 313 488 2863, (three 0 2 (-1))⟩,
   ⟨five 360 983 938 488 2863, (three 0 1 1)⟩]

theorem valid179 : c179.Valid edges179 := by decide +kernel
theorem exposed179 : f179.all (fun f => f.check edges179 c179) = true := by decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
