module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Leaf

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- li5_geometry_final.json, outer, split path 1.
def boxOuter : Li5Box := ⟨![350, 350, 350, 350, 350], ![700, 700, 700, 700, 700]⟩
def leafOuter : Li5Leaf where
  outer := true
  field := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
  distanceRows := []
  dipoleRows := []
  quadrupoleRows := []
  support := fun _ _ => .triangle
  lower := ![(17986446356699869/621292000000), (550023446321947/8848630000), (-2127621/3640), (-2127621/3640), (-2127621/3640)]

theorem li5_witness_outer : checkLi5Leaf boxOuter leafOuter = true := by decide +kernel

-- li5_geometry_final.json, triangle, split path 000010000000000.
def boxTriangle : Li5Box := ⟨![0, 0, 0, 0, 350], ![(175/4), (175/4), (175/2), (175/2), 700]⟩
def leafTriangle : Li5Leaf where
  outer := false
  field := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
  distanceRows := []
  dipoleRows := []
  quadrupoleRows := []
  support := fun _ _ => .triangle
  lower := ![(-1925800473615482899/401468999209470000), (-1233572979714888271/490399535027961000), (-65391631/479115), (-65391631/479115), (240422368103/692321175)]

theorem li5_witness_triangle : checkLi5Leaf boxTriangle leafTriangle = true := by decide +kernel

-- li5_geometry_final.json, p1_gram, split path 00000000000001000000001001.
def boxGram : Li5Box := ⟨![(175/64), (175/64), (175/16), (175/2), (175/2)], ![(175/32), (175/32), (175/8), 175, 175]⟩
def leafGram : Li5Leaf where
  outer := false
  field := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
  distanceRows := [![0, 0, (77427/500000), (5651/125000), (5651/125000)]]
  dipoleRows := []
  quadrupoleRows := []
  support i j := match i,j with
    | 2,3 => .gram (95649/500000) (25961593/1000000)
    | 2,4 => .gram (95649/500000) (25961593/1000000)
    | 3,4 => .gram (15863/125000) (16270093/500000)
    | _,_ => .triangle
  lower := ![(-166862157860223017/14433855744000000), (-33596799881794691/3289141954560000), (-15102092589566999759/930463528960000000), (2601512500590159262461724497/19081105857883521760000000), (2601512500590159262461724497/19081105857883521760000000)]

theorem li5_witness_p1_gram : checkLi5Leaf boxGram leafGram = true := by decide +kernel

-- li5_geometry_final.json, p12, split path 0000000000000000000000000000000000000000000000101100101.
def boxP12 : Li5Box := ⟨![(207/640), (525/512), (1225/1024), (1225/1024), (1225/1024)], ![(23/64), (1225/1024), (175/128), (175/128), (175/128)]⟩
def leafP12 : Li5Leaf where
  outer := false
  field := ⟨![(10769/2116), (824413/1200500), (14317/24500), (14317/24500), (14317/24500)], ![![0, (289/4000), (1/16), (1/16), (1/16)], ![(289/4000), 0, (747/2000), (747/2000), (747/2000)], ![(1/16), (747/2000), 0, (157/400), (157/400)], ![(1/16), (747/2000), (157/400), 0, (157/400)], ![(1/16), (747/2000), (157/400), (157/400), 0]], ![(-49/6000), (-103/500), (-89/400), (-89/400), (-89/400)]⟩
  distanceRows := []
  dipoleRows := []
  quadrupoleRows := [![(24/125), (883/2000), (211/500), (211/500), (211/500)]]
  support i j := match i,j with
    | 0,1 => .angular ⟨(539/125), (-11/1000), (-87/100), 1, (769433/1000000), (218213/250000)⟩
    | 0,2 => .angular ⟨(7537/2000), (747/2000), (-43/80), 1, (235083/250000), (167/160)⟩
    | 0,3 => .angular ⟨(7537/2000), (747/2000), (-43/80), 1, (235083/250000), (167/160)⟩
    | 0,4 => .angular ⟨(7537/2000), (747/2000), (-43/80), 1, (235083/250000), (167/160)⟩
    | 1,2 => .angular ⟨(1249/400), (359/4000), (23/250), (9/10), (560327/1000000), (133257/200000)⟩
    | 1,3 => .angular ⟨(1249/400), (359/4000), (23/250), (9/10), (560327/1000000), (133257/200000)⟩
    | 1,4 => .angular ⟨(1249/400), (359/4000), (23/250), (9/10), (560327/1000000), (133257/200000)⟩
    | 2,3 => .angular ⟨(47/16), (13/80), (13/80), (3/4), (36253/40000), (981737/1000000)⟩
    | 2,4 => .angular ⟨(47/16), (13/80), (13/80), (3/4), (36253/40000), (981737/1000000)⟩
    | 3,4 => .angular ⟨(47/16), (13/80), (13/80), (3/4), (36253/40000), (981737/1000000)⟩
    | _,_ => .triangle
  lower := ![(322553/1280000), (64534099/55296000), (8176441/4505600), (8176441/4505600), (8176441/4505600)]

theorem li5_witness_p12 : checkLi5Leaf boxP12 leafP12 = true := by decide +kernel

end AtomicIonization.LithiumDianion
