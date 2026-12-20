import Phase4AHorner
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
set_option maxRecDepth 10000
def treeB0 : Phase4AHorner := (Phase4AHorner.constant (2))
def treeB1 : Phase4AHorner := (Phase4AHorner.shift 2 2 (Phase4AHorner.constant 0) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-1)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-3)) (Phase4AHorner.constant (-2)))))
def treeB2 : Phase4AHorner := (Phase4AHorner.shift 4 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 2 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.constant (-2)))))
def treeB : List (Nat × Nat × Phase4AHorner) := [(0,0,treeB0),(2,0,treeB1),(3,0,treeB2)]
end RefinedBMV.AllNCubic.Interior.Phase4ASource
