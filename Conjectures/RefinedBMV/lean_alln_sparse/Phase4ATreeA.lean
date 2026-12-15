import Phase4AHorner
namespace RefinedBMV.AllNCubic.Interior.Phase4ASource
set_option maxRecDepth 10000
def treeA0 : Phase4AHorner := (Phase4AHorner.constant (2))
def treeA1 : Phase4AHorner := (Phase4AHorner.shift 4 1 (Phase4AHorner.shift 2 2 (Phase4AHorner.constant 0) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-1)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-3)) (Phase4AHorner.constant (-2))))) (Phase4AHorner.shift 4 1 (Phase4AHorner.shift 2 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 1 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-6)) (Phase4AHorner.constant (-4)))))) (Phase4AHorner.shift 1 2 (Phase4AHorner.constant 0) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-1)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-3)) (Phase4AHorner.constant (-2)))))))
def treeA2 : Phase4AHorner := (Phase4AHorner.shift 4 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 4 1 (Phase4AHorner.shift 3 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 2 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.constant (-2))))) (Phase4AHorner.shift 3 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 1 1 (Phase4AHorner.constant 0) (Phase4AHorner.shift 0 1 (Phase4AHorner.constant (-2)) (Phase4AHorner.constant (-2)))))))
def treeA : List (Nat × Nat × Phase4AHorner) := [(0,0,treeA0),(2,2,treeA1),(3,3,treeA2)]
end RefinedBMV.AllNCubic.Interior.Phase4ASource
