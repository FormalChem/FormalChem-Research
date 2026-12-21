import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk20 : List Int := [col321, col322, col323, col324, col325, col326, col327, col328, col329, col330, col331, col332, col333, col334, col335, col336]
theorem chunkSum20 : (colsChunk20.map colL1).sum = 53248886112175290694 := by decide +kernel

end Stage8Universal.D512
