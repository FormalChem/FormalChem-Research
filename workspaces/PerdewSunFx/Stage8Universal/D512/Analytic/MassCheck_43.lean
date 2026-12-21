import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk43 : List Int := [col689, col690, col691, col692, col693, col694, col695, col696, col697, col698, col699, col700, col701, col702, col703, col704]
theorem chunkSum43 : (colsChunk43.map colL1).sum = 968583014671533903 := by decide +kernel

end Stage8Universal.D512
