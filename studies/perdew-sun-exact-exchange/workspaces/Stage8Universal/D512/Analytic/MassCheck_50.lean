import Stage8Universal.D512.Analytic.MassDefs
namespace Stage8Universal.D512
open Core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def colsChunk50 : List Int := [col801, col802, col803, col804, col805, col806, col807, col808, col809, col810, col811, col812, col813, col814, col815, col816]
theorem chunkSum50 : (colsChunk50.map colL1).sum = 64544953205101134 := by decide +kernel

end Stage8Universal.D512
