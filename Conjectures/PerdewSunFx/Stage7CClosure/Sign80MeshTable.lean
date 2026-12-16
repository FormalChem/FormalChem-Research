import Stage7CClosure.Sign80Mesh

namespace Stage7C.Sign80.Lobatto
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

def orders := [2,4,6,8,10,12,14,16]

theorem all_valid : orders.all validMesh = true := by decide +kernel

end Stage7C.Sign80.Lobatto
