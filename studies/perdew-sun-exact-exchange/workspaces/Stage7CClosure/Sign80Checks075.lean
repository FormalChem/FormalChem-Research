import Stage7CClosure.Sign80Data075

namespace Stage7C.Sign80.Packed.Band075
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

def hints0 : List (Nat × Nat) := [(998, 69), (1016, 71), (1033, 73), (1073, 79), (1109, 85), (1170, 89), (1292, 97), (1351, 100), (1377, 101), (1409, 103), (1461, 106), (1477, 107)]
private theorem checked0 : side 4812216 5991864 cells0 hints0 = true := by decide +kernel

def hints1 : List (Nat × Nat) := [(1493, 107), (1520, 108), (1640, 113), (1700, 115), (1729, 116), (1745, 117), (1761, 117), (1821, 120), (1826, 120), (1836, 120), (1849, 120), (1868, 121)]
private theorem checked1 : side 4812216 5991864 cells1 hints1 = true := by decide +kernel

def hints2 : List (Nat × Nat) := [(1876, 125), (1879, 126), (1883, 128), (1886, 130), (1887, 130), (1887, 130), (1889, 131), (1900, 136), (1919, 146), (1934, 155), (1947, 162), (1958, 169)]
private theorem checked2 : side 4812216 5991864 cells2 hints2 = true := by decide +kernel

def hints3 : List (Nat × Nat) := [(1967, 175), (1984, 186), (1988, 196), (1988, 206), (1988, 224), (1989, 240), (1989, 267), (1989, 293), (1989, 326), (1990, 385), (1990, 444), (1990, 510)]
private theorem checked3 : side 4812216 5991864 cells3 hints3 = true := by decide +kernel

def hints4 : List (Nat × Nat) := [(1990, 629), (1991, 754), (1991, 845), (1991, 885), (1991, 905), (1992, 945), (1992, 985), (1992, 1024), (1992, 1074), (1992, 1121), (1993, 1186), (1993, 1257)]
private theorem checked4 : side 4812216 5991864 cells4 hints4 = true := by decide +kernel

def hints5 : List (Nat × Nat) := [(1993, 1326)]
private theorem checked5 : side 4812216 5991864 cells5 hints5 = true := by decide +kernel

def hints := hints0 ++ hints1 ++ hints2 ++ hints3 ++ hints4 ++ hints5
theorem checked : side 4812216 5991864 cells hints = true :=
  side_append (side_append (side_append (side_append (side_append (checked0) checked1) checked2) checked3) checked4) checked5
theorem budget : Mass.strip (strips[75]'(by decide +kernel)) = true := by decide +kernel

end Stage7C.Sign80.Packed.Band075
