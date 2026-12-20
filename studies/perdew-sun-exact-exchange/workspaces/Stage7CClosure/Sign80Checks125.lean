import Stage7CClosure.Sign80Data125

namespace Stage7C.Sign80.Packed.Band125
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

def hints0 : List (Nat × Nat) := [(124, 113), (126, 115), (131, 119), (135, 122), (139, 126), (142, 129), (145, 132), (149, 135), (150, 138), (153, 140), (159, 145), (164, 149)]
private theorem checked0 : side 1544252856 1628138936 cells0 hints0 = true := by decide +kernel

def hints1 : List (Nat × Nat) := [(169, 153), (173, 158), (177, 161), (181, 164), (185, 167), (189, 171), (196, 176), (202, 182), (209, 188), (215, 193), (222, 198), (227, 203)]
private theorem checked1 : side 1544252856 1628138936 cells1 hints1 = true := by decide +kernel

def hints2 : List (Nat × Nat) := [(233, 207), (239, 212), (257, 221), (274, 230), (293, 237), (318, 245), (336, 264), (360, 276), (379, 289), (389, 295), (401, 306), (423, 323)]
private theorem checked2 : side 1544252856 1628138936 cells2 hints2 = true := by decide +kernel

def hints3 : List (Nat × Nat) := [(441, 335), (484, 369), (509, 381), (528, 394), (572, 428), (615, 460), (658, 487), (701, 521), (720, 533), (738, 552), (781, 580), (820, 613)]
private theorem checked3 : side 1544252856 1628138936 cells3 hints3 = true := by decide +kernel

def hints4 : List (Nat × Nat) := [(843, 639), (864, 673), (878, 705), (881, 719), (883, 725), (885, 732), (892, 765), (899, 797), (913, 836), (926, 867), (933, 877), (940, 882)]
private theorem checked4 : side 1544252856 1628138936 cells4 hints4 = true := by decide +kernel

def hints5 : List (Nat × Nat) := [(954, 892), (968, 902), (975, 907), (982, 912), (996, 922), (1010, 932), (1024, 942), (1038, 952), (1055, 972), (1069, 992), (1082, 1012), (1096, 1032)]
private theorem checked5 : side 1544252856 1628138936 cells5 hints5 = true := by decide +kernel

def hints6 : List (Nat × Nat) := [(1116, 1048), (1147, 1063), (1184, 1078), (1222, 1093), (1258, 1108), (1295, 1137), (1332, 1162), (1366, 1185), (1384, 1200), (1404, 1214), (1464, 1264), (1537, 1316)]
private theorem checked6 : side 1544252856 1628138936 cells6 hints6 = true := by decide +kernel

def hints7 : List (Nat × Nat) := [(1684, 1419), (1824, 1516), (1874, 1616), (1882, 1724), (1890, 1824), (1903, 1878), (1915, 1889), (1925, 1899), (1933, 1908), (1941, 1916), (1949, 1923), (1961, 1935)]
private theorem checked7 : side 1544252856 1628138936 cells7 hints7 = true := by decide +kernel

def hints8 : List (Nat × Nat) := [(1972, 1946), (1982, 1956), (1988, 1964), (1988, 1972), (1988, 1986), (1988, 1988), (1989, 1988), (1989, 1988), (1989, 1988), (1989, 1989), (1989, 1989), (1989, 1989)]
private theorem checked8 : side 1544252856 1628138936 cells8 hints8 = true := by decide +kernel

def hints9 : List (Nat × Nat) := [(1990, 1989)]
private theorem checked9 : side 1544252856 1628138936 cells9 hints9 = true := by decide +kernel

def hints := hints0 ++ hints1 ++ hints2 ++ hints3 ++ hints4 ++ hints5 ++ hints6 ++ hints7 ++ hints8 ++ hints9
theorem checked : side 1544252856 1628138936 cells hints = true :=
  side_append (side_append (side_append (side_append (side_append (side_append (side_append (side_append (side_append (checked0) checked1) checked2) checked3) checked4) checked5) checked6) checked7) checked8) checked9
theorem budget : Mass.strip (strips[125]'(by decide +kernel)) = true := by decide +kernel

end Stage7C.Sign80.Packed.Band125
