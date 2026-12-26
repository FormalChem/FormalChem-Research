module

public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row113Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row113Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row113Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row122Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row122Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row122Part2
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row122Part3
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row122Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part2
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part3
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part4
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row131Part5
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row131Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row212Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row212Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row212Part2
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row212Part3
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row212Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part2
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part3
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part4
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row221Part5
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row221Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part0
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part1
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part2
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part3
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part4
public import FormalChemResearch.RefinedBMV.Certificates.Moves102Row311Part5
public import FormalChemResearch.RefinedBMV.Certificates.Moves120Row311Part0

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Certificate

def chart102Row113 : List Move :=
    (((moves_102_113_0 ++
    moves_102_113_1) ++
    (moves_102_113_2 ++
    moves_102_113_3)) ++
    ((moves_102_113_4 ++
    moves_102_113_5) ++
    (moves_102_113_6 ++
    (moves_102_113_7 ++
    moves_102_113_8))))

theorem chart102Row113_checked : Verified chart102Row113 345 47 :=
    (combine (combine (combine moves_102_113_0_checked
    moves_102_113_1_checked)
    (combine moves_102_113_2_checked
    moves_102_113_3_checked))
    (combine (combine moves_102_113_4_checked
    moves_102_113_5_checked)
    (combine moves_102_113_6_checked
    (combine moves_102_113_7_checked
    moves_102_113_8_checked))))

def chart102Row122 : List Move :=
    ((((moves_102_122_0 ++
    moves_102_122_1) ++
    (moves_102_122_2 ++
    moves_102_122_3)) ++
    ((moves_102_122_4 ++
    moves_102_122_5) ++
    (moves_102_122_6 ++
    (moves_102_122_7 ++
    moves_102_122_8)))) ++
    (((moves_102_122_9 ++
    moves_102_122_10) ++
    (moves_102_122_11 ++
    moves_102_122_12)) ++
    ((moves_102_122_13 ++
    moves_102_122_14) ++
    (moves_102_122_15 ++
    (moves_102_122_16 ++
    moves_102_122_17)))))

theorem chart102Row122_checked : Verified chart102Row122 691 78 :=
    (combine (combine (combine (combine moves_102_122_0_checked
    moves_102_122_1_checked)
    (combine moves_102_122_2_checked
    moves_102_122_3_checked))
    (combine (combine moves_102_122_4_checked
    moves_102_122_5_checked)
    (combine moves_102_122_6_checked
    (combine moves_102_122_7_checked
    moves_102_122_8_checked))))
    (combine (combine (combine moves_102_122_9_checked
    moves_102_122_10_checked)
    (combine moves_102_122_11_checked
    moves_102_122_12_checked))
    (combine (combine moves_102_122_13_checked
    moves_102_122_14_checked)
    (combine moves_102_122_15_checked
    (combine moves_102_122_16_checked
    moves_102_122_17_checked)))))

def chart102Row131 : List Move :=
    ((((moves_102_131_0 ++
    (moves_102_131_1 ++
    moves_102_131_2)) ++
    ((moves_102_131_3 ++
    moves_102_131_4) ++
    (moves_102_131_5 ++
    moves_102_131_6))) ++
    ((moves_102_131_7 ++
    (moves_102_131_8 ++
    moves_102_131_9)) ++
    ((moves_102_131_10 ++
    moves_102_131_11) ++
    (moves_102_131_12 ++
    moves_102_131_13)))) ++
    (((moves_102_131_14 ++
    (moves_102_131_15 ++
    moves_102_131_16)) ++
    ((moves_102_131_17 ++
    moves_102_131_18) ++
    (moves_102_131_19 ++
    moves_102_131_20))) ++
    (((moves_102_131_21 ++
    moves_102_131_22) ++
    (moves_102_131_23 ++
    moves_102_131_24)) ++
    ((moves_102_131_25 ++
    moves_102_131_26) ++
    (moves_102_131_27 ++
    moves_102_131_28)))))

theorem chart102Row131_checked : Verified chart102Row131 1153 113 :=
    (combine (combine (combine (combine moves_102_131_0_checked
    (combine moves_102_131_1_checked
    moves_102_131_2_checked))
    (combine (combine moves_102_131_3_checked
    moves_102_131_4_checked)
    (combine moves_102_131_5_checked
    moves_102_131_6_checked)))
    (combine (combine moves_102_131_7_checked
    (combine moves_102_131_8_checked
    moves_102_131_9_checked))
    (combine (combine moves_102_131_10_checked
    moves_102_131_11_checked)
    (combine moves_102_131_12_checked
    moves_102_131_13_checked))))
    (combine (combine (combine moves_102_131_14_checked
    (combine moves_102_131_15_checked
    moves_102_131_16_checked))
    (combine (combine moves_102_131_17_checked
    moves_102_131_18_checked)
    (combine moves_102_131_19_checked
    moves_102_131_20_checked)))
    (combine (combine (combine moves_102_131_21_checked
    moves_102_131_22_checked)
    (combine moves_102_131_23_checked
    moves_102_131_24_checked))
    (combine (combine moves_102_131_25_checked
    moves_102_131_26_checked)
    (combine moves_102_131_27_checked
    moves_102_131_28_checked)))))

def chart102Row212 : List Move :=
    ((((moves_102_212_0 ++
    moves_102_212_1) ++
    (moves_102_212_2 ++
    moves_102_212_3)) ++
    ((moves_102_212_4 ++
    moves_102_212_5) ++
    (moves_102_212_6 ++
    (moves_102_212_7 ++
    moves_102_212_8)))) ++
    (((moves_102_212_9 ++
    moves_102_212_10) ++
    (moves_102_212_11 ++
    moves_102_212_12)) ++
    ((moves_102_212_13 ++
    moves_102_212_14) ++
    (moves_102_212_15 ++
    (moves_102_212_16 ++
    moves_102_212_17)))))

theorem chart102Row212_checked : Verified chart102Row212 694 81 :=
    (combine (combine (combine (combine moves_102_212_0_checked
    moves_102_212_1_checked)
    (combine moves_102_212_2_checked
    moves_102_212_3_checked))
    (combine (combine moves_102_212_4_checked
    moves_102_212_5_checked)
    (combine moves_102_212_6_checked
    (combine moves_102_212_7_checked
    moves_102_212_8_checked))))
    (combine (combine (combine moves_102_212_9_checked
    moves_102_212_10_checked)
    (combine moves_102_212_11_checked
    moves_102_212_12_checked))
    (combine (combine moves_102_212_13_checked
    moves_102_212_14_checked)
    (combine moves_102_212_15_checked
    (combine moves_102_212_16_checked
    moves_102_212_17_checked)))))

def chart102Row221 : List Move :=
    ((((moves_102_221_0 ++
    (moves_102_221_1 ++
    moves_102_221_2)) ++
    ((moves_102_221_3 ++
    moves_102_221_4) ++
    (moves_102_221_5 ++
    moves_102_221_6))) ++
    ((moves_102_221_7 ++
    (moves_102_221_8 ++
    moves_102_221_9)) ++
    ((moves_102_221_10 ++
    moves_102_221_11) ++
    (moves_102_221_12 ++
    moves_102_221_13)))) ++
    (((moves_102_221_14 ++
    (moves_102_221_15 ++
    moves_102_221_16)) ++
    ((moves_102_221_17 ++
    moves_102_221_18) ++
    (moves_102_221_19 ++
    moves_102_221_20))) ++
    (((moves_102_221_21 ++
    moves_102_221_22) ++
    (moves_102_221_23 ++
    moves_102_221_24)) ++
    ((moves_102_221_25 ++
    moves_102_221_26) ++
    (moves_102_221_27 ++
    moves_102_221_28)))))

theorem chart102Row221_checked : Verified chart102Row221 1153 113 :=
    (combine (combine (combine (combine moves_102_221_0_checked
    (combine moves_102_221_1_checked
    moves_102_221_2_checked))
    (combine (combine moves_102_221_3_checked
    moves_102_221_4_checked)
    (combine moves_102_221_5_checked
    moves_102_221_6_checked)))
    (combine (combine moves_102_221_7_checked
    (combine moves_102_221_8_checked
    moves_102_221_9_checked))
    (combine (combine moves_102_221_10_checked
    moves_102_221_11_checked)
    (combine moves_102_221_12_checked
    moves_102_221_13_checked))))
    (combine (combine (combine moves_102_221_14_checked
    (combine moves_102_221_15_checked
    moves_102_221_16_checked))
    (combine (combine moves_102_221_17_checked
    moves_102_221_18_checked)
    (combine moves_102_221_19_checked
    moves_102_221_20_checked)))
    (combine (combine (combine moves_102_221_21_checked
    moves_102_221_22_checked)
    (combine moves_102_221_23_checked
    moves_102_221_24_checked))
    (combine (combine moves_102_221_25_checked
    moves_102_221_26_checked)
    (combine moves_102_221_27_checked
    moves_102_221_28_checked)))))

def chart102Row311 : List Move :=
    ((((moves_102_311_0 ++
    (moves_102_311_1 ++
    moves_102_311_2)) ++
    ((moves_102_311_3 ++
    moves_102_311_4) ++
    (moves_102_311_5 ++
    moves_102_311_6))) ++
    ((moves_102_311_7 ++
    (moves_102_311_8 ++
    moves_102_311_9)) ++
    ((moves_102_311_10 ++
    moves_102_311_11) ++
    (moves_102_311_12 ++
    moves_102_311_13)))) ++
    (((moves_102_311_14 ++
    (moves_102_311_15 ++
    moves_102_311_16)) ++
    ((moves_102_311_17 ++
    moves_102_311_18) ++
    (moves_102_311_19 ++
    moves_102_311_20))) ++
    (((moves_102_311_21 ++
    moves_102_311_22) ++
    (moves_102_311_23 ++
    moves_102_311_24)) ++
    ((moves_102_311_25 ++
    moves_102_311_26) ++
    (moves_102_311_27 ++
    moves_102_311_28)))))

theorem chart102Row311_checked : Verified chart102Row311 1159 119 :=
    (combine (combine (combine (combine moves_102_311_0_checked
    (combine moves_102_311_1_checked
    moves_102_311_2_checked))
    (combine (combine moves_102_311_3_checked
    moves_102_311_4_checked)
    (combine moves_102_311_5_checked
    moves_102_311_6_checked)))
    (combine (combine moves_102_311_7_checked
    (combine moves_102_311_8_checked
    moves_102_311_9_checked))
    (combine (combine moves_102_311_10_checked
    moves_102_311_11_checked)
    (combine moves_102_311_12_checked
    moves_102_311_13_checked))))
    (combine (combine (combine moves_102_311_14_checked
    (combine moves_102_311_15_checked
    moves_102_311_16_checked))
    (combine (combine moves_102_311_17_checked
    moves_102_311_18_checked)
    (combine moves_102_311_19_checked
    moves_102_311_20_checked)))
    (combine (combine (combine moves_102_311_21_checked
    moves_102_311_22_checked)
    (combine moves_102_311_23_checked
    moves_102_311_24_checked))
    (combine (combine moves_102_311_25_checked
    moves_102_311_26_checked)
    (combine moves_102_311_27_checked
    moves_102_311_28_checked)))))

def chart102 : List Move :=
    ((chart102Row113 ++
    (chart102Row122 ++
    chart102Row131)) ++
    (chart102Row212 ++
    (chart102Row221 ++
    chart102Row311)))

theorem chart102_checked : Verified chart102 5195 551 :=
    (combine (combine chart102Row113_checked
    (combine chart102Row122_checked
    chart102Row131_checked))
    (combine chart102Row212_checked
    (combine chart102Row221_checked
    chart102Row311_checked)))

def chart120Row113 : List Move :=
    moves_120_113_0

theorem chart120Row113_checked : Verified chart120Row113 25 25 :=
    moves_120_113_0_checked

def chart120Row122 : List Move :=
    moves_120_122_0

theorem chart120Row122_checked : Verified chart120Row122 17 17 :=
    moves_120_122_0_checked

def chart120Row131 : List Move :=
    moves_120_131_0

theorem chart120Row131_checked : Verified chart120Row131 8 8 :=
    moves_120_131_0_checked

def chart120Row212 : List Move :=
    moves_120_212_0

theorem chart120Row212_checked : Verified chart120Row212 25 25 :=
    moves_120_212_0_checked

def chart120Row221 : List Move :=
    moves_120_221_0

theorem chart120Row221_checked : Verified chart120Row221 8 8 :=
    moves_120_221_0_checked

def chart120Row311 : List Move :=
    moves_120_311_0

theorem chart120Row311_checked : Verified chart120Row311 25 25 :=
    moves_120_311_0_checked

def chart120 : List Move :=
    ((chart120Row113 ++
    (chart120Row122 ++
    chart120Row131)) ++
    (chart120Row212 ++
    (chart120Row221 ++
    chart120Row311)))

theorem chart120_checked : Verified chart120 108 108 :=
    (combine (combine chart120Row113_checked
    (combine chart120Row122_checked
    chart120Row131_checked))
    (combine chart120Row212_checked
    (combine chart120Row221_checked
    chart120Row311_checked)))

def allMoves : List Move :=
    (chart102 ++
    chart120)

theorem allMoves_checked : Verified allMoves 5303 659 :=
    (combine chart102_checked
    chart120_checked)

end FormalChemResearch.RefinedBMV.Certificate
