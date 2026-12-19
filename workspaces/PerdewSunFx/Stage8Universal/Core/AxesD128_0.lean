import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row0_ok : agrees 0 = true := by decide +kernel
theorem row1_ok : agrees 1 = true := by decide +kernel
theorem row2_ok : agrees 2 = true := by decide +kernel
theorem row3_ok : agrees 3 = true := by decide +kernel
theorem row4_ok : agrees 4 = true := by decide +kernel
theorem row5_ok : agrees 5 = true := by decide +kernel
theorem row6_ok : agrees 6 = true := by decide +kernel
theorem row7_ok : agrees 7 = true := by decide +kernel
theorem row8_ok : agrees 8 = true := by decide +kernel
theorem row9_ok : agrees 9 = true := by decide +kernel
theorem row10_ok : agrees 10 = true := by decide +kernel
theorem row11_ok : agrees 11 = true := by decide +kernel
theorem row12_ok : agrees 12 = true := by decide +kernel
theorem row13_ok : agrees 13 = true := by decide +kernel
theorem row14_ok : agrees 14 = true := by decide +kernel
theorem row15_ok : agrees 15 = true := by decide +kernel

def radial0 : List Row := givenRadial 0
def radial8 : List Row := givenRadial 8
def radial16 : List Row := givenRadial 16

def angular0 : List Row := givenAngular 0
def pre0 : List Row := givenPre 0
theorem pre0_eq : precontract angular0 = pre0 := by decide +kernel

def angular8 : List Row := givenAngular 8
def pre8 : List Row := givenPre 8
theorem pre8_eq : precontract angular8 = pre8 := by decide +kernel

def angular16 : List Row := givenAngular 16
def pre16 : List Row := givenPre 16
theorem pre16_eq : precontract angular16 = pre16 := by decide +kernel

def angular24 : List Row := givenAngular 24
def pre24 : List Row := givenPre 24
theorem pre24_eq : precontract angular24 = pre24 := by decide +kernel

def angular32 : List Row := givenAngular 32
def pre32 : List Row := givenPre 32
theorem pre32_eq : precontract angular32 = pre32 := by decide +kernel

def angular40 : List Row := givenAngular 40
def pre40 : List Row := givenPre 40
theorem pre40_eq : precontract angular40 = pre40 := by decide +kernel

def angular48 : List Row := givenAngular 48
def pre48 : List Row := givenPre 48
theorem pre48_eq : precontract angular48 = pre48 := by decide +kernel

end Stage8Universal.D128.Basis
