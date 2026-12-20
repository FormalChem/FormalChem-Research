import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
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
def radial32 : List Row := givenRadial 32
def radial64 : List Row := givenRadial 64

def angular0 : List Row := givenAngular 0
def pre0 : List Row := givenPre 0
theorem pre0_eq : precontract angular0 = pre0 := by decide +kernel

def angular32 : List Row := givenAngular 32
def pre32 : List Row := givenPre 32
theorem pre32_eq : precontract angular32 = pre32 := by decide +kernel

def angular64 : List Row := givenAngular 64
def pre64 : List Row := givenPre 64
theorem pre64_eq : precontract angular64 = pre64 := by decide +kernel

def angular96 : List Row := givenAngular 96
def pre96 : List Row := givenPre 96
theorem pre96_eq : precontract angular96 = pre96 := by decide +kernel

def angular128 : List Row := givenAngular 128
def pre128 : List Row := givenPre 128
theorem pre128_eq : precontract angular128 = pre128 := by decide +kernel

def angular160 : List Row := givenAngular 160
def pre160 : List Row := givenPre 160
theorem pre160_eq : precontract angular160 = pre160 := by decide +kernel

def angular192 : List Row := givenAngular 192
def pre192 : List Row := givenPre 192
theorem pre192_eq : precontract angular192 = pre192 := by decide +kernel

end Stage8Universal.D512.Basis
