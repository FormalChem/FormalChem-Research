import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row80_ok : agrees 80 = true := by decide +kernel
theorem row81_ok : agrees 81 = true := by decide +kernel
theorem row82_ok : agrees 82 = true := by decide +kernel
theorem row83_ok : agrees 83 = true := by decide +kernel
theorem row84_ok : agrees 84 = true := by decide +kernel
theorem row85_ok : agrees 85 = true := by decide +kernel
theorem row86_ok : agrees 86 = true := by decide +kernel
theorem row87_ok : agrees 87 = true := by decide +kernel
theorem row88_ok : agrees 88 = true := by decide +kernel
theorem row89_ok : agrees 89 = true := by decide +kernel
theorem row90_ok : agrees 90 = true := by decide +kernel
theorem row91_ok : agrees 91 = true := by decide +kernel
theorem row92_ok : agrees 92 = true := by decide +kernel
theorem row93_ok : agrees 93 = true := by decide +kernel
theorem row94_ok : agrees 94 = true := by decide +kernel
theorem row95_ok : agrees 95 = true := by decide +kernel

def radial5 : List Row := givenRadial 5
def radial13 : List Row := givenRadial 13
def radial21 : List Row := givenRadial 21

def angular5 : List Row := givenAngular 5
def pre5 : List Row := givenPre 5
theorem pre5_eq : precontract angular5 = pre5 := by decide +kernel

def angular13 : List Row := givenAngular 13
def pre13 : List Row := givenPre 13
theorem pre13_eq : precontract angular13 = pre13 := by decide +kernel

def angular21 : List Row := givenAngular 21
def pre21 : List Row := givenPre 21
theorem pre21_eq : precontract angular21 = pre21 := by decide +kernel

def angular29 : List Row := givenAngular 29
def pre29 : List Row := givenPre 29
theorem pre29_eq : precontract angular29 = pre29 := by decide +kernel

def angular37 : List Row := givenAngular 37
def pre37 : List Row := givenPre 37
theorem pre37_eq : precontract angular37 = pre37 := by decide +kernel

def angular45 : List Row := givenAngular 45
def pre45 : List Row := givenPre 45
theorem pre45_eq : precontract angular45 = pre45 := by decide +kernel

end Stage8Universal.D128.Basis
