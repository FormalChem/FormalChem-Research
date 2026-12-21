import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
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
def radial37 : List Row := givenRadial 37
def radial69 : List Row := givenRadial 69

def angular5 : List Row := givenAngular 5
def pre5 : List Row := givenPre 5
theorem pre5_eq : precontract angular5 = pre5 := by decide +kernel

def angular37 : List Row := givenAngular 37
def pre37 : List Row := givenPre 37
theorem pre37_eq : precontract angular37 = pre37 := by decide +kernel

def angular69 : List Row := givenAngular 69
def pre69 : List Row := givenPre 69
theorem pre69_eq : precontract angular69 = pre69 := by decide +kernel

def angular101 : List Row := givenAngular 101
def pre101 : List Row := givenPre 101
theorem pre101_eq : precontract angular101 = pre101 := by decide +kernel

def angular133 : List Row := givenAngular 133
def pre133 : List Row := givenPre 133
theorem pre133_eq : precontract angular133 = pre133 := by decide +kernel

def angular165 : List Row := givenAngular 165
def pre165 : List Row := givenPre 165
theorem pre165_eq : precontract angular165 = pre165 := by decide +kernel

end Stage8Universal.D512.Basis
