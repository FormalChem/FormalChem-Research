import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row64_ok : agrees 64 = true := by decide +kernel
theorem row65_ok : agrees 65 = true := by decide +kernel
theorem row66_ok : agrees 66 = true := by decide +kernel
theorem row67_ok : agrees 67 = true := by decide +kernel
theorem row68_ok : agrees 68 = true := by decide +kernel
theorem row69_ok : agrees 69 = true := by decide +kernel
theorem row70_ok : agrees 70 = true := by decide +kernel
theorem row71_ok : agrees 71 = true := by decide +kernel
theorem row72_ok : agrees 72 = true := by decide +kernel
theorem row73_ok : agrees 73 = true := by decide +kernel
theorem row74_ok : agrees 74 = true := by decide +kernel
theorem row75_ok : agrees 75 = true := by decide +kernel
theorem row76_ok : agrees 76 = true := by decide +kernel
theorem row77_ok : agrees 77 = true := by decide +kernel
theorem row78_ok : agrees 78 = true := by decide +kernel
theorem row79_ok : agrees 79 = true := by decide +kernel

def radial4 : List Row := givenRadial 4
def radial36 : List Row := givenRadial 36
def radial68 : List Row := givenRadial 68

def angular4 : List Row := givenAngular 4
def pre4 : List Row := givenPre 4
theorem pre4_eq : precontract angular4 = pre4 := by decide +kernel

def angular36 : List Row := givenAngular 36
def pre36 : List Row := givenPre 36
theorem pre36_eq : precontract angular36 = pre36 := by decide +kernel

def angular68 : List Row := givenAngular 68
def pre68 : List Row := givenPre 68
theorem pre68_eq : precontract angular68 = pre68 := by decide +kernel

def angular100 : List Row := givenAngular 100
def pre100 : List Row := givenPre 100
theorem pre100_eq : precontract angular100 = pre100 := by decide +kernel

def angular132 : List Row := givenAngular 132
def pre132 : List Row := givenPre 132
theorem pre132_eq : precontract angular132 = pre132 := by decide +kernel

def angular164 : List Row := givenAngular 164
def pre164 : List Row := givenPre 164
theorem pre164_eq : precontract angular164 = pre164 := by decide +kernel

end Stage8Universal.D512.Basis
