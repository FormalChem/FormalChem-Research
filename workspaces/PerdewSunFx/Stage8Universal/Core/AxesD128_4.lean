import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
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
def radial12 : List Row := givenRadial 12
def radial20 : List Row := givenRadial 20

def angular4 : List Row := givenAngular 4
def pre4 : List Row := givenPre 4
theorem pre4_eq : precontract angular4 = pre4 := by decide +kernel

def angular12 : List Row := givenAngular 12
def pre12 : List Row := givenPre 12
theorem pre12_eq : precontract angular12 = pre12 := by decide +kernel

def angular20 : List Row := givenAngular 20
def pre20 : List Row := givenPre 20
theorem pre20_eq : precontract angular20 = pre20 := by decide +kernel

def angular28 : List Row := givenAngular 28
def pre28 : List Row := givenPre 28
theorem pre28_eq : precontract angular28 = pre28 := by decide +kernel

def angular36 : List Row := givenAngular 36
def pre36 : List Row := givenPre 36
theorem pre36_eq : precontract angular36 = pre36 := by decide +kernel

def angular44 : List Row := givenAngular 44
def pre44 : List Row := givenPre 44
theorem pre44_eq : precontract angular44 = pre44 := by decide +kernel

end Stage8Universal.D128.Basis
