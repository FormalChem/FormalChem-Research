import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row32_ok : agrees 32 = true := by decide +kernel
theorem row33_ok : agrees 33 = true := by decide +kernel
theorem row34_ok : agrees 34 = true := by decide +kernel
theorem row35_ok : agrees 35 = true := by decide +kernel
theorem row36_ok : agrees 36 = true := by decide +kernel
theorem row37_ok : agrees 37 = true := by decide +kernel
theorem row38_ok : agrees 38 = true := by decide +kernel
theorem row39_ok : agrees 39 = true := by decide +kernel
theorem row40_ok : agrees 40 = true := by decide +kernel
theorem row41_ok : agrees 41 = true := by decide +kernel
theorem row42_ok : agrees 42 = true := by decide +kernel
theorem row43_ok : agrees 43 = true := by decide +kernel
theorem row44_ok : agrees 44 = true := by decide +kernel
theorem row45_ok : agrees 45 = true := by decide +kernel
theorem row46_ok : agrees 46 = true := by decide +kernel
theorem row47_ok : agrees 47 = true := by decide +kernel

def radial2 : List Row := givenRadial 2
def radial10 : List Row := givenRadial 10
def radial18 : List Row := givenRadial 18

def angular2 : List Row := givenAngular 2
def pre2 : List Row := givenPre 2
theorem pre2_eq : precontract angular2 = pre2 := by decide +kernel

def angular10 : List Row := givenAngular 10
def pre10 : List Row := givenPre 10
theorem pre10_eq : precontract angular10 = pre10 := by decide +kernel

def angular18 : List Row := givenAngular 18
def pre18 : List Row := givenPre 18
theorem pre18_eq : precontract angular18 = pre18 := by decide +kernel

def angular26 : List Row := givenAngular 26
def pre26 : List Row := givenPre 26
theorem pre26_eq : precontract angular26 = pre26 := by decide +kernel

def angular34 : List Row := givenAngular 34
def pre34 : List Row := givenPre 34
theorem pre34_eq : precontract angular34 = pre34 := by decide +kernel

def angular42 : List Row := givenAngular 42
def pre42 : List Row := givenPre 42
theorem pre42_eq : precontract angular42 = pre42 := by decide +kernel

end Stage8Universal.D128.Basis
