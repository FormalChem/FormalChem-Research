import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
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
def radial34 : List Row := givenRadial 34
def radial66 : List Row := givenRadial 66

def angular2 : List Row := givenAngular 2
def pre2 : List Row := givenPre 2
theorem pre2_eq : precontract angular2 = pre2 := by decide +kernel

def angular34 : List Row := givenAngular 34
def pre34 : List Row := givenPre 34
theorem pre34_eq : precontract angular34 = pre34 := by decide +kernel

def angular66 : List Row := givenAngular 66
def pre66 : List Row := givenPre 66
theorem pre66_eq : precontract angular66 = pre66 := by decide +kernel

def angular98 : List Row := givenAngular 98
def pre98 : List Row := givenPre 98
theorem pre98_eq : precontract angular98 = pre98 := by decide +kernel

def angular130 : List Row := givenAngular 130
def pre130 : List Row := givenPre 130
theorem pre130_eq : precontract angular130 = pre130 := by decide +kernel

def angular162 : List Row := givenAngular 162
def pre162 : List Row := givenPre 162
theorem pre162_eq : precontract angular162 = pre162 := by decide +kernel

end Stage8Universal.D512.Basis
