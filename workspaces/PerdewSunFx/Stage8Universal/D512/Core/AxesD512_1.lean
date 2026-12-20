import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row16_ok : agrees 16 = true := by decide +kernel
theorem row17_ok : agrees 17 = true := by decide +kernel
theorem row18_ok : agrees 18 = true := by decide +kernel
theorem row19_ok : agrees 19 = true := by decide +kernel
theorem row20_ok : agrees 20 = true := by decide +kernel
theorem row21_ok : agrees 21 = true := by decide +kernel
theorem row22_ok : agrees 22 = true := by decide +kernel
theorem row23_ok : agrees 23 = true := by decide +kernel
theorem row24_ok : agrees 24 = true := by decide +kernel
theorem row25_ok : agrees 25 = true := by decide +kernel
theorem row26_ok : agrees 26 = true := by decide +kernel
theorem row27_ok : agrees 27 = true := by decide +kernel
theorem row28_ok : agrees 28 = true := by decide +kernel
theorem row29_ok : agrees 29 = true := by decide +kernel
theorem row30_ok : agrees 30 = true := by decide +kernel
theorem row31_ok : agrees 31 = true := by decide +kernel

def radial1 : List Row := givenRadial 1
def radial33 : List Row := givenRadial 33
def radial65 : List Row := givenRadial 65

def angular1 : List Row := givenAngular 1
def pre1 : List Row := givenPre 1
theorem pre1_eq : precontract angular1 = pre1 := by decide +kernel

def angular33 : List Row := givenAngular 33
def pre33 : List Row := givenPre 33
theorem pre33_eq : precontract angular33 = pre33 := by decide +kernel

def angular65 : List Row := givenAngular 65
def pre65 : List Row := givenPre 65
theorem pre65_eq : precontract angular65 = pre65 := by decide +kernel

def angular97 : List Row := givenAngular 97
def pre97 : List Row := givenPre 97
theorem pre97_eq : precontract angular97 = pre97 := by decide +kernel

def angular129 : List Row := givenAngular 129
def pre129 : List Row := givenPre 129
theorem pre129_eq : precontract angular129 = pre129 := by decide +kernel

def angular161 : List Row := givenAngular 161
def pre161 : List Row := givenPre 161
theorem pre161_eq : precontract angular161 = pre161 := by decide +kernel

def angular193 : List Row := givenAngular 193
def pre193 : List Row := givenPre 193
theorem pre193_eq : precontract angular193 = pre193 := by decide +kernel

end Stage8Universal.D512.Basis
