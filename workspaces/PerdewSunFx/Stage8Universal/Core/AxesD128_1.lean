import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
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
def radial9 : List Row := givenRadial 9
def radial17 : List Row := givenRadial 17

def angular1 : List Row := givenAngular 1
def pre1 : List Row := givenPre 1
theorem pre1_eq : precontract angular1 = pre1 := by decide +kernel

def angular9 : List Row := givenAngular 9
def pre9 : List Row := givenPre 9
theorem pre9_eq : precontract angular9 = pre9 := by decide +kernel

def angular17 : List Row := givenAngular 17
def pre17 : List Row := givenPre 17
theorem pre17_eq : precontract angular17 = pre17 := by decide +kernel

def angular25 : List Row := givenAngular 25
def pre25 : List Row := givenPre 25
theorem pre25_eq : precontract angular25 = pre25 := by decide +kernel

def angular33 : List Row := givenAngular 33
def pre33 : List Row := givenPre 33
theorem pre33_eq : precontract angular33 = pre33 := by decide +kernel

def angular41 : List Row := givenAngular 41
def pre41 : List Row := givenPre 41
theorem pre41_eq : precontract angular41 = pre41 := by decide +kernel

def angular49 : List Row := givenAngular 49
def pre49 : List Row := givenPre 49
theorem pre49_eq : precontract angular49 = pre49 := by decide +kernel

end Stage8Universal.D128.Basis
