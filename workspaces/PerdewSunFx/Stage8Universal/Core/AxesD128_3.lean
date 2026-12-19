import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row48_ok : agrees 48 = true := by decide +kernel
theorem row49_ok : agrees 49 = true := by decide +kernel
theorem row50_ok : agrees 50 = true := by decide +kernel
theorem row51_ok : agrees 51 = true := by decide +kernel
theorem row52_ok : agrees 52 = true := by decide +kernel
theorem row53_ok : agrees 53 = true := by decide +kernel
theorem row54_ok : agrees 54 = true := by decide +kernel
theorem row55_ok : agrees 55 = true := by decide +kernel
theorem row56_ok : agrees 56 = true := by decide +kernel
theorem row57_ok : agrees 57 = true := by decide +kernel
theorem row58_ok : agrees 58 = true := by decide +kernel
theorem row59_ok : agrees 59 = true := by decide +kernel
theorem row60_ok : agrees 60 = true := by decide +kernel
theorem row61_ok : agrees 61 = true := by decide +kernel
theorem row62_ok : agrees 62 = true := by decide +kernel
theorem row63_ok : agrees 63 = true := by decide +kernel

def radial3 : List Row := givenRadial 3
def radial11 : List Row := givenRadial 11
def radial19 : List Row := givenRadial 19

def angular3 : List Row := givenAngular 3
def pre3 : List Row := givenPre 3
theorem pre3_eq : precontract angular3 = pre3 := by decide +kernel

def angular11 : List Row := givenAngular 11
def pre11 : List Row := givenPre 11
theorem pre11_eq : precontract angular11 = pre11 := by decide +kernel

def angular19 : List Row := givenAngular 19
def pre19 : List Row := givenPre 19
theorem pre19_eq : precontract angular19 = pre19 := by decide +kernel

def angular27 : List Row := givenAngular 27
def pre27 : List Row := givenPre 27
theorem pre27_eq : precontract angular27 = pre27 := by decide +kernel

def angular35 : List Row := givenAngular 35
def pre35 : List Row := givenPre 35
theorem pre35_eq : precontract angular35 = pre35 := by decide +kernel

def angular43 : List Row := givenAngular 43
def pre43 : List Row := givenPre 43
theorem pre43_eq : precontract angular43 = pre43 := by decide +kernel

end Stage8Universal.D128.Basis
