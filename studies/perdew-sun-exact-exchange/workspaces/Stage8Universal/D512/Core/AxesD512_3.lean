import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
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
def radial35 : List Row := givenRadial 35
def radial67 : List Row := givenRadial 67

def angular3 : List Row := givenAngular 3
def pre3 : List Row := givenPre 3
theorem pre3_eq : precontract angular3 = pre3 := by decide +kernel

def angular35 : List Row := givenAngular 35
def pre35 : List Row := givenPre 35
theorem pre35_eq : precontract angular35 = pre35 := by decide +kernel

def angular67 : List Row := givenAngular 67
def pre67 : List Row := givenPre 67
theorem pre67_eq : precontract angular67 = pre67 := by decide +kernel

def angular99 : List Row := givenAngular 99
def pre99 : List Row := givenPre 99
theorem pre99_eq : precontract angular99 = pre99 := by decide +kernel

def angular131 : List Row := givenAngular 131
def pre131 : List Row := givenPre 131
theorem pre131_eq : precontract angular131 = pre131 := by decide +kernel

def angular163 : List Row := givenAngular 163
def pre163 : List Row := givenPre 163
theorem pre163_eq : precontract angular163 = pre163 := by decide +kernel

end Stage8Universal.D512.Basis
