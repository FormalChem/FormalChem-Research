import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row112_ok : agrees 112 = true := by decide +kernel
theorem row113_ok : agrees 113 = true := by decide +kernel
theorem row114_ok : agrees 114 = true := by decide +kernel
theorem row115_ok : agrees 115 = true := by decide +kernel
theorem row116_ok : agrees 116 = true := by decide +kernel
theorem row117_ok : agrees 117 = true := by decide +kernel
theorem row118_ok : agrees 118 = true := by decide +kernel
theorem row119_ok : agrees 119 = true := by decide +kernel
theorem row120_ok : agrees 120 = true := by decide +kernel
theorem row121_ok : agrees 121 = true := by decide +kernel
theorem row122_ok : agrees 122 = true := by decide +kernel
theorem row123_ok : agrees 123 = true := by decide +kernel
theorem row124_ok : agrees 124 = true := by decide +kernel
theorem row125_ok : agrees 125 = true := by decide +kernel
theorem row126_ok : agrees 126 = true := by decide +kernel
theorem row127_ok : agrees 127 = true := by decide +kernel
theorem row128_ok : agrees 128 = true := by decide +kernel
theorem row129_ok : agrees 129 = true := by decide +kernel

def radial7 : List Row := givenRadial 7
def radial15 : List Row := givenRadial 15
def radial23 : List Row := givenRadial 23

def angular7 : List Row := givenAngular 7
def pre7 : List Row := givenPre 7
theorem pre7_eq : precontract angular7 = pre7 := by decide +kernel

def angular15 : List Row := givenAngular 15
def pre15 : List Row := givenPre 15
theorem pre15_eq : precontract angular15 = pre15 := by decide +kernel

def angular23 : List Row := givenAngular 23
def pre23 : List Row := givenPre 23
theorem pre23_eq : precontract angular23 = pre23 := by decide +kernel

def angular31 : List Row := givenAngular 31
def pre31 : List Row := givenPre 31
theorem pre31_eq : precontract angular31 = pre31 := by decide +kernel

def angular39 : List Row := givenAngular 39
def pre39 : List Row := givenPre 39
theorem pre39_eq : precontract angular39 = pre39 := by decide +kernel

def angular47 : List Row := givenAngular 47
def pre47 : List Row := givenPre 47
theorem pre47_eq : precontract angular47 = pre47 := by decide +kernel

end Stage8Universal.D128.Basis
