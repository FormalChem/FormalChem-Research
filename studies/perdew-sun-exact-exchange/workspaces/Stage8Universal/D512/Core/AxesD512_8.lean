import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row128_ok : agrees 128 = true := by decide +kernel
theorem row129_ok : agrees 129 = true := by decide +kernel
theorem row130_ok : agrees 130 = true := by decide +kernel
theorem row131_ok : agrees 131 = true := by decide +kernel
theorem row132_ok : agrees 132 = true := by decide +kernel
theorem row133_ok : agrees 133 = true := by decide +kernel
theorem row134_ok : agrees 134 = true := by decide +kernel
theorem row135_ok : agrees 135 = true := by decide +kernel
theorem row136_ok : agrees 136 = true := by decide +kernel
theorem row137_ok : agrees 137 = true := by decide +kernel
theorem row138_ok : agrees 138 = true := by decide +kernel
theorem row139_ok : agrees 139 = true := by decide +kernel
theorem row140_ok : agrees 140 = true := by decide +kernel
theorem row141_ok : agrees 141 = true := by decide +kernel
theorem row142_ok : agrees 142 = true := by decide +kernel
theorem row143_ok : agrees 143 = true := by decide +kernel

def radial8 : List Row := givenRadial 8
def radial40 : List Row := givenRadial 40
def radial72 : List Row := givenRadial 72

def angular8 : List Row := givenAngular 8
def pre8 : List Row := givenPre 8
theorem pre8_eq : precontract angular8 = pre8 := by decide +kernel

def angular40 : List Row := givenAngular 40
def pre40 : List Row := givenPre 40
theorem pre40_eq : precontract angular40 = pre40 := by decide +kernel

def angular72 : List Row := givenAngular 72
def pre72 : List Row := givenPre 72
theorem pre72_eq : precontract angular72 = pre72 := by decide +kernel

def angular104 : List Row := givenAngular 104
def pre104 : List Row := givenPre 104
theorem pre104_eq : precontract angular104 = pre104 := by decide +kernel

def angular136 : List Row := givenAngular 136
def pre136 : List Row := givenPre 136
theorem pre136_eq : precontract angular136 = pre136 := by decide +kernel

def angular168 : List Row := givenAngular 168
def pre168 : List Row := givenPre 168
theorem pre168_eq : precontract angular168 = pre168 := by decide +kernel

end Stage8Universal.D512.Basis
