import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row224_ok : agrees 224 = true := by decide +kernel
theorem row225_ok : agrees 225 = true := by decide +kernel
theorem row226_ok : agrees 226 = true := by decide +kernel
theorem row227_ok : agrees 227 = true := by decide +kernel
theorem row228_ok : agrees 228 = true := by decide +kernel
theorem row229_ok : agrees 229 = true := by decide +kernel
theorem row230_ok : agrees 230 = true := by decide +kernel
theorem row231_ok : agrees 231 = true := by decide +kernel
theorem row232_ok : agrees 232 = true := by decide +kernel
theorem row233_ok : agrees 233 = true := by decide +kernel
theorem row234_ok : agrees 234 = true := by decide +kernel
theorem row235_ok : agrees 235 = true := by decide +kernel
theorem row236_ok : agrees 236 = true := by decide +kernel
theorem row237_ok : agrees 237 = true := by decide +kernel
theorem row238_ok : agrees 238 = true := by decide +kernel
theorem row239_ok : agrees 239 = true := by decide +kernel

def radial14 : List Row := givenRadial 14
def radial46 : List Row := givenRadial 46
def radial78 : List Row := givenRadial 78

def angular14 : List Row := givenAngular 14
def pre14 : List Row := givenPre 14
theorem pre14_eq : precontract angular14 = pre14 := by decide +kernel

def angular46 : List Row := givenAngular 46
def pre46 : List Row := givenPre 46
theorem pre46_eq : precontract angular46 = pre46 := by decide +kernel

def angular78 : List Row := givenAngular 78
def pre78 : List Row := givenPre 78
theorem pre78_eq : precontract angular78 = pre78 := by decide +kernel

def angular110 : List Row := givenAngular 110
def pre110 : List Row := givenPre 110
theorem pre110_eq : precontract angular110 = pre110 := by decide +kernel

def angular142 : List Row := givenAngular 142
def pre142 : List Row := givenPre 142
theorem pre142_eq : precontract angular142 = pre142 := by decide +kernel

def angular174 : List Row := givenAngular 174
def pre174 : List Row := givenPre 174
theorem pre174_eq : precontract angular174 = pre174 := by decide +kernel

end Stage8Universal.D512.Basis
