import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row208_ok : agrees 208 = true := by decide +kernel
theorem row209_ok : agrees 209 = true := by decide +kernel
theorem row210_ok : agrees 210 = true := by decide +kernel
theorem row211_ok : agrees 211 = true := by decide +kernel
theorem row212_ok : agrees 212 = true := by decide +kernel
theorem row213_ok : agrees 213 = true := by decide +kernel
theorem row214_ok : agrees 214 = true := by decide +kernel
theorem row215_ok : agrees 215 = true := by decide +kernel
theorem row216_ok : agrees 216 = true := by decide +kernel
theorem row217_ok : agrees 217 = true := by decide +kernel
theorem row218_ok : agrees 218 = true := by decide +kernel
theorem row219_ok : agrees 219 = true := by decide +kernel
theorem row220_ok : agrees 220 = true := by decide +kernel
theorem row221_ok : agrees 221 = true := by decide +kernel
theorem row222_ok : agrees 222 = true := by decide +kernel
theorem row223_ok : agrees 223 = true := by decide +kernel

def radial13 : List Row := givenRadial 13
def radial45 : List Row := givenRadial 45
def radial77 : List Row := givenRadial 77

def angular13 : List Row := givenAngular 13
def pre13 : List Row := givenPre 13
theorem pre13_eq : precontract angular13 = pre13 := by decide +kernel

def angular45 : List Row := givenAngular 45
def pre45 : List Row := givenPre 45
theorem pre45_eq : precontract angular45 = pre45 := by decide +kernel

def angular77 : List Row := givenAngular 77
def pre77 : List Row := givenPre 77
theorem pre77_eq : precontract angular77 = pre77 := by decide +kernel

def angular109 : List Row := givenAngular 109
def pre109 : List Row := givenPre 109
theorem pre109_eq : precontract angular109 = pre109 := by decide +kernel

def angular141 : List Row := givenAngular 141
def pre141 : List Row := givenPre 141
theorem pre141_eq : precontract angular141 = pre141 := by decide +kernel

def angular173 : List Row := givenAngular 173
def pre173 : List Row := givenPre 173
theorem pre173_eq : precontract angular173 = pre173 := by decide +kernel

end Stage8Universal.D512.Basis
