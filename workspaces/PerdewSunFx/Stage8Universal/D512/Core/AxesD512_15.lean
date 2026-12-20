import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row240_ok : agrees 240 = true := by decide +kernel
theorem row241_ok : agrees 241 = true := by decide +kernel
theorem row242_ok : agrees 242 = true := by decide +kernel
theorem row243_ok : agrees 243 = true := by decide +kernel
theorem row244_ok : agrees 244 = true := by decide +kernel
theorem row245_ok : agrees 245 = true := by decide +kernel
theorem row246_ok : agrees 246 = true := by decide +kernel
theorem row247_ok : agrees 247 = true := by decide +kernel
theorem row248_ok : agrees 248 = true := by decide +kernel
theorem row249_ok : agrees 249 = true := by decide +kernel
theorem row250_ok : agrees 250 = true := by decide +kernel
theorem row251_ok : agrees 251 = true := by decide +kernel
theorem row252_ok : agrees 252 = true := by decide +kernel
theorem row253_ok : agrees 253 = true := by decide +kernel
theorem row254_ok : agrees 254 = true := by decide +kernel
theorem row255_ok : agrees 255 = true := by decide +kernel

def radial15 : List Row := givenRadial 15
def radial47 : List Row := givenRadial 47
def radial79 : List Row := givenRadial 79

def angular15 : List Row := givenAngular 15
def pre15 : List Row := givenPre 15
theorem pre15_eq : precontract angular15 = pre15 := by decide +kernel

def angular47 : List Row := givenAngular 47
def pre47 : List Row := givenPre 47
theorem pre47_eq : precontract angular47 = pre47 := by decide +kernel

def angular79 : List Row := givenAngular 79
def pre79 : List Row := givenPre 79
theorem pre79_eq : precontract angular79 = pre79 := by decide +kernel

def angular111 : List Row := givenAngular 111
def pre111 : List Row := givenPre 111
theorem pre111_eq : precontract angular111 = pre111 := by decide +kernel

def angular143 : List Row := givenAngular 143
def pre143 : List Row := givenPre 143
theorem pre143_eq : precontract angular143 = pre143 := by decide +kernel

def angular175 : List Row := givenAngular 175
def pre175 : List Row := givenPre 175
theorem pre175_eq : precontract angular175 = pre175 := by decide +kernel

end Stage8Universal.D512.Basis
