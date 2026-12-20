import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row272_ok : agrees 272 = true := by decide +kernel
theorem row273_ok : agrees 273 = true := by decide +kernel
theorem row274_ok : agrees 274 = true := by decide +kernel
theorem row275_ok : agrees 275 = true := by decide +kernel
theorem row276_ok : agrees 276 = true := by decide +kernel
theorem row277_ok : agrees 277 = true := by decide +kernel
theorem row278_ok : agrees 278 = true := by decide +kernel
theorem row279_ok : agrees 279 = true := by decide +kernel
theorem row280_ok : agrees 280 = true := by decide +kernel
theorem row281_ok : agrees 281 = true := by decide +kernel
theorem row282_ok : agrees 282 = true := by decide +kernel
theorem row283_ok : agrees 283 = true := by decide +kernel
theorem row284_ok : agrees 284 = true := by decide +kernel
theorem row285_ok : agrees 285 = true := by decide +kernel
theorem row286_ok : agrees 286 = true := by decide +kernel
theorem row287_ok : agrees 287 = true := by decide +kernel

def radial17 : List Row := givenRadial 17
def radial49 : List Row := givenRadial 49
def radial81 : List Row := givenRadial 81

def angular17 : List Row := givenAngular 17
def pre17 : List Row := givenPre 17
theorem pre17_eq : precontract angular17 = pre17 := by decide +kernel

def angular49 : List Row := givenAngular 49
def pre49 : List Row := givenPre 49
theorem pre49_eq : precontract angular49 = pre49 := by decide +kernel

def angular81 : List Row := givenAngular 81
def pre81 : List Row := givenPre 81
theorem pre81_eq : precontract angular81 = pre81 := by decide +kernel

def angular113 : List Row := givenAngular 113
def pre113 : List Row := givenPre 113
theorem pre113_eq : precontract angular113 = pre113 := by decide +kernel

def angular145 : List Row := givenAngular 145
def pre145 : List Row := givenPre 145
theorem pre145_eq : precontract angular145 = pre145 := by decide +kernel

def angular177 : List Row := givenAngular 177
def pre177 : List Row := givenPre 177
theorem pre177_eq : precontract angular177 = pre177 := by decide +kernel

end Stage8Universal.D512.Basis
