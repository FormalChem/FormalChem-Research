import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row304_ok : agrees 304 = true := by decide +kernel
theorem row305_ok : agrees 305 = true := by decide +kernel
theorem row306_ok : agrees 306 = true := by decide +kernel
theorem row307_ok : agrees 307 = true := by decide +kernel
theorem row308_ok : agrees 308 = true := by decide +kernel
theorem row309_ok : agrees 309 = true := by decide +kernel
theorem row310_ok : agrees 310 = true := by decide +kernel
theorem row311_ok : agrees 311 = true := by decide +kernel
theorem row312_ok : agrees 312 = true := by decide +kernel
theorem row313_ok : agrees 313 = true := by decide +kernel
theorem row314_ok : agrees 314 = true := by decide +kernel
theorem row315_ok : agrees 315 = true := by decide +kernel
theorem row316_ok : agrees 316 = true := by decide +kernel
theorem row317_ok : agrees 317 = true := by decide +kernel
theorem row318_ok : agrees 318 = true := by decide +kernel
theorem row319_ok : agrees 319 = true := by decide +kernel

def radial19 : List Row := givenRadial 19
def radial51 : List Row := givenRadial 51
def radial83 : List Row := givenRadial 83

def angular19 : List Row := givenAngular 19
def pre19 : List Row := givenPre 19
theorem pre19_eq : precontract angular19 = pre19 := by decide +kernel

def angular51 : List Row := givenAngular 51
def pre51 : List Row := givenPre 51
theorem pre51_eq : precontract angular51 = pre51 := by decide +kernel

def angular83 : List Row := givenAngular 83
def pre83 : List Row := givenPre 83
theorem pre83_eq : precontract angular83 = pre83 := by decide +kernel

def angular115 : List Row := givenAngular 115
def pre115 : List Row := givenPre 115
theorem pre115_eq : precontract angular115 = pre115 := by decide +kernel

def angular147 : List Row := givenAngular 147
def pre147 : List Row := givenPre 147
theorem pre147_eq : precontract angular147 = pre147 := by decide +kernel

def angular179 : List Row := givenAngular 179
def pre179 : List Row := givenPre 179
theorem pre179_eq : precontract angular179 = pre179 := by decide +kernel

end Stage8Universal.D512.Basis
