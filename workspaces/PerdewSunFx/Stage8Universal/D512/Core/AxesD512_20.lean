import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row320_ok : agrees 320 = true := by decide +kernel
theorem row321_ok : agrees 321 = true := by decide +kernel
theorem row322_ok : agrees 322 = true := by decide +kernel
theorem row323_ok : agrees 323 = true := by decide +kernel
theorem row324_ok : agrees 324 = true := by decide +kernel
theorem row325_ok : agrees 325 = true := by decide +kernel
theorem row326_ok : agrees 326 = true := by decide +kernel
theorem row327_ok : agrees 327 = true := by decide +kernel
theorem row328_ok : agrees 328 = true := by decide +kernel
theorem row329_ok : agrees 329 = true := by decide +kernel
theorem row330_ok : agrees 330 = true := by decide +kernel
theorem row331_ok : agrees 331 = true := by decide +kernel
theorem row332_ok : agrees 332 = true := by decide +kernel
theorem row333_ok : agrees 333 = true := by decide +kernel
theorem row334_ok : agrees 334 = true := by decide +kernel
theorem row335_ok : agrees 335 = true := by decide +kernel

def radial20 : List Row := givenRadial 20
def radial52 : List Row := givenRadial 52
def radial84 : List Row := givenRadial 84

def angular20 : List Row := givenAngular 20
def pre20 : List Row := givenPre 20
theorem pre20_eq : precontract angular20 = pre20 := by decide +kernel

def angular52 : List Row := givenAngular 52
def pre52 : List Row := givenPre 52
theorem pre52_eq : precontract angular52 = pre52 := by decide +kernel

def angular84 : List Row := givenAngular 84
def pre84 : List Row := givenPre 84
theorem pre84_eq : precontract angular84 = pre84 := by decide +kernel

def angular116 : List Row := givenAngular 116
def pre116 : List Row := givenPre 116
theorem pre116_eq : precontract angular116 = pre116 := by decide +kernel

def angular148 : List Row := givenAngular 148
def pre148 : List Row := givenPre 148
theorem pre148_eq : precontract angular148 = pre148 := by decide +kernel

def angular180 : List Row := givenAngular 180
def pre180 : List Row := givenPre 180
theorem pre180_eq : precontract angular180 = pre180 := by decide +kernel

end Stage8Universal.D512.Basis
