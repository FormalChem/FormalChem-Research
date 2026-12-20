import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row384_ok : agrees 384 = true := by decide +kernel
theorem row385_ok : agrees 385 = true := by decide +kernel
theorem row386_ok : agrees 386 = true := by decide +kernel
theorem row387_ok : agrees 387 = true := by decide +kernel
theorem row388_ok : agrees 388 = true := by decide +kernel
theorem row389_ok : agrees 389 = true := by decide +kernel
theorem row390_ok : agrees 390 = true := by decide +kernel
theorem row391_ok : agrees 391 = true := by decide +kernel
theorem row392_ok : agrees 392 = true := by decide +kernel
theorem row393_ok : agrees 393 = true := by decide +kernel
theorem row394_ok : agrees 394 = true := by decide +kernel
theorem row395_ok : agrees 395 = true := by decide +kernel
theorem row396_ok : agrees 396 = true := by decide +kernel
theorem row397_ok : agrees 397 = true := by decide +kernel
theorem row398_ok : agrees 398 = true := by decide +kernel
theorem row399_ok : agrees 399 = true := by decide +kernel

def radial24 : List Row := givenRadial 24
def radial56 : List Row := givenRadial 56
def radial88 : List Row := givenRadial 88

def angular24 : List Row := givenAngular 24
def pre24 : List Row := givenPre 24
theorem pre24_eq : precontract angular24 = pre24 := by decide +kernel

def angular56 : List Row := givenAngular 56
def pre56 : List Row := givenPre 56
theorem pre56_eq : precontract angular56 = pre56 := by decide +kernel

def angular88 : List Row := givenAngular 88
def pre88 : List Row := givenPre 88
theorem pre88_eq : precontract angular88 = pre88 := by decide +kernel

def angular120 : List Row := givenAngular 120
def pre120 : List Row := givenPre 120
theorem pre120_eq : precontract angular120 = pre120 := by decide +kernel

def angular152 : List Row := givenAngular 152
def pre152 : List Row := givenPre 152
theorem pre152_eq : precontract angular152 = pre152 := by decide +kernel

def angular184 : List Row := givenAngular 184
def pre184 : List Row := givenPre 184
theorem pre184_eq : precontract angular184 = pre184 := by decide +kernel

end Stage8Universal.D512.Basis
