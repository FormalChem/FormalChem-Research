import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row368_ok : agrees 368 = true := by decide +kernel
theorem row369_ok : agrees 369 = true := by decide +kernel
theorem row370_ok : agrees 370 = true := by decide +kernel
theorem row371_ok : agrees 371 = true := by decide +kernel
theorem row372_ok : agrees 372 = true := by decide +kernel
theorem row373_ok : agrees 373 = true := by decide +kernel
theorem row374_ok : agrees 374 = true := by decide +kernel
theorem row375_ok : agrees 375 = true := by decide +kernel
theorem row376_ok : agrees 376 = true := by decide +kernel
theorem row377_ok : agrees 377 = true := by decide +kernel
theorem row378_ok : agrees 378 = true := by decide +kernel
theorem row379_ok : agrees 379 = true := by decide +kernel
theorem row380_ok : agrees 380 = true := by decide +kernel
theorem row381_ok : agrees 381 = true := by decide +kernel
theorem row382_ok : agrees 382 = true := by decide +kernel
theorem row383_ok : agrees 383 = true := by decide +kernel

def radial23 : List Row := givenRadial 23
def radial55 : List Row := givenRadial 55
def radial87 : List Row := givenRadial 87

def angular23 : List Row := givenAngular 23
def pre23 : List Row := givenPre 23
theorem pre23_eq : precontract angular23 = pre23 := by decide +kernel

def angular55 : List Row := givenAngular 55
def pre55 : List Row := givenPre 55
theorem pre55_eq : precontract angular55 = pre55 := by decide +kernel

def angular87 : List Row := givenAngular 87
def pre87 : List Row := givenPre 87
theorem pre87_eq : precontract angular87 = pre87 := by decide +kernel

def angular119 : List Row := givenAngular 119
def pre119 : List Row := givenPre 119
theorem pre119_eq : precontract angular119 = pre119 := by decide +kernel

def angular151 : List Row := givenAngular 151
def pre151 : List Row := givenPre 151
theorem pre151_eq : precontract angular151 = pre151 := by decide +kernel

def angular183 : List Row := givenAngular 183
def pre183 : List Row := givenPre 183
theorem pre183_eq : precontract angular183 = pre183 := by decide +kernel

end Stage8Universal.D512.Basis
