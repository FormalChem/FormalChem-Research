import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row448_ok : agrees 448 = true := by decide +kernel
theorem row449_ok : agrees 449 = true := by decide +kernel
theorem row450_ok : agrees 450 = true := by decide +kernel
theorem row451_ok : agrees 451 = true := by decide +kernel
theorem row452_ok : agrees 452 = true := by decide +kernel
theorem row453_ok : agrees 453 = true := by decide +kernel
theorem row454_ok : agrees 454 = true := by decide +kernel
theorem row455_ok : agrees 455 = true := by decide +kernel
theorem row456_ok : agrees 456 = true := by decide +kernel
theorem row457_ok : agrees 457 = true := by decide +kernel
theorem row458_ok : agrees 458 = true := by decide +kernel
theorem row459_ok : agrees 459 = true := by decide +kernel
theorem row460_ok : agrees 460 = true := by decide +kernel
theorem row461_ok : agrees 461 = true := by decide +kernel
theorem row462_ok : agrees 462 = true := by decide +kernel
theorem row463_ok : agrees 463 = true := by decide +kernel

def radial28 : List Row := givenRadial 28
def radial60 : List Row := givenRadial 60
def radial92 : List Row := givenRadial 92

def angular28 : List Row := givenAngular 28
def pre28 : List Row := givenPre 28
theorem pre28_eq : precontract angular28 = pre28 := by decide +kernel

def angular60 : List Row := givenAngular 60
def pre60 : List Row := givenPre 60
theorem pre60_eq : precontract angular60 = pre60 := by decide +kernel

def angular92 : List Row := givenAngular 92
def pre92 : List Row := givenPre 92
theorem pre92_eq : precontract angular92 = pre92 := by decide +kernel

def angular124 : List Row := givenAngular 124
def pre124 : List Row := givenPre 124
theorem pre124_eq : precontract angular124 = pre124 := by decide +kernel

def angular156 : List Row := givenAngular 156
def pre156 : List Row := givenPre 156
theorem pre156_eq : precontract angular156 = pre156 := by decide +kernel

def angular188 : List Row := givenAngular 188
def pre188 : List Row := givenPre 188
theorem pre188_eq : precontract angular188 = pre188 := by decide +kernel

end Stage8Universal.D512.Basis
