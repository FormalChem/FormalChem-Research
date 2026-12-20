import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row416_ok : agrees 416 = true := by decide +kernel
theorem row417_ok : agrees 417 = true := by decide +kernel
theorem row418_ok : agrees 418 = true := by decide +kernel
theorem row419_ok : agrees 419 = true := by decide +kernel
theorem row420_ok : agrees 420 = true := by decide +kernel
theorem row421_ok : agrees 421 = true := by decide +kernel
theorem row422_ok : agrees 422 = true := by decide +kernel
theorem row423_ok : agrees 423 = true := by decide +kernel
theorem row424_ok : agrees 424 = true := by decide +kernel
theorem row425_ok : agrees 425 = true := by decide +kernel
theorem row426_ok : agrees 426 = true := by decide +kernel
theorem row427_ok : agrees 427 = true := by decide +kernel
theorem row428_ok : agrees 428 = true := by decide +kernel
theorem row429_ok : agrees 429 = true := by decide +kernel
theorem row430_ok : agrees 430 = true := by decide +kernel
theorem row431_ok : agrees 431 = true := by decide +kernel

def radial26 : List Row := givenRadial 26
def radial58 : List Row := givenRadial 58
def radial90 : List Row := givenRadial 90

def angular26 : List Row := givenAngular 26
def pre26 : List Row := givenPre 26
theorem pre26_eq : precontract angular26 = pre26 := by decide +kernel

def angular58 : List Row := givenAngular 58
def pre58 : List Row := givenPre 58
theorem pre58_eq : precontract angular58 = pre58 := by decide +kernel

def angular90 : List Row := givenAngular 90
def pre90 : List Row := givenPre 90
theorem pre90_eq : precontract angular90 = pre90 := by decide +kernel

def angular122 : List Row := givenAngular 122
def pre122 : List Row := givenPre 122
theorem pre122_eq : precontract angular122 = pre122 := by decide +kernel

def angular154 : List Row := givenAngular 154
def pre154 : List Row := givenPre 154
theorem pre154_eq : precontract angular154 = pre154 := by decide +kernel

def angular186 : List Row := givenAngular 186
def pre186 : List Row := givenPre 186
theorem pre186_eq : precontract angular186 = pre186 := by decide +kernel

end Stage8Universal.D512.Basis
