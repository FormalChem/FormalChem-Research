import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row352_ok : agrees 352 = true := by decide +kernel
theorem row353_ok : agrees 353 = true := by decide +kernel
theorem row354_ok : agrees 354 = true := by decide +kernel
theorem row355_ok : agrees 355 = true := by decide +kernel
theorem row356_ok : agrees 356 = true := by decide +kernel
theorem row357_ok : agrees 357 = true := by decide +kernel
theorem row358_ok : agrees 358 = true := by decide +kernel
theorem row359_ok : agrees 359 = true := by decide +kernel
theorem row360_ok : agrees 360 = true := by decide +kernel
theorem row361_ok : agrees 361 = true := by decide +kernel
theorem row362_ok : agrees 362 = true := by decide +kernel
theorem row363_ok : agrees 363 = true := by decide +kernel
theorem row364_ok : agrees 364 = true := by decide +kernel
theorem row365_ok : agrees 365 = true := by decide +kernel
theorem row366_ok : agrees 366 = true := by decide +kernel
theorem row367_ok : agrees 367 = true := by decide +kernel

def radial22 : List Row := givenRadial 22
def radial54 : List Row := givenRadial 54
def radial86 : List Row := givenRadial 86

def angular22 : List Row := givenAngular 22
def pre22 : List Row := givenPre 22
theorem pre22_eq : precontract angular22 = pre22 := by decide +kernel

def angular54 : List Row := givenAngular 54
def pre54 : List Row := givenPre 54
theorem pre54_eq : precontract angular54 = pre54 := by decide +kernel

def angular86 : List Row := givenAngular 86
def pre86 : List Row := givenPre 86
theorem pre86_eq : precontract angular86 = pre86 := by decide +kernel

def angular118 : List Row := givenAngular 118
def pre118 : List Row := givenPre 118
theorem pre118_eq : precontract angular118 = pre118 := by decide +kernel

def angular150 : List Row := givenAngular 150
def pre150 : List Row := givenPre 150
theorem pre150_eq : precontract angular150 = pre150 := by decide +kernel

def angular182 : List Row := givenAngular 182
def pre182 : List Row := givenPre 182
theorem pre182_eq : precontract angular182 = pre182 := by decide +kernel

end Stage8Universal.D512.Basis
