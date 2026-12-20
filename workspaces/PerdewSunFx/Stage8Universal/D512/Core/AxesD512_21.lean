import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row336_ok : agrees 336 = true := by decide +kernel
theorem row337_ok : agrees 337 = true := by decide +kernel
theorem row338_ok : agrees 338 = true := by decide +kernel
theorem row339_ok : agrees 339 = true := by decide +kernel
theorem row340_ok : agrees 340 = true := by decide +kernel
theorem row341_ok : agrees 341 = true := by decide +kernel
theorem row342_ok : agrees 342 = true := by decide +kernel
theorem row343_ok : agrees 343 = true := by decide +kernel
theorem row344_ok : agrees 344 = true := by decide +kernel
theorem row345_ok : agrees 345 = true := by decide +kernel
theorem row346_ok : agrees 346 = true := by decide +kernel
theorem row347_ok : agrees 347 = true := by decide +kernel
theorem row348_ok : agrees 348 = true := by decide +kernel
theorem row349_ok : agrees 349 = true := by decide +kernel
theorem row350_ok : agrees 350 = true := by decide +kernel
theorem row351_ok : agrees 351 = true := by decide +kernel

def radial21 : List Row := givenRadial 21
def radial53 : List Row := givenRadial 53
def radial85 : List Row := givenRadial 85

def angular21 : List Row := givenAngular 21
def pre21 : List Row := givenPre 21
theorem pre21_eq : precontract angular21 = pre21 := by decide +kernel

def angular53 : List Row := givenAngular 53
def pre53 : List Row := givenPre 53
theorem pre53_eq : precontract angular53 = pre53 := by decide +kernel

def angular85 : List Row := givenAngular 85
def pre85 : List Row := givenPre 85
theorem pre85_eq : precontract angular85 = pre85 := by decide +kernel

def angular117 : List Row := givenAngular 117
def pre117 : List Row := givenPre 117
theorem pre117_eq : precontract angular117 = pre117 := by decide +kernel

def angular149 : List Row := givenAngular 149
def pre149 : List Row := givenPre 149
theorem pre149_eq : precontract angular149 = pre149 := by decide +kernel

def angular181 : List Row := givenAngular 181
def pre181 : List Row := givenPre 181
theorem pre181_eq : precontract angular181 = pre181 := by decide +kernel

end Stage8Universal.D512.Basis
