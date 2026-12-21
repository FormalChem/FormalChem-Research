import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row464_ok : agrees 464 = true := by decide +kernel
theorem row465_ok : agrees 465 = true := by decide +kernel
theorem row466_ok : agrees 466 = true := by decide +kernel
theorem row467_ok : agrees 467 = true := by decide +kernel
theorem row468_ok : agrees 468 = true := by decide +kernel
theorem row469_ok : agrees 469 = true := by decide +kernel
theorem row470_ok : agrees 470 = true := by decide +kernel
theorem row471_ok : agrees 471 = true := by decide +kernel
theorem row472_ok : agrees 472 = true := by decide +kernel
theorem row473_ok : agrees 473 = true := by decide +kernel
theorem row474_ok : agrees 474 = true := by decide +kernel
theorem row475_ok : agrees 475 = true := by decide +kernel
theorem row476_ok : agrees 476 = true := by decide +kernel
theorem row477_ok : agrees 477 = true := by decide +kernel
theorem row478_ok : agrees 478 = true := by decide +kernel
theorem row479_ok : agrees 479 = true := by decide +kernel

def radial29 : List Row := givenRadial 29
def radial61 : List Row := givenRadial 61
def radial93 : List Row := givenRadial 93

def angular29 : List Row := givenAngular 29
def pre29 : List Row := givenPre 29
theorem pre29_eq : precontract angular29 = pre29 := by decide +kernel

def angular61 : List Row := givenAngular 61
def pre61 : List Row := givenPre 61
theorem pre61_eq : precontract angular61 = pre61 := by decide +kernel

def angular93 : List Row := givenAngular 93
def pre93 : List Row := givenPre 93
theorem pre93_eq : precontract angular93 = pre93 := by decide +kernel

def angular125 : List Row := givenAngular 125
def pre125 : List Row := givenPre 125
theorem pre125_eq : precontract angular125 = pre125 := by decide +kernel

def angular157 : List Row := givenAngular 157
def pre157 : List Row := givenPre 157
theorem pre157_eq : precontract angular157 = pre157 := by decide +kernel

def angular189 : List Row := givenAngular 189
def pre189 : List Row := givenPre 189
theorem pre189_eq : precontract angular189 = pre189 := by decide +kernel

end Stage8Universal.D512.Basis
