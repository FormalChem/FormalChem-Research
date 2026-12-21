import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row480_ok : agrees 480 = true := by decide +kernel
theorem row481_ok : agrees 481 = true := by decide +kernel
theorem row482_ok : agrees 482 = true := by decide +kernel
theorem row483_ok : agrees 483 = true := by decide +kernel
theorem row484_ok : agrees 484 = true := by decide +kernel
theorem row485_ok : agrees 485 = true := by decide +kernel
theorem row486_ok : agrees 486 = true := by decide +kernel
theorem row487_ok : agrees 487 = true := by decide +kernel
theorem row488_ok : agrees 488 = true := by decide +kernel
theorem row489_ok : agrees 489 = true := by decide +kernel
theorem row490_ok : agrees 490 = true := by decide +kernel
theorem row491_ok : agrees 491 = true := by decide +kernel
theorem row492_ok : agrees 492 = true := by decide +kernel
theorem row493_ok : agrees 493 = true := by decide +kernel
theorem row494_ok : agrees 494 = true := by decide +kernel
theorem row495_ok : agrees 495 = true := by decide +kernel

def radial30 : List Row := givenRadial 30
def radial62 : List Row := givenRadial 62
def radial94 : List Row := givenRadial 94

def angular30 : List Row := givenAngular 30
def pre30 : List Row := givenPre 30
theorem pre30_eq : precontract angular30 = pre30 := by decide +kernel

def angular62 : List Row := givenAngular 62
def pre62 : List Row := givenPre 62
theorem pre62_eq : precontract angular62 = pre62 := by decide +kernel

def angular94 : List Row := givenAngular 94
def pre94 : List Row := givenPre 94
theorem pre94_eq : precontract angular94 = pre94 := by decide +kernel

def angular126 : List Row := givenAngular 126
def pre126 : List Row := givenPre 126
theorem pre126_eq : precontract angular126 = pre126 := by decide +kernel

def angular158 : List Row := givenAngular 158
def pre158 : List Row := givenPre 158
theorem pre158_eq : precontract angular158 = pre158 := by decide +kernel

def angular190 : List Row := givenAngular 190
def pre190 : List Row := givenPre 190
theorem pre190_eq : precontract angular190 = pre190 := by decide +kernel

end Stage8Universal.D512.Basis
