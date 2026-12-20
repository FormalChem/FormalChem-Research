import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row432_ok : agrees 432 = true := by decide +kernel
theorem row433_ok : agrees 433 = true := by decide +kernel
theorem row434_ok : agrees 434 = true := by decide +kernel
theorem row435_ok : agrees 435 = true := by decide +kernel
theorem row436_ok : agrees 436 = true := by decide +kernel
theorem row437_ok : agrees 437 = true := by decide +kernel
theorem row438_ok : agrees 438 = true := by decide +kernel
theorem row439_ok : agrees 439 = true := by decide +kernel
theorem row440_ok : agrees 440 = true := by decide +kernel
theorem row441_ok : agrees 441 = true := by decide +kernel
theorem row442_ok : agrees 442 = true := by decide +kernel
theorem row443_ok : agrees 443 = true := by decide +kernel
theorem row444_ok : agrees 444 = true := by decide +kernel
theorem row445_ok : agrees 445 = true := by decide +kernel
theorem row446_ok : agrees 446 = true := by decide +kernel
theorem row447_ok : agrees 447 = true := by decide +kernel

def radial27 : List Row := givenRadial 27
def radial59 : List Row := givenRadial 59
def radial91 : List Row := givenRadial 91

def angular27 : List Row := givenAngular 27
def pre27 : List Row := givenPre 27
theorem pre27_eq : precontract angular27 = pre27 := by decide +kernel

def angular59 : List Row := givenAngular 59
def pre59 : List Row := givenPre 59
theorem pre59_eq : precontract angular59 = pre59 := by decide +kernel

def angular91 : List Row := givenAngular 91
def pre91 : List Row := givenPre 91
theorem pre91_eq : precontract angular91 = pre91 := by decide +kernel

def angular123 : List Row := givenAngular 123
def pre123 : List Row := givenPre 123
theorem pre123_eq : precontract angular123 = pre123 := by decide +kernel

def angular155 : List Row := givenAngular 155
def pre155 : List Row := givenPre 155
theorem pre155_eq : precontract angular155 = pre155 := by decide +kernel

def angular187 : List Row := givenAngular 187
def pre187 : List Row := givenPre 187
theorem pre187_eq : precontract angular187 = pre187 := by decide +kernel

end Stage8Universal.D512.Basis
