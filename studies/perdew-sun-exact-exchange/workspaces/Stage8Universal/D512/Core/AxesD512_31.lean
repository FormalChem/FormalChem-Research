import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row496_ok : agrees 496 = true := by decide +kernel
theorem row497_ok : agrees 497 = true := by decide +kernel
theorem row498_ok : agrees 498 = true := by decide +kernel
theorem row499_ok : agrees 499 = true := by decide +kernel
theorem row500_ok : agrees 500 = true := by decide +kernel
theorem row501_ok : agrees 501 = true := by decide +kernel
theorem row502_ok : agrees 502 = true := by decide +kernel
theorem row503_ok : agrees 503 = true := by decide +kernel
theorem row504_ok : agrees 504 = true := by decide +kernel
theorem row505_ok : agrees 505 = true := by decide +kernel
theorem row506_ok : agrees 506 = true := by decide +kernel
theorem row507_ok : agrees 507 = true := by decide +kernel
theorem row508_ok : agrees 508 = true := by decide +kernel
theorem row509_ok : agrees 509 = true := by decide +kernel
theorem row510_ok : agrees 510 = true := by decide +kernel
theorem row511_ok : agrees 511 = true := by decide +kernel

def radial31 : List Row := givenRadial 31
def radial63 : List Row := givenRadial 63
def radial95 : List Row := givenRadial 95

def angular31 : List Row := givenAngular 31
def pre31 : List Row := givenPre 31
theorem pre31_eq : precontract angular31 = pre31 := by decide +kernel

def angular63 : List Row := givenAngular 63
def pre63 : List Row := givenPre 63
theorem pre63_eq : precontract angular63 = pre63 := by decide +kernel

def angular95 : List Row := givenAngular 95
def pre95 : List Row := givenPre 95
theorem pre95_eq : precontract angular95 = pre95 := by decide +kernel

def angular127 : List Row := givenAngular 127
def pre127 : List Row := givenPre 127
theorem pre127_eq : precontract angular127 = pre127 := by decide +kernel

def angular159 : List Row := givenAngular 159
def pre159 : List Row := givenPre 159
theorem pre159_eq : precontract angular159 = pre159 := by decide +kernel

def angular191 : List Row := givenAngular 191
def pre191 : List Row := givenPre 191
theorem pre191_eq : precontract angular191 = pre191 := by decide +kernel

end Stage8Universal.D512.Basis
