import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row96_ok : agrees 96 = true := by decide +kernel
theorem row97_ok : agrees 97 = true := by decide +kernel
theorem row98_ok : agrees 98 = true := by decide +kernel
theorem row99_ok : agrees 99 = true := by decide +kernel
theorem row100_ok : agrees 100 = true := by decide +kernel
theorem row101_ok : agrees 101 = true := by decide +kernel
theorem row102_ok : agrees 102 = true := by decide +kernel
theorem row103_ok : agrees 103 = true := by decide +kernel
theorem row104_ok : agrees 104 = true := by decide +kernel
theorem row105_ok : agrees 105 = true := by decide +kernel
theorem row106_ok : agrees 106 = true := by decide +kernel
theorem row107_ok : agrees 107 = true := by decide +kernel
theorem row108_ok : agrees 108 = true := by decide +kernel
theorem row109_ok : agrees 109 = true := by decide +kernel
theorem row110_ok : agrees 110 = true := by decide +kernel
theorem row111_ok : agrees 111 = true := by decide +kernel

def radial6 : List Row := givenRadial 6
def radial38 : List Row := givenRadial 38
def radial70 : List Row := givenRadial 70

def angular6 : List Row := givenAngular 6
def pre6 : List Row := givenPre 6
theorem pre6_eq : precontract angular6 = pre6 := by decide +kernel

def angular38 : List Row := givenAngular 38
def pre38 : List Row := givenPre 38
theorem pre38_eq : precontract angular38 = pre38 := by decide +kernel

def angular70 : List Row := givenAngular 70
def pre70 : List Row := givenPre 70
theorem pre70_eq : precontract angular70 = pre70 := by decide +kernel

def angular102 : List Row := givenAngular 102
def pre102 : List Row := givenPre 102
theorem pre102_eq : precontract angular102 = pre102 := by decide +kernel

def angular134 : List Row := givenAngular 134
def pre134 : List Row := givenPre 134
theorem pre134_eq : precontract angular134 = pre134 := by decide +kernel

def angular166 : List Row := givenAngular 166
def pre166 : List Row := givenPre 166
theorem pre166_eq : precontract angular166 = pre166 := by decide +kernel

end Stage8Universal.D512.Basis
