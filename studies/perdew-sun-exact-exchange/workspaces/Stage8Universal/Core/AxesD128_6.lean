import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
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
def radial14 : List Row := givenRadial 14
def radial22 : List Row := givenRadial 22

def angular6 : List Row := givenAngular 6
def pre6 : List Row := givenPre 6
theorem pre6_eq : precontract angular6 = pre6 := by decide +kernel

def angular14 : List Row := givenAngular 14
def pre14 : List Row := givenPre 14
theorem pre14_eq : precontract angular14 = pre14 := by decide +kernel

def angular22 : List Row := givenAngular 22
def pre22 : List Row := givenPre 22
theorem pre22_eq : precontract angular22 = pre22 := by decide +kernel

def angular30 : List Row := givenAngular 30
def pre30 : List Row := givenPre 30
theorem pre30_eq : precontract angular30 = pre30 := by decide +kernel

def angular38 : List Row := givenAngular 38
def pre38 : List Row := givenPre 38
theorem pre38_eq : precontract angular38 = pre38 := by decide +kernel

def angular46 : List Row := givenAngular 46
def pre46 : List Row := givenPre 46
theorem pre46_eq : precontract angular46 = pre46 := by decide +kernel

end Stage8Universal.D128.Basis
