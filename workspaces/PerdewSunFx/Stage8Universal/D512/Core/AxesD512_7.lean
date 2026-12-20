import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row112_ok : agrees 112 = true := by decide +kernel
theorem row113_ok : agrees 113 = true := by decide +kernel
theorem row114_ok : agrees 114 = true := by decide +kernel
theorem row115_ok : agrees 115 = true := by decide +kernel
theorem row116_ok : agrees 116 = true := by decide +kernel
theorem row117_ok : agrees 117 = true := by decide +kernel
theorem row118_ok : agrees 118 = true := by decide +kernel
theorem row119_ok : agrees 119 = true := by decide +kernel
theorem row120_ok : agrees 120 = true := by decide +kernel
theorem row121_ok : agrees 121 = true := by decide +kernel
theorem row122_ok : agrees 122 = true := by decide +kernel
theorem row123_ok : agrees 123 = true := by decide +kernel
theorem row124_ok : agrees 124 = true := by decide +kernel
theorem row125_ok : agrees 125 = true := by decide +kernel
theorem row126_ok : agrees 126 = true := by decide +kernel
theorem row127_ok : agrees 127 = true := by decide +kernel

def radial7 : List Row := givenRadial 7
def radial39 : List Row := givenRadial 39
def radial71 : List Row := givenRadial 71

def angular7 : List Row := givenAngular 7
def pre7 : List Row := givenPre 7
theorem pre7_eq : precontract angular7 = pre7 := by decide +kernel

def angular39 : List Row := givenAngular 39
def pre39 : List Row := givenPre 39
theorem pre39_eq : precontract angular39 = pre39 := by decide +kernel

def angular71 : List Row := givenAngular 71
def pre71 : List Row := givenPre 71
theorem pre71_eq : precontract angular71 = pre71 := by decide +kernel

def angular103 : List Row := givenAngular 103
def pre103 : List Row := givenPre 103
theorem pre103_eq : precontract angular103 = pre103 := by decide +kernel

def angular135 : List Row := givenAngular 135
def pre135 : List Row := givenPre 135
theorem pre135_eq : precontract angular135 = pre135 := by decide +kernel

def angular167 : List Row := givenAngular 167
def pre167 : List Row := givenPre 167
theorem pre167_eq : precontract angular167 = pre167 := by decide +kernel

end Stage8Universal.D512.Basis
