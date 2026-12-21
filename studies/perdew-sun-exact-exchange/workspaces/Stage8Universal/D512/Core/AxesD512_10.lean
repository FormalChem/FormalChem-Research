import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row160_ok : agrees 160 = true := by decide +kernel
theorem row161_ok : agrees 161 = true := by decide +kernel
theorem row162_ok : agrees 162 = true := by decide +kernel
theorem row163_ok : agrees 163 = true := by decide +kernel
theorem row164_ok : agrees 164 = true := by decide +kernel
theorem row165_ok : agrees 165 = true := by decide +kernel
theorem row166_ok : agrees 166 = true := by decide +kernel
theorem row167_ok : agrees 167 = true := by decide +kernel
theorem row168_ok : agrees 168 = true := by decide +kernel
theorem row169_ok : agrees 169 = true := by decide +kernel
theorem row170_ok : agrees 170 = true := by decide +kernel
theorem row171_ok : agrees 171 = true := by decide +kernel
theorem row172_ok : agrees 172 = true := by decide +kernel
theorem row173_ok : agrees 173 = true := by decide +kernel
theorem row174_ok : agrees 174 = true := by decide +kernel
theorem row175_ok : agrees 175 = true := by decide +kernel

def radial10 : List Row := givenRadial 10
def radial42 : List Row := givenRadial 42
def radial74 : List Row := givenRadial 74

def angular10 : List Row := givenAngular 10
def pre10 : List Row := givenPre 10
theorem pre10_eq : precontract angular10 = pre10 := by decide +kernel

def angular42 : List Row := givenAngular 42
def pre42 : List Row := givenPre 42
theorem pre42_eq : precontract angular42 = pre42 := by decide +kernel

def angular74 : List Row := givenAngular 74
def pre74 : List Row := givenPre 74
theorem pre74_eq : precontract angular74 = pre74 := by decide +kernel

def angular106 : List Row := givenAngular 106
def pre106 : List Row := givenPre 106
theorem pre106_eq : precontract angular106 = pre106 := by decide +kernel

def angular138 : List Row := givenAngular 138
def pre138 : List Row := givenPre 138
theorem pre138_eq : precontract angular138 = pre138 := by decide +kernel

def angular170 : List Row := givenAngular 170
def pre170 : List Row := givenPre 170
theorem pre170_eq : precontract angular170 = pre170 := by decide +kernel

end Stage8Universal.D512.Basis
