import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row192_ok : agrees 192 = true := by decide +kernel
theorem row193_ok : agrees 193 = true := by decide +kernel
theorem row194_ok : agrees 194 = true := by decide +kernel
theorem row195_ok : agrees 195 = true := by decide +kernel
theorem row196_ok : agrees 196 = true := by decide +kernel
theorem row197_ok : agrees 197 = true := by decide +kernel
theorem row198_ok : agrees 198 = true := by decide +kernel
theorem row199_ok : agrees 199 = true := by decide +kernel
theorem row200_ok : agrees 200 = true := by decide +kernel
theorem row201_ok : agrees 201 = true := by decide +kernel
theorem row202_ok : agrees 202 = true := by decide +kernel
theorem row203_ok : agrees 203 = true := by decide +kernel
theorem row204_ok : agrees 204 = true := by decide +kernel
theorem row205_ok : agrees 205 = true := by decide +kernel
theorem row206_ok : agrees 206 = true := by decide +kernel
theorem row207_ok : agrees 207 = true := by decide +kernel

def radial12 : List Row := givenRadial 12
def radial44 : List Row := givenRadial 44
def radial76 : List Row := givenRadial 76

def angular12 : List Row := givenAngular 12
def pre12 : List Row := givenPre 12
theorem pre12_eq : precontract angular12 = pre12 := by decide +kernel

def angular44 : List Row := givenAngular 44
def pre44 : List Row := givenPre 44
theorem pre44_eq : precontract angular44 = pre44 := by decide +kernel

def angular76 : List Row := givenAngular 76
def pre76 : List Row := givenPre 76
theorem pre76_eq : precontract angular76 = pre76 := by decide +kernel

def angular108 : List Row := givenAngular 108
def pre108 : List Row := givenPre 108
theorem pre108_eq : precontract angular108 = pre108 := by decide +kernel

def angular140 : List Row := givenAngular 140
def pre140 : List Row := givenPre 140
theorem pre140_eq : precontract angular140 = pre140 := by decide +kernel

def angular172 : List Row := givenAngular 172
def pre172 : List Row := givenPre 172
theorem pre172_eq : precontract angular172 = pre172 := by decide +kernel

end Stage8Universal.D512.Basis
