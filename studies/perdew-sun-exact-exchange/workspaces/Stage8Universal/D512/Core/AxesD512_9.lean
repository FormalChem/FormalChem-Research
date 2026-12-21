import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row144_ok : agrees 144 = true := by decide +kernel
theorem row145_ok : agrees 145 = true := by decide +kernel
theorem row146_ok : agrees 146 = true := by decide +kernel
theorem row147_ok : agrees 147 = true := by decide +kernel
theorem row148_ok : agrees 148 = true := by decide +kernel
theorem row149_ok : agrees 149 = true := by decide +kernel
theorem row150_ok : agrees 150 = true := by decide +kernel
theorem row151_ok : agrees 151 = true := by decide +kernel
theorem row152_ok : agrees 152 = true := by decide +kernel
theorem row153_ok : agrees 153 = true := by decide +kernel
theorem row154_ok : agrees 154 = true := by decide +kernel
theorem row155_ok : agrees 155 = true := by decide +kernel
theorem row156_ok : agrees 156 = true := by decide +kernel
theorem row157_ok : agrees 157 = true := by decide +kernel
theorem row158_ok : agrees 158 = true := by decide +kernel
theorem row159_ok : agrees 159 = true := by decide +kernel

def radial9 : List Row := givenRadial 9
def radial41 : List Row := givenRadial 41
def radial73 : List Row := givenRadial 73

def angular9 : List Row := givenAngular 9
def pre9 : List Row := givenPre 9
theorem pre9_eq : precontract angular9 = pre9 := by decide +kernel

def angular41 : List Row := givenAngular 41
def pre41 : List Row := givenPre 41
theorem pre41_eq : precontract angular41 = pre41 := by decide +kernel

def angular73 : List Row := givenAngular 73
def pre73 : List Row := givenPre 73
theorem pre73_eq : precontract angular73 = pre73 := by decide +kernel

def angular105 : List Row := givenAngular 105
def pre105 : List Row := givenPre 105
theorem pre105_eq : precontract angular105 = pre105 := by decide +kernel

def angular137 : List Row := givenAngular 137
def pre137 : List Row := givenPre 137
theorem pre137_eq : precontract angular137 = pre137 := by decide +kernel

def angular169 : List Row := givenAngular 169
def pre169 : List Row := givenPre 169
theorem pre169_eq : precontract angular169 = pre169 := by decide +kernel

end Stage8Universal.D512.Basis
