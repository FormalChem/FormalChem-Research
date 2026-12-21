import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row176_ok : agrees 176 = true := by decide +kernel
theorem row177_ok : agrees 177 = true := by decide +kernel
theorem row178_ok : agrees 178 = true := by decide +kernel
theorem row179_ok : agrees 179 = true := by decide +kernel
theorem row180_ok : agrees 180 = true := by decide +kernel
theorem row181_ok : agrees 181 = true := by decide +kernel
theorem row182_ok : agrees 182 = true := by decide +kernel
theorem row183_ok : agrees 183 = true := by decide +kernel
theorem row184_ok : agrees 184 = true := by decide +kernel
theorem row185_ok : agrees 185 = true := by decide +kernel
theorem row186_ok : agrees 186 = true := by decide +kernel
theorem row187_ok : agrees 187 = true := by decide +kernel
theorem row188_ok : agrees 188 = true := by decide +kernel
theorem row189_ok : agrees 189 = true := by decide +kernel
theorem row190_ok : agrees 190 = true := by decide +kernel
theorem row191_ok : agrees 191 = true := by decide +kernel

def radial11 : List Row := givenRadial 11
def radial43 : List Row := givenRadial 43
def radial75 : List Row := givenRadial 75

def angular11 : List Row := givenAngular 11
def pre11 : List Row := givenPre 11
theorem pre11_eq : precontract angular11 = pre11 := by decide +kernel

def angular43 : List Row := givenAngular 43
def pre43 : List Row := givenPre 43
theorem pre43_eq : precontract angular43 = pre43 := by decide +kernel

def angular75 : List Row := givenAngular 75
def pre75 : List Row := givenPre 75
theorem pre75_eq : precontract angular75 = pre75 := by decide +kernel

def angular107 : List Row := givenAngular 107
def pre107 : List Row := givenPre 107
theorem pre107_eq : precontract angular107 = pre107 := by decide +kernel

def angular139 : List Row := givenAngular 139
def pre139 : List Row := givenPre 139
theorem pre139_eq : precontract angular139 = pre139 := by decide +kernel

def angular171 : List Row := givenAngular 171
def pre171 : List Row := givenPre 171
theorem pre171_eq : precontract angular171 = pre171 := by decide +kernel

end Stage8Universal.D512.Basis
