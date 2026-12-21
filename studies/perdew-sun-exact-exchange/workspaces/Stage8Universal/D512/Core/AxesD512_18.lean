import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row288_ok : agrees 288 = true := by decide +kernel
theorem row289_ok : agrees 289 = true := by decide +kernel
theorem row290_ok : agrees 290 = true := by decide +kernel
theorem row291_ok : agrees 291 = true := by decide +kernel
theorem row292_ok : agrees 292 = true := by decide +kernel
theorem row293_ok : agrees 293 = true := by decide +kernel
theorem row294_ok : agrees 294 = true := by decide +kernel
theorem row295_ok : agrees 295 = true := by decide +kernel
theorem row296_ok : agrees 296 = true := by decide +kernel
theorem row297_ok : agrees 297 = true := by decide +kernel
theorem row298_ok : agrees 298 = true := by decide +kernel
theorem row299_ok : agrees 299 = true := by decide +kernel
theorem row300_ok : agrees 300 = true := by decide +kernel
theorem row301_ok : agrees 301 = true := by decide +kernel
theorem row302_ok : agrees 302 = true := by decide +kernel
theorem row303_ok : agrees 303 = true := by decide +kernel

def radial18 : List Row := givenRadial 18
def radial50 : List Row := givenRadial 50
def radial82 : List Row := givenRadial 82

def angular18 : List Row := givenAngular 18
def pre18 : List Row := givenPre 18
theorem pre18_eq : precontract angular18 = pre18 := by decide +kernel

def angular50 : List Row := givenAngular 50
def pre50 : List Row := givenPre 50
theorem pre50_eq : precontract angular50 = pre50 := by decide +kernel

def angular82 : List Row := givenAngular 82
def pre82 : List Row := givenPre 82
theorem pre82_eq : precontract angular82 = pre82 := by decide +kernel

def angular114 : List Row := givenAngular 114
def pre114 : List Row := givenPre 114
theorem pre114_eq : precontract angular114 = pre114 := by decide +kernel

def angular146 : List Row := givenAngular 146
def pre146 : List Row := givenPre 146
theorem pre146_eq : precontract angular146 = pre146 := by decide +kernel

def angular178 : List Row := givenAngular 178
def pre178 : List Row := givenPre 178
theorem pre178_eq : precontract angular178 = pre178 := by decide +kernel

end Stage8Universal.D512.Basis
