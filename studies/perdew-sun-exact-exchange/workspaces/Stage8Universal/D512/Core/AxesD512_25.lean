import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row400_ok : agrees 400 = true := by decide +kernel
theorem row401_ok : agrees 401 = true := by decide +kernel
theorem row402_ok : agrees 402 = true := by decide +kernel
theorem row403_ok : agrees 403 = true := by decide +kernel
theorem row404_ok : agrees 404 = true := by decide +kernel
theorem row405_ok : agrees 405 = true := by decide +kernel
theorem row406_ok : agrees 406 = true := by decide +kernel
theorem row407_ok : agrees 407 = true := by decide +kernel
theorem row408_ok : agrees 408 = true := by decide +kernel
theorem row409_ok : agrees 409 = true := by decide +kernel
theorem row410_ok : agrees 410 = true := by decide +kernel
theorem row411_ok : agrees 411 = true := by decide +kernel
theorem row412_ok : agrees 412 = true := by decide +kernel
theorem row413_ok : agrees 413 = true := by decide +kernel
theorem row414_ok : agrees 414 = true := by decide +kernel
theorem row415_ok : agrees 415 = true := by decide +kernel

def radial25 : List Row := givenRadial 25
def radial57 : List Row := givenRadial 57
def radial89 : List Row := givenRadial 89

def angular25 : List Row := givenAngular 25
def pre25 : List Row := givenPre 25
theorem pre25_eq : precontract angular25 = pre25 := by decide +kernel

def angular57 : List Row := givenAngular 57
def pre57 : List Row := givenPre 57
theorem pre57_eq : precontract angular57 = pre57 := by decide +kernel

def angular89 : List Row := givenAngular 89
def pre89 : List Row := givenPre 89
theorem pre89_eq : precontract angular89 = pre89 := by decide +kernel

def angular121 : List Row := givenAngular 121
def pre121 : List Row := givenPre 121
theorem pre121_eq : precontract angular121 = pre121 := by decide +kernel

def angular153 : List Row := givenAngular 153
def pre153 : List Row := givenPre 153
theorem pre153_eq : precontract angular153 = pre153 := by decide +kernel

def angular185 : List Row := givenAngular 185
def pre185 : List Row := givenPre 185
theorem pre185_eq : precontract angular185 = pre185 := by decide +kernel

end Stage8Universal.D512.Basis
