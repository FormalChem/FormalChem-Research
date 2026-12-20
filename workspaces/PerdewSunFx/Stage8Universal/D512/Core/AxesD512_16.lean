import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row256_ok : agrees 256 = true := by decide +kernel
theorem row257_ok : agrees 257 = true := by decide +kernel
theorem row258_ok : agrees 258 = true := by decide +kernel
theorem row259_ok : agrees 259 = true := by decide +kernel
theorem row260_ok : agrees 260 = true := by decide +kernel
theorem row261_ok : agrees 261 = true := by decide +kernel
theorem row262_ok : agrees 262 = true := by decide +kernel
theorem row263_ok : agrees 263 = true := by decide +kernel
theorem row264_ok : agrees 264 = true := by decide +kernel
theorem row265_ok : agrees 265 = true := by decide +kernel
theorem row266_ok : agrees 266 = true := by decide +kernel
theorem row267_ok : agrees 267 = true := by decide +kernel
theorem row268_ok : agrees 268 = true := by decide +kernel
theorem row269_ok : agrees 269 = true := by decide +kernel
theorem row270_ok : agrees 270 = true := by decide +kernel
theorem row271_ok : agrees 271 = true := by decide +kernel

def radial16 : List Row := givenRadial 16
def radial48 : List Row := givenRadial 48
def radial80 : List Row := givenRadial 80

def angular16 : List Row := givenAngular 16
def pre16 : List Row := givenPre 16
theorem pre16_eq : precontract angular16 = pre16 := by decide +kernel

def angular48 : List Row := givenAngular 48
def pre48 : List Row := givenPre 48
theorem pre48_eq : precontract angular48 = pre48 := by decide +kernel

def angular80 : List Row := givenAngular 80
def pre80 : List Row := givenPre 80
theorem pre80_eq : precontract angular80 = pre80 := by decide +kernel

def angular112 : List Row := givenAngular 112
def pre112 : List Row := givenPre 112
theorem pre112_eq : precontract angular112 = pre112 := by decide +kernel

def angular144 : List Row := givenAngular 144
def pre144 : List Row := givenPre 144
theorem pre144_eq : precontract angular144 = pre144 := by decide +kernel

def angular176 : List Row := givenAngular 176
def pre176 : List Row := givenPre 176
theorem pre176_eq : precontract angular176 = pre176 := by decide +kernel

end Stage8Universal.D512.Basis
