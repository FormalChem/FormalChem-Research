module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts3

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c181 := frame Certificates.Five.chart181
def f181 := normalRows Certificates.Five.chart181
theorem valid181 : c181.Valid edges181 := by decide +kernel
theorem exposed181 : f181.all (fun t => t.check edges181 c181) = true := by decide +kernel

def c231 := frame Certificates.Five.chart231
def f231 := normalRows Certificates.Five.chart231
theorem valid231 : c231.Valid edges231 := by decide +kernel
theorem exposed231 : f231.all (fun t => t.check edges231 c231) = true := by decide +kernel

def c236 := frame Certificates.Five.chart236
def f236 := normalRows Certificates.Five.chart236
theorem valid236 : c236.Valid edges236 := by decide +kernel
theorem exposed236 : f236.all (fun t => t.check edges236 c236) = true := by decide +kernel

def c239 := frame Certificates.Five.chart239
def f239 := normalRows Certificates.Five.chart239
theorem valid239 : c239.Valid edges239 := by decide +kernel
theorem exposed239 : f239.all (fun t => t.check edges239 c239) = true := by decide +kernel

def c244 := frame Certificates.Five.chart244
def f244 := normalRows Certificates.Five.chart244
theorem valid244 : c244.Valid edges244 := by decide +kernel
theorem exposed244 : f244.all (fun t => t.check edges244 c244) = true := by decide +kernel

def c251 := frame Certificates.Five.chart251
def f251 := normalRows Certificates.Five.chart251
theorem valid251 : c251.Valid edges251 := by decide +kernel
theorem exposed251 : f251.all (fun t => t.check edges251 c251) = true := by decide +kernel

def c252 := frame Certificates.Five.chart252
def f252 := normalRows Certificates.Five.chart252
theorem valid252 : c252.Valid edges252 := by decide +kernel
theorem exposed252 : f252.all (fun t => t.check edges252 c252) = true := by decide +kernel

def c253 := frame Certificates.Five.chart253
def f253 := normalRows Certificates.Five.chart253
theorem valid253 : c253.Valid edges253 := by decide +kernel
theorem exposed253 : f253.all (fun t => t.check edges253 c253) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
