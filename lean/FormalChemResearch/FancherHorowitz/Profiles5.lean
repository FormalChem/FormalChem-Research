module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts5

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c281 := frame Certificates.Five.chart281
def f281 := normalRows Certificates.Five.chart281
theorem valid281 : c281.Valid edges281 := by decide +kernel
theorem exposed281 : f281.all (fun t => t.check edges281 c281) = true := by decide +kernel

def c282 := frame Certificates.Five.chart282
def f282 := normalRows Certificates.Five.chart282
theorem valid282 : c282.Valid edges282 := by decide +kernel
theorem exposed282 : f282.all (fun t => t.check edges282 c282) = true := by decide +kernel

def c285 := frame Certificates.Five.chart285
def f285 := normalRows Certificates.Five.chart285
theorem valid285 : c285.Valid edges285 := by decide +kernel
theorem exposed285 : f285.all (fun t => t.check edges285 c285) = true := by decide +kernel

def c286 := frame Certificates.Five.chart286
def f286 := normalRows Certificates.Five.chart286
theorem valid286 : c286.Valid edges286 := by decide +kernel
theorem exposed286 : f286.all (fun t => t.check edges286 c286) = true := by decide +kernel

def c287 := frame Certificates.Five.chart287
def f287 := normalRows Certificates.Five.chart287
theorem valid287 : c287.Valid edges287 := by decide +kernel
theorem exposed287 : f287.all (fun t => t.check edges287 c287) = true := by decide +kernel

def c288 := frame Certificates.Five.chart288
def f288 := normalRows Certificates.Five.chart288
theorem valid288 : c288.Valid edges288 := by decide +kernel
theorem exposed288 : f288.all (fun t => t.check edges288 c288) = true := by decide +kernel

def c289 := frame Certificates.Five.chart289
def f289 := normalRows Certificates.Five.chart289
theorem valid289 : c289.Valid edges289 := by decide +kernel
theorem exposed289 : f289.all (fun t => t.check edges289 c289) = true := by decide +kernel

def c290 := frame Certificates.Five.chart290
def f290 := normalRows Certificates.Five.chart290
theorem valid290 : c290.Valid edges290 := by decide +kernel
theorem exposed290 : f290.all (fun t => t.check edges290 c290) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
