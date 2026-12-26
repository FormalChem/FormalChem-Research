module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts6

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c291 := frame Certificates.Five.chart291
def f291 := normalRows Certificates.Five.chart291
theorem valid291 : c291.Valid edges291 := by decide +kernel
theorem exposed291 : f291.all (fun t => t.check edges291 c291) = true := by decide +kernel

def c292 := frame Certificates.Five.chart292
def f292 := normalRows Certificates.Five.chart292
theorem valid292 : c292.Valid edges292 := by decide +kernel
theorem exposed292 : f292.all (fun t => t.check edges292 c292) = true := by decide +kernel

def c293 := frame Certificates.Five.chart293
def f293 := normalRows Certificates.Five.chart293
theorem valid293 : c293.Valid edges293 := by decide +kernel
theorem exposed293 : f293.all (fun t => t.check edges293 c293) = true := by decide +kernel

def c294 := frame Certificates.Five.chart294
def f294 := normalRows Certificates.Five.chart294
theorem valid294 : c294.Valid edges294 := by decide +kernel
theorem exposed294 : f294.all (fun t => t.check edges294 c294) = true := by decide +kernel

def c295 := frame Certificates.Five.chart295
def f295 := normalRows Certificates.Five.chart295
theorem valid295 : c295.Valid edges295 := by decide +kernel
theorem exposed295 : f295.all (fun t => t.check edges295 c295) = true := by decide +kernel

def c296 := frame Certificates.Five.chart296
def f296 := normalRows Certificates.Five.chart296
theorem valid296 : c296.Valid edges296 := by decide +kernel
theorem exposed296 : f296.all (fun t => t.check edges296 c296) = true := by decide +kernel

def c297 := frame Certificates.Five.chart297
def f297 := normalRows Certificates.Five.chart297
theorem valid297 : c297.Valid edges297 := by decide +kernel
theorem exposed297 : f297.all (fun t => t.check edges297 c297) = true := by decide +kernel

def c299 := frame Certificates.Five.chart299
def f299 := normalRows Certificates.Five.chart299
theorem valid299 : c299.Valid edges299 := by decide +kernel
theorem exposed299 : f299.all (fun t => t.check edges299 c299) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
