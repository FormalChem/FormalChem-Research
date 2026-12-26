module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts4

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c254 := frame Certificates.Five.chart254
def f254 := normalRows Certificates.Five.chart254
theorem valid254 : c254.Valid edges254 := by decide +kernel
theorem exposed254 : f254.all (fun t => t.check edges254 c254) = true := by decide +kernel

def c256 := frame Certificates.Five.chart256
def f256 := normalRows Certificates.Five.chart256
theorem valid256 : c256.Valid edges256 := by decide +kernel
theorem exposed256 : f256.all (fun t => t.check edges256 c256) = true := by decide +kernel

def c262 := frame Certificates.Five.chart262
def f262 := normalRows Certificates.Five.chart262
theorem valid262 : c262.Valid edges262 := by decide +kernel
theorem exposed262 : f262.all (fun t => t.check edges262 c262) = true := by decide +kernel

def c265 := frame Certificates.Five.chart265
def f265 := normalRows Certificates.Five.chart265
theorem valid265 : c265.Valid edges265 := by decide +kernel
theorem exposed265 : f265.all (fun t => t.check edges265 c265) = true := by decide +kernel

def c269 := frame Certificates.Five.chart269
def f269 := normalRows Certificates.Five.chart269
theorem valid269 : c269.Valid edges269 := by decide +kernel
theorem exposed269 : f269.all (fun t => t.check edges269 c269) = true := by decide +kernel

def c276 := frame Certificates.Five.chart276
def f276 := normalRows Certificates.Five.chart276
theorem valid276 : c276.Valid edges276 := by decide +kernel
theorem exposed276 : f276.all (fun t => t.check edges276 c276) = true := by decide +kernel

def c279 := frame Certificates.Five.chart279
def f279 := normalRows Certificates.Five.chart279
theorem valid279 : c279.Valid edges279 := by decide +kernel
theorem exposed279 : f279.all (fun t => t.check edges279 c279) = true := by decide +kernel

def c280 := frame Certificates.Five.chart280
def f280 := normalRows Certificates.Five.chart280
theorem valid280 : c280.Valid edges280 := by decide +kernel
theorem exposed280 : f280.all (fun t => t.check edges280 c280) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
