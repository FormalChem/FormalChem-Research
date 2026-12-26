module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts0

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c52 := frame Certificates.Five.chart52
def f52 := normalRows Certificates.Five.chart52
theorem valid52 : c52.Valid edges52 := by decide +kernel
theorem exposed52 : f52.all (fun t => t.check edges52 c52) = true := by decide +kernel

def c55 := frame Certificates.Five.chart55
def f55 := normalRows Certificates.Five.chart55
theorem valid55 : c55.Valid edges55 := by decide +kernel
theorem exposed55 : f55.all (fun t => t.check edges55 c55) = true := by decide +kernel

def c57 := frame Certificates.Five.chart57
def f57 := normalRows Certificates.Five.chart57
theorem valid57 : c57.Valid edges57 := by decide +kernel
theorem exposed57 : f57.all (fun t => t.check edges57 c57) = true := by decide +kernel

def c61 := frame Certificates.Five.chart61
def f61 := normalRows Certificates.Five.chart61
theorem valid61 : c61.Valid edges61 := by decide +kernel
theorem exposed61 : f61.all (fun t => t.check edges61 c61) = true := by decide +kernel

def c63 := frame Certificates.Five.chart63
def f63 := normalRows Certificates.Five.chart63
theorem valid63 : c63.Valid edges63 := by decide +kernel
theorem exposed63 : f63.all (fun t => t.check edges63 c63) = true := by decide +kernel

def c65 := frame Certificates.Five.chart65
def f65 := normalRows Certificates.Five.chart65
theorem valid65 : c65.Valid edges65 := by decide +kernel
theorem exposed65 : f65.all (fun t => t.check edges65 c65) = true := by decide +kernel

def c113 := frame Certificates.Five.chart113
def f113 := normalRows Certificates.Five.chart113
theorem valid113 : c113.Valid edges113 := by decide +kernel
theorem exposed113 : f113.all (fun t => t.check edges113 c113) = true := by decide +kernel

def c116 := frame Certificates.Five.chart116
def f116 := normalRows Certificates.Five.chart116
theorem valid116 : c116.Valid edges116 := by decide +kernel
theorem exposed116 : f116.all (fun t => t.check edges116 c116) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
