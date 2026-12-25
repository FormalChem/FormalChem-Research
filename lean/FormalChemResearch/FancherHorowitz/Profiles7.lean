module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts7

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c300 := frame Certificates.Five.chart300
def f300 := normalRows Certificates.Five.chart300
theorem valid300 : c300.Valid edges300 := by decide +kernel
theorem exposed300 : f300.all (fun t => t.check edges300 c300) = true := by decide +kernel

def c301 := frame Certificates.Five.chart301
def f301 := normalRows Certificates.Five.chart301
theorem valid301 : c301.Valid edges301 := by decide +kernel
theorem exposed301 : f301.all (fun t => t.check edges301 c301) = true := by decide +kernel

def c302 := frame Certificates.Five.chart302
def f302 := normalRows Certificates.Five.chart302
theorem valid302 : c302.Valid edges302 := by decide +kernel
theorem exposed302 : f302.all (fun t => t.check edges302 c302) = true := by decide +kernel

def c303 := frame Certificates.Five.chart303
def f303 := normalRows Certificates.Five.chart303
theorem valid303 : c303.Valid edges303 := by decide +kernel
theorem exposed303 : f303.all (fun t => t.check edges303 c303) = true := by decide +kernel

def c304 := frame Certificates.Five.chart304
def f304 := normalRows Certificates.Five.chart304
theorem valid304 : c304.Valid edges304 := by decide +kernel
theorem exposed304 : f304.all (fun t => t.check edges304 c304) = true := by decide +kernel

def c305 := frame Certificates.Five.chart305
def f305 := normalRows Certificates.Five.chart305
theorem valid305 : c305.Valid edges305 := by decide +kernel
theorem exposed305 : f305.all (fun t => t.check edges305 c305) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
