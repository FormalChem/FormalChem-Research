module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts2

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c171 := frame Certificates.Five.chart171
def f171 := normalRows Certificates.Five.chart171
theorem valid171 : c171.Valid edges171 := by decide +kernel
theorem exposed171 : f171.all (fun t => t.check edges171 c171) = true := by decide +kernel

def c172 := frame Certificates.Five.chart172
def f172 := normalRows Certificates.Five.chart172
theorem valid172 : c172.Valid edges172 := by decide +kernel
theorem exposed172 : f172.all (fun t => t.check edges172 c172) = true := by decide +kernel

def c173 := frame Certificates.Five.chart173
def f173 := normalRows Certificates.Five.chart173
theorem valid173 : c173.Valid edges173 := by decide +kernel
theorem exposed173 : f173.all (fun t => t.check edges173 c173) = true := by decide +kernel

def c174 := frame Certificates.Five.chart174
def f174 := normalRows Certificates.Five.chart174
theorem valid174 : c174.Valid edges174 := by decide +kernel
theorem exposed174 : f174.all (fun t => t.check edges174 c174) = true := by decide +kernel

def c175 := frame Certificates.Five.chart175
def f175 := normalRows Certificates.Five.chart175
theorem valid175 : c175.Valid edges175 := by decide +kernel
theorem exposed175 : f175.all (fun t => t.check edges175 c175) = true := by decide +kernel

def c176 := frame Certificates.Five.chart176
def f176 := normalRows Certificates.Five.chart176
theorem valid176 : c176.Valid edges176 := by decide +kernel
theorem exposed176 : f176.all (fun t => t.check edges176 c176) = true := by decide +kernel

def c177 := frame Certificates.Five.chart177
def f177 := normalRows Certificates.Five.chart177
theorem valid177 : c177.Valid edges177 := by decide +kernel
theorem exposed177 : f177.all (fun t => t.check edges177 c177) = true := by decide +kernel

def c179 := frame Certificates.Five.chart179
def f179 := normalRows Certificates.Five.chart179
theorem valid179 : c179.Valid edges179 := by decide +kernel
theorem exposed179 : f179.all (fun t => t.check edges179 c179) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
