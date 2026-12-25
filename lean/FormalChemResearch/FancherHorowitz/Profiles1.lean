module

public import FormalChemResearch.FancherHorowitz.DecodeRows
public import FormalChemResearch.FancherHorowitz.OrbitTable
public import FormalChemResearch.FancherHorowitz.Certificates.Charts1

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def c135 := frame Certificates.Five.chart135
def f135 := normalRows Certificates.Five.chart135
theorem valid135 : c135.Valid edges135 := by decide +kernel
theorem exposed135 : f135.all (fun t => t.check edges135 c135) = true := by decide +kernel

def c141 := frame Certificates.Five.chart141
def f141 := normalRows Certificates.Five.chart141
theorem valid141 : c141.Valid edges141 := by decide +kernel
theorem exposed141 : f141.all (fun t => t.check edges141 c141) = true := by decide +kernel

def c144 := frame Certificates.Five.chart144
def f144 := normalRows Certificates.Five.chart144
theorem valid144 : c144.Valid edges144 := by decide +kernel
theorem exposed144 : f144.all (fun t => t.check edges144 c144) = true := by decide +kernel

def c150 := frame Certificates.Five.chart150
def f150 := normalRows Certificates.Five.chart150
theorem valid150 : c150.Valid edges150 := by decide +kernel
theorem exposed150 : f150.all (fun t => t.check edges150 c150) = true := by decide +kernel

def c155 := frame Certificates.Five.chart155
def f155 := normalRows Certificates.Five.chart155
theorem valid155 : c155.Valid edges155 := by decide +kernel
theorem exposed155 : f155.all (fun t => t.check edges155 c155) = true := by decide +kernel

def c156 := frame Certificates.Five.chart156
def f156 := normalRows Certificates.Five.chart156
theorem valid156 : c156.Valid edges156 := by decide +kernel
theorem exposed156 : f156.all (fun t => t.check edges156 c156) = true := by decide +kernel

def c158 := frame Certificates.Five.chart158
def f158 := normalRows Certificates.Five.chart158
theorem valid158 : c158.Valid edges158 := by decide +kernel
theorem exposed158 : f158.all (fun t => t.check edges158 c158) = true := by decide +kernel

def c160 := frame Certificates.Five.chart160
def f160 := normalRows Certificates.Five.chart160
theorem valid160 : c160.Valid edges160 := by decide +kernel
theorem exposed160 : f160.all (fun t => t.check edges160 c160) = true := by decide +kernel

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
