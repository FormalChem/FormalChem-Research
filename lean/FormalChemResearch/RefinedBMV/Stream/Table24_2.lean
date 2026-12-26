module

public import FormalChemResearch.RefinedBMV.Stream.Extract
public import FormalChemResearch.RefinedBMV.Tail.Panel24
meta import FormalChemResearch.RefinedBMV.Stream.Extract
meta import FormalChemResearch.RefinedBMV.Tail.Panel24
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table24
open Sweep

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option Elab.async false

def data2 : MatrixData := eval% extract (original panel24 2).word

theorem same2 : matchData panel24 2 data2 = true := by decide +kernel

def data5 : MatrixData := eval% extract (original panel24 5).word

theorem same5 : matchData panel24 5 data5 = true := by decide +kernel

def data8 : MatrixData := eval% extract (original panel24 8).word

theorem same8 : matchData panel24 8 data8 = true := by decide +kernel

def data12 : MatrixData := eval% extract (original panel24 12).word

theorem same12 : matchData panel24 12 data12 = true := by decide +kernel

def data15 : MatrixData := eval% extract (original panel24 15).word

theorem same15 : matchData panel24 15 data15 = true := by decide +kernel

def data20 : MatrixData := eval% extract (original panel24 20).word

theorem same20 : matchData panel24 20 data20 = true := by decide +kernel

def data30 : MatrixData := eval% extract (original panel24 30).word

theorem same30 : matchData panel24 30 data30 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table24
