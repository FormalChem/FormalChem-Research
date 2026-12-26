module

public import FormalChemResearch.RefinedBMV.Stream.Extract
public import FormalChemResearch.RefinedBMV.Tail.Panel11
meta import FormalChemResearch.RefinedBMV.Stream.Extract
meta import FormalChemResearch.RefinedBMV.Tail.Panel11
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table11
open Sweep

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option Elab.async false

def data2 : MatrixData := eval% extract (original panel11 2).word

theorem same2 : matchData panel11 2 data2 = true := by decide +kernel

def data5 : MatrixData := eval% extract (original panel11 5).word

theorem same5 : matchData panel11 5 data5 = true := by decide +kernel

def data8 : MatrixData := eval% extract (original panel11 8).word

theorem same8 : matchData panel11 8 data8 = true := by decide +kernel

def data12 : MatrixData := eval% extract (original panel11 12).word

theorem same12 : matchData panel11 12 data12 = true := by decide +kernel

def data15 : MatrixData := eval% extract (original panel11 15).word

theorem same15 : matchData panel11 15 data15 = true := by decide +kernel

def data20 : MatrixData := eval% extract (original panel11 20).word

theorem same20 : matchData panel11 20 data20 = true := by decide +kernel

def data30 : MatrixData := eval% extract (original panel11 30).word

theorem same30 : matchData panel11 30 data30 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table11
