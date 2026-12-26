module

public import FormalChemResearch.RefinedBMV.Stream.Extract
public import FormalChemResearch.RefinedBMV.Tail.Panel21
meta import FormalChemResearch.RefinedBMV.Stream.Extract
meta import FormalChemResearch.RefinedBMV.Tail.Panel21
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table21
open Sweep

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option Elab.async false

def data0 : MatrixData := eval% extract (original panel21 0).word

theorem same0 : matchData panel21 0 data0 = true := by decide +kernel

def data3 : MatrixData := eval% extract (original panel21 3).word

theorem same3 : matchData panel21 3 data3 = true := by decide +kernel

def data6 : MatrixData := eval% extract (original panel21 6).word

theorem same6 : matchData panel21 6 data6 = true := by decide +kernel

def data9 : MatrixData := eval% extract (original panel21 9).word

theorem same9 : matchData panel21 9 data9 = true := by decide +kernel

def data13 : MatrixData := eval% extract (original panel21 13).word

theorem same13 : matchData panel21 13 data13 = true := by decide +kernel

def data18 : MatrixData := eval% extract (original panel21 18).word

theorem same18 : matchData panel21 18 data18 = true := by decide +kernel

def data24 : MatrixData := eval% extract (original panel21 24).word

theorem same24 : matchData panel21 24 data24 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table21
