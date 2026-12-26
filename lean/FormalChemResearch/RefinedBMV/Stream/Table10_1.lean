module

public import FormalChemResearch.RefinedBMV.Stream.Extract
public import FormalChemResearch.RefinedBMV.Tail.Panel10
meta import FormalChemResearch.RefinedBMV.Stream.Extract
meta import FormalChemResearch.RefinedBMV.Tail.Panel10
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table10
open Sweep

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option Elab.async false

def data1 : MatrixData := eval% extract (original panel10 1).word

theorem same1 : matchData panel10 1 data1 = true := by decide +kernel

def data4 : MatrixData := eval% extract (original panel10 4).word

theorem same4 : matchData panel10 4 data4 = true := by decide +kernel

def data7 : MatrixData := eval% extract (original panel10 7).word

theorem same7 : matchData panel10 7 data7 = true := by decide +kernel

def data10 : MatrixData := eval% extract (original panel10 10).word

theorem same10 : matchData panel10 10 data10 = true := by decide +kernel

def data14 : MatrixData := eval% extract (original panel10 14).word

theorem same14 : matchData panel10 14 data14 = true := by decide +kernel

def data19 : MatrixData := eval% extract (original panel10 19).word

theorem same19 : matchData panel10 19 data19 = true := by decide +kernel

def data25 : MatrixData := eval% extract (original panel10 25).word

theorem same25 : matchData panel10 25 data25 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table10
