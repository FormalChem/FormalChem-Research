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

def data1 : MatrixData := eval% extract (original panel21 1).word

theorem same1 : matchData panel21 1 data1 = true := by decide +kernel

def data4 : MatrixData := eval% extract (original panel21 4).word

theorem same4 : matchData panel21 4 data4 = true := by decide +kernel

def data7 : MatrixData := eval% extract (original panel21 7).word

theorem same7 : matchData panel21 7 data7 = true := by decide +kernel

def data10 : MatrixData := eval% extract (original panel21 10).word

theorem same10 : matchData panel21 10 data10 = true := by decide +kernel

def data14 : MatrixData := eval% extract (original panel21 14).word

theorem same14 : matchData panel21 14 data14 = true := by decide +kernel

def data19 : MatrixData := eval% extract (original panel21 19).word

theorem same19 : matchData panel21 19 data19 = true := by decide +kernel

def data25 : MatrixData := eval% extract (original panel21 25).word

theorem same25 : matchData panel21 25 data25 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table21
