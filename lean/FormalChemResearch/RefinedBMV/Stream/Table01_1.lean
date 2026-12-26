module

public import FormalChemResearch.RefinedBMV.Stream.Extract
public import FormalChemResearch.RefinedBMV.Tail.Panel01
meta import FormalChemResearch.RefinedBMV.Stream.Extract
meta import FormalChemResearch.RefinedBMV.Tail.Panel01
meta import Mathlib.Tactic.Eval

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream.Table01
open Sweep

set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
set_option Elab.async false

def data1 : MatrixData := eval% extract (original panel01 1).word

theorem same1 : matchData panel01 1 data1 = true := by decide +kernel

def data4 : MatrixData := eval% extract (original panel01 4).word

theorem same4 : matchData panel01 4 data4 = true := by decide +kernel

def data7 : MatrixData := eval% extract (original panel01 7).word

theorem same7 : matchData panel01 7 data7 = true := by decide +kernel

def data10 : MatrixData := eval% extract (original panel01 10).word

theorem same10 : matchData panel01 10 data10 = true := by decide +kernel

def data14 : MatrixData := eval% extract (original panel01 14).word

theorem same14 : matchData panel01 14 data14 = true := by decide +kernel

def data19 : MatrixData := eval% extract (original panel01 19).word

theorem same19 : matchData panel01 19 data19 = true := by decide +kernel

def data25 : MatrixData := eval% extract (original panel01 25).word

theorem same25 : matchData panel01 25 data25 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Stream.Table01
