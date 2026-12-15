import BoxSeedRows
import BoxRowLiteral
import BoxInputQ

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def BoxExactFirstQConfig : BoxSeedLayout := ⟨18,13,18,0,456,130,1,1⟩

def BoxExactFirstQRow0 : Int := boxRowLiteral 456 "520:3229284853030248146534400000,651:-19375709118181488879206400000,782:62971054634089838857420800000,913:-145317818386361166594048000000,1044:264841724009143226117652480000,1175:-403256946022152237298483200000,1306:531006878150019384288215040000,1437:-618898208663341754155008000000,1568:649154156939694933117566976000,1699:-620416260873270705627463680000"
def BoxExactFirstQRow1 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow2 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow3 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow4 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow5 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow6 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow7 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow8 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow9 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow10 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow11 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow12 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow13 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow14 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow15 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow16 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow17 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRow18 : Int := boxRowLiteral 456 ""
def BoxExactFirstQRows : Array Int := #[BoxExactFirstQRow0, BoxExactFirstQRow1, BoxExactFirstQRow2, BoxExactFirstQRow3, BoxExactFirstQRow4, BoxExactFirstQRow5, BoxExactFirstQRow6, BoxExactFirstQRow7, BoxExactFirstQRow8, BoxExactFirstQRow9, BoxExactFirstQRow10, BoxExactFirstQRow11, BoxExactFirstQRow12, BoxExactFirstQRow13, BoxExactFirstQRow14, BoxExactFirstQRow15, BoxExactFirstQRow16, BoxExactFirstQRow17, BoxExactFirstQRow18]

theorem BoxExactFirstQCheck0 : BoxExactFirstQConfig.groupPacked boxInputQ 0 = BoxExactFirstQRow0 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 0 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck1 : BoxExactFirstQConfig.groupPacked boxInputQ 1 = BoxExactFirstQRow1 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 1 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck2 : BoxExactFirstQConfig.groupPacked boxInputQ 2 = BoxExactFirstQRow2 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 2 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck3 : BoxExactFirstQConfig.groupPacked boxInputQ 3 = BoxExactFirstQRow3 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 3 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck4 : BoxExactFirstQConfig.groupPacked boxInputQ 4 = BoxExactFirstQRow4 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 4 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck5 : BoxExactFirstQConfig.groupPacked boxInputQ 5 = BoxExactFirstQRow5 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 5 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck6 : BoxExactFirstQConfig.groupPacked boxInputQ 6 = BoxExactFirstQRow6 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 6 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck7 : BoxExactFirstQConfig.groupPacked boxInputQ 7 = BoxExactFirstQRow7 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 7 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck8 : BoxExactFirstQConfig.groupPacked boxInputQ 8 = BoxExactFirstQRow8 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 8 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck9 : BoxExactFirstQConfig.groupPacked boxInputQ 9 = BoxExactFirstQRow9 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 9 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck10 : BoxExactFirstQConfig.groupPacked boxInputQ 10 = BoxExactFirstQRow10 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 10 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck11 : BoxExactFirstQConfig.groupPacked boxInputQ 11 = BoxExactFirstQRow11 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 11 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck12 : BoxExactFirstQConfig.groupPacked boxInputQ 12 = BoxExactFirstQRow12 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 12 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck13 : BoxExactFirstQConfig.groupPacked boxInputQ 13 = BoxExactFirstQRow13 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 13 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck14 : BoxExactFirstQConfig.groupPacked boxInputQ 14 = BoxExactFirstQRow14 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 14 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck15 : BoxExactFirstQConfig.groupPacked boxInputQ 15 = BoxExactFirstQRow15 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 15 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck16 : BoxExactFirstQConfig.groupPacked boxInputQ 16 = BoxExactFirstQRow16 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 16 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck17 : BoxExactFirstQConfig.groupPacked boxInputQ 17 = BoxExactFirstQRow17 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 17 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

theorem BoxExactFirstQCheck18 : BoxExactFirstQConfig.groupPacked boxInputQ 18 = BoxExactFirstQRow18 ∧
    BoxExactFirstQConfig.groupMass boxInputQ 18 ≤ (0x29e28c6d6bfe5d308f99d80000:Int) := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
