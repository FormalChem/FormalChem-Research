import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4TreeData1
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4TreeData2
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4TreeData3
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumDianion.He4TreeData4

namespace W4Ionization.HeliumDianion

private theorem boxes_eq (a b : He4Box) (lo : a.lo = b.lo)
    (hi : a.hi = b.hi) : a = b := by
  cases a
  cases b
  rw [He4Box.mk.injEq]
  exact ⟨lo, hi⟩

private def he4Tree02460246024602460246024602460246024 : He4Tree := .split 3 he4Tree024602460246024602460246024602460246 he4Tree024602460246024602460246024602460247

private theorem he4Tree02460246024602460246024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box) he4Tree02460246024602460246024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 32]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25 / 32], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box).child 3 false) he4Tree024602460246024602460246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box).child 3 true) he4Tree024602460246024602460246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602460246_checked, he4Tree024602460246024602460246024602460247_checked⟩

private def he4Tree02460246024602460246024602460246025 : He4Tree := .split 0 he4Tree024602460246024602460246024602460250 he4Tree024602460246024602460246024602460251

private theorem he4Tree02460246024602460246024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) he4Tree02460246024602460246024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 32, 25 / 32], ![25 / 64, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602460250_checked, he4Tree024602460246024602460246024602460251_checked⟩

private def he4Tree0246024602460246024602460246024602 : He4Tree := .split 2 he4Tree02460246024602460246024602460246024 he4Tree02460246024602460246024602460246025

private theorem he4Tree0246024602460246024602460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) he4Tree0246024602460246024602460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 32, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 32, 25 / 32], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 2 false) he4Tree02460246024602460246024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box).child 2 true) he4Tree02460246024602460246024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460246024_checked, he4Tree02460246024602460246024602460246025_checked⟩

private def he4Tree024602460246024602460246024602460 : He4Tree := .split 1 he4Tree0246024602460246024602460246024602 he4Tree0246024602460246024602460246024603

private theorem he4Tree024602460246024602460246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) he4Tree024602460246024602460246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25 / 32, 25 / 32, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 32, 25 / 32], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246024602_checked, he4Tree0246024602460246024602460246024603_checked⟩

private def he4Tree02460246024602460246024602460246 : He4Tree := .split 0 he4Tree024602460246024602460246024602460 he4Tree024602460246024602460246024602461

private theorem he4Tree02460246024602460246024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) he4Tree02460246024602460246024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25 / 32, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 32, 25 / 32], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602460_checked, he4Tree024602460246024602460246024602461_checked⟩

private def he4Tree024602460246024602460246024602470240 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702402 he4Tree0246024602460246024602460246024702403

private theorem he4Tree024602460246024602460246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 64, 25 / 32, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 64, 25 / 64, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246024702402_checked, he4Tree0246024602460246024602460246024702403_checked⟩

private def he4Tree02460246024602460246024602460247024 : He4Tree := .split 0 he4Tree024602460246024602460246024602470240 he4Tree024602460246024602460246024602470241

private theorem he4Tree02460246024602460246024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) he4Tree02460246024602460246024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 16], ![25 / 64, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 64, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602470240_checked, he4Tree024602460246024602460246024602470241_checked⟩

private def he4Tree024602460246024602460246024602470250 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702502 he4Tree0246024602460246024602460246024702503

private theorem he4Tree024602460246024602460246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 64, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 64, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246024702502_checked, he4Tree0246024602460246024602460246024702503_checked⟩

private def he4Tree02460246024602460246024602460247025 : He4Tree := .split 0 he4Tree024602460246024602460246024602470250 he4Tree024602460246024602460246024602470251

private theorem he4Tree02460246024602460246024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree02460246024602460246024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 32, 25 / 16], ![25 / 64, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602470250_checked, he4Tree024602460246024602460246024602470251_checked⟩

private def he4Tree0246024602460246024602460246024702 : He4Tree := .split 2 he4Tree02460246024602460246024602460247024 he4Tree02460246024602460246024602460247025

private theorem he4Tree0246024602460246024602460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree0246024602460246024602460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 32, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 32, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 2 false) he4Tree02460246024602460246024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box).child 2 true) he4Tree02460246024602460246024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460247024_checked, he4Tree02460246024602460246024602460247025_checked⟩

private def he4Tree0246024602460246024602460246024703 : He4Tree := .split 0 he4Tree02460246024602460246024602460247030 he4Tree02460246024602460246024602460247031

private theorem he4Tree0246024602460246024602460246024703_checked :
    checkHe4Tree (⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree0246024602460246024602460246024703 = true := by
  have hlo : ((⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 64, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602460247030 &&
    checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460247030_checked, he4Tree02460246024602460246024602460247031_checked⟩

private def he4Tree024602460246024602460246024602470 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702 he4Tree0246024602460246024602460246024703

private theorem he4Tree024602460246024602460246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 32, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246024702_checked, he4Tree0246024602460246024602460246024703_checked⟩

private def he4Tree02460246024602460246024602460247 : He4Tree := .split 0 he4Tree024602460246024602460246024602470 he4Tree024602460246024602460246024602471

private theorem he4Tree02460246024602460246024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree02460246024602460246024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 16], ![25 / 32, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 32, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602470_checked, he4Tree024602460246024602460246024602471_checked⟩

private def he4Tree0246024602460246024602460246024 : He4Tree := .split 3 he4Tree02460246024602460246024602460246 he4Tree02460246024602460246024602460247

private theorem he4Tree0246024602460246024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) he4Tree0246024602460246024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25 / 16], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 3 false) he4Tree02460246024602460246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box).child 3 true) he4Tree02460246024602460246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460246_checked, he4Tree02460246024602460246024602460247_checked⟩

private def he4Tree024602460246024602460246024602502 : He4Tree := .split 0 he4Tree0246024602460246024602460246025020 he4Tree0246024602460246024602460246025021

private theorem he4Tree024602460246024602460246024602502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024602502 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 64, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460246025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246025020_checked, he4Tree0246024602460246024602460246025021_checked⟩

private def he4Tree02460246024602460246024602460250 : He4Tree := .split 1 he4Tree024602460246024602460246024602502 he4Tree024602460246024602460246024602503

private theorem he4Tree02460246024602460246024602460250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree02460246024602460246024602460250 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 32, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024602502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602502_checked, he4Tree024602460246024602460246024602503_checked⟩

private def he4Tree0246024602460246024602460246025 : He4Tree := .split 0 he4Tree02460246024602460246024602460250 he4Tree02460246024602460246024602460251

private theorem he4Tree0246024602460246024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree0246024602460246024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 32, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460250_checked, he4Tree02460246024602460246024602460251_checked⟩

private def he4Tree024602460246024602460246024602 : He4Tree := .split 2 he4Tree0246024602460246024602460246024 he4Tree0246024602460246024602460246025

private theorem he4Tree024602460246024602460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 16, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 16, 25 / 16], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 2 false) he4Tree0246024602460246024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box).child 2 true) he4Tree0246024602460246024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246024_checked, he4Tree0246024602460246024602460246025_checked⟩

private def he4Tree024602460246024602460246024603 : He4Tree := .split 0 he4Tree0246024602460246024602460246030 he4Tree0246024602460246024602460246031

private theorem he4Tree024602460246024602460246024603_checked :
    checkHe4Tree (⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree024602460246024602460246024603 = true := by
  have hlo : ((⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 32, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460246030 &&
    checkHe4Tree ((⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602460246031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246030_checked, he4Tree0246024602460246024602460246031_checked⟩

private def he4Tree02460246024602460246024602460 : He4Tree := .split 1 he4Tree024602460246024602460246024602 he4Tree024602460246024602460246024603

private theorem he4Tree02460246024602460246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree02460246024602460246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25 / 16, 25 / 16, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 16, 25 / 16], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024602_checked, he4Tree024602460246024602460246024603_checked⟩

private def he4Tree0246024602460246024602460246 : He4Tree := .split 0 he4Tree02460246024602460246024602460 he4Tree02460246024602460246024602461

private theorem he4Tree0246024602460246024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) he4Tree0246024602460246024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25 / 16, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 16, 25 / 16], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602460_checked, he4Tree02460246024602460246024602461_checked⟩

private def he4Tree02460246024602460246024602470240240 : He4Tree := .split 1 he4Tree024602460246024602460246024702402402 he4Tree024602460246024602460246024702402403

private theorem he4Tree02460246024602460246024602470240240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470240240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 64, 25 / 32, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 64, 25 / 64, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024702402402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024702402403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702402402_checked, he4Tree024602460246024602460246024702402403_checked⟩

private def he4Tree0246024602460246024602460247024024 : He4Tree := .split 0 he4Tree02460246024602460246024602470240240 he4Tree02460246024602460246024602470240241

private theorem he4Tree0246024602460246024602460247024024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460247024024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 64, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 64, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602470240240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602470240241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602470240240_checked, he4Tree02460246024602460246024602470240241_checked⟩

private def he4Tree02460246024602460246024602470240250 : He4Tree := .split 1 he4Tree024602460246024602460246024702402502 he4Tree024602460246024602460246024702402503

private theorem he4Tree02460246024602460246024602470240250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470240250 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 64, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 64, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024702402502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024702402503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702402502_checked, he4Tree024602460246024602460246024702402503_checked⟩

private def he4Tree02460246024602460246024602470240251 : He4Tree := .split 3 he4Tree024602460246024602460246024702402516 he4Tree024602460246024602460246024702402517

private theorem he4Tree02460246024602460246024602470240251_checked :
    checkHe4Tree (⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470240251 = true := by
  have hlo : ((⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 3 false) = (⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 75 / 16]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 3 true) = (⟨![25 / 64, 25 / 64, 25 / 32, 75 / 16], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 3 false) he4Tree024602460246024602460246024702402516 &&
    checkHe4Tree ((⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 3 true) he4Tree024602460246024602460246024702402517) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702402516_checked, he4Tree024602460246024602460246024702402517_checked⟩

private def he4Tree0246024602460246024602460247024025 : He4Tree := .split 0 he4Tree02460246024602460246024602470240250 he4Tree02460246024602460246024602470240251

private theorem he4Tree0246024602460246024602460247024025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460247024025 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 32, 25 / 8], ![25 / 64, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602470240250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602470240251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602470240250_checked, he4Tree02460246024602460246024602470240251_checked⟩

private def he4Tree024602460246024602460246024702402 : He4Tree := .split 2 he4Tree0246024602460246024602460247024024 he4Tree0246024602460246024602460247024025

private theorem he4Tree024602460246024602460246024702402_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246024702402 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 32, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 32, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 2 false) he4Tree0246024602460246024602460247024024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box).child 2 true) he4Tree0246024602460246024602460247024025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460247024024_checked, he4Tree0246024602460246024602460247024025_checked⟩

private def he4Tree02460246024602460246024602470240 : He4Tree := .split 1 he4Tree024602460246024602460246024702402 he4Tree024602460246024602460246024702403

private theorem he4Tree02460246024602460246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 32, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702402_checked, he4Tree024602460246024602460246024702403_checked⟩

private def he4Tree0246024602460246024602460247024 : He4Tree := .split 0 he4Tree02460246024602460246024602470240 he4Tree02460246024602460246024602470241

private theorem he4Tree0246024602460246024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 32, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602470240_checked, he4Tree02460246024602460246024602470241_checked⟩

private def he4Tree024602460246024602460246024702502 : He4Tree := .split 0 he4Tree0246024602460246024602460247025020 he4Tree0246024602460246024602460247025021

private theorem he4Tree024602460246024602460246024702502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246024702502 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 64, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460247025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602460247025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460247025020_checked, he4Tree0246024602460246024602460247025021_checked⟩

private def he4Tree02460246024602460246024602470250 : He4Tree := .split 1 he4Tree024602460246024602460246024702502 he4Tree024602460246024602460246024702503

private theorem he4Tree02460246024602460246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 32, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702502_checked, he4Tree024602460246024602460246024702503_checked⟩

private def he4Tree0246024602460246024602460247025 : He4Tree := .split 0 he4Tree02460246024602460246024602470250 he4Tree02460246024602460246024602470251

private theorem he4Tree0246024602460246024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 32, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602470250_checked, he4Tree02460246024602460246024602470251_checked⟩

private def he4Tree024602460246024602460246024702 : He4Tree := .split 2 he4Tree0246024602460246024602460247024 he4Tree0246024602460246024602460247025

private theorem he4Tree024602460246024602460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 16, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 16, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 2 false) he4Tree0246024602460246024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box).child 2 true) he4Tree0246024602460246024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460247024_checked, he4Tree0246024602460246024602460247025_checked⟩

private def he4Tree024602460246024602460246024703 : He4Tree := .split 0 he4Tree0246024602460246024602460247030 he4Tree0246024602460246024602460247031

private theorem he4Tree024602460246024602460246024703_checked :
    checkHe4Tree (⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246024703 = true := by
  have hlo : ((⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 32, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460247030 &&
    checkHe4Tree ((⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460247030_checked, he4Tree0246024602460246024602460247031_checked⟩

private def he4Tree02460246024602460246024602470 : He4Tree := .split 1 he4Tree024602460246024602460246024702 he4Tree024602460246024602460246024703

private theorem he4Tree02460246024602460246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 16, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 16, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 1 false) he4Tree024602460246024602460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 1 true) he4Tree024602460246024602460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024702_checked, he4Tree024602460246024602460246024703_checked⟩

private def he4Tree0246024602460246024602460247 : He4Tree := .split 0 he4Tree02460246024602460246024602470 he4Tree02460246024602460246024602471

private theorem he4Tree0246024602460246024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 8], ![25 / 16, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 16, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602470_checked, he4Tree02460246024602460246024602471_checked⟩

private def he4Tree024602460246024602460246024 : He4Tree := .split 3 he4Tree0246024602460246024602460246 he4Tree0246024602460246024602460247

private theorem he4Tree024602460246024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25 / 8], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 3 false) he4Tree0246024602460246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box).child 3 true) he4Tree0246024602460246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460246_checked, he4Tree0246024602460246024602460247_checked⟩

private def he4Tree0246024602460246024602460250202 : He4Tree := .split 0 he4Tree02460246024602460246024602502020 he4Tree02460246024602460246024602502021

private theorem he4Tree0246024602460246024602460250202_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460250202 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 64, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 64, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree02460246024602460246024602502020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree02460246024602460246024602502021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602502020_checked, he4Tree02460246024602460246024602502021_checked⟩

private def he4Tree024602460246024602460246025020 : He4Tree := .split 1 he4Tree0246024602460246024602460250202 he4Tree0246024602460246024602460250203

private theorem he4Tree024602460246024602460246025020_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246025020 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 32, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602460250202 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602460250203) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460250202_checked, he4Tree0246024602460246024602460250203_checked⟩

private def he4Tree02460246024602460246024602502 : He4Tree := .split 0 he4Tree024602460246024602460246025020 he4Tree024602460246024602460246025021

private theorem he4Tree02460246024602460246024602502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602502 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 32, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246025020_checked, he4Tree024602460246024602460246025021_checked⟩

private def he4Tree02460246024602460246024602503 : He4Tree := .split 0 he4Tree024602460246024602460246025030 he4Tree024602460246024602460246025031

private theorem he4Tree02460246024602460246024602503_checked :
    checkHe4Tree (⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602503 = true := by
  have hlo : ((⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 32, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246025030 &&
    checkHe4Tree ((⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246025030_checked, he4Tree024602460246024602460246025031_checked⟩

private def he4Tree0246024602460246024602460250 : He4Tree := .split 1 he4Tree02460246024602460246024602502 he4Tree02460246024602460246024602503

private theorem he4Tree0246024602460246024602460250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460250 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 16, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024602502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602502_checked, he4Tree02460246024602460246024602503_checked⟩

private def he4Tree024602460246024602460246025 : He4Tree := .split 0 he4Tree0246024602460246024602460250 he4Tree0246024602460246024602460251

private theorem he4Tree024602460246024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 16, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460250_checked, he4Tree0246024602460246024602460251_checked⟩

private def he4Tree02460246024602460246024602 : He4Tree := .split 2 he4Tree024602460246024602460246024 he4Tree024602460246024602460246025

private theorem he4Tree02460246024602460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 8, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 8, 25 / 8], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 2 false) he4Tree024602460246024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box).child 2 true) he4Tree024602460246024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246024_checked, he4Tree024602460246024602460246025_checked⟩

private def he4Tree02460246024602460246024603 : He4Tree := .split 0 he4Tree024602460246024602460246030 he4Tree024602460246024602460246031

private theorem he4Tree02460246024602460246024603_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree02460246024602460246024603 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 16, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree024602460246024602460246030 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree024602460246024602460246031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246030_checked, he4Tree024602460246024602460246031_checked⟩

private def he4Tree0246024602460246024602460 : He4Tree := .split 1 he4Tree02460246024602460246024602 he4Tree02460246024602460246024603

private theorem he4Tree0246024602460246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree0246024602460246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25 / 8, 25 / 8, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 8, 25 / 8], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024602_checked, he4Tree02460246024602460246024603_checked⟩

private def he4Tree024602460246024602460246 : He4Tree := .split 0 he4Tree0246024602460246024602460 he4Tree0246024602460246024602461

private theorem he4Tree024602460246024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) he4Tree024602460246024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25 / 8, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 8, 25 / 8], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602460_checked, he4Tree0246024602460246024602461_checked⟩

private def he4Tree024602460246024602460247024024025 : He4Tree := .split 3 he4Tree0246024602460246024602470240240256 he4Tree0246024602460246024602470240240257

private theorem he4Tree024602460246024602460247024024025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247024024025 = true := by
  have hlo : ((⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 3 false) = (⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 3 true) = (⟨![0, 0, 25 / 32, 75 / 8], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 3 false) he4Tree0246024602460246024602470240240256 &&
    checkHe4Tree ((⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 3 true) he4Tree0246024602460246024602470240240257) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470240240256_checked, he4Tree0246024602460246024602470240240257_checked⟩

private def he4Tree02460246024602460246024702402402 : He4Tree := .split 2 he4Tree024602460246024602460247024024024 he4Tree024602460246024602460247024024025

private theorem he4Tree02460246024602460246024702402402_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024702402402 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 32, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 32, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 2 false) he4Tree024602460246024602460247024024024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box).child 2 true) he4Tree024602460246024602460247024024025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247024024024_checked, he4Tree024602460246024602460247024024025_checked⟩

private def he4Tree024602460246024602460247024024036 : He4Tree := .split 0 he4Tree0246024602460246024602470240240360 he4Tree0246024602460246024602470240240361

private theorem he4Tree024602460246024602460247024024036_checked :
    checkHe4Tree (⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box) he4Tree024602460246024602460247024024036 = true := by
  have hlo : ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 64, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box).child 0 true) = (⟨![25 / 64, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470240240360 &&
    checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602470240240361) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470240240360_checked, he4Tree0246024602460246024602470240240361_checked⟩

private def he4Tree02460246024602460246024702402403 : He4Tree := .split 3 he4Tree024602460246024602460247024024036 he4Tree024602460246024602460247024024037

private theorem he4Tree02460246024602460246024702402403_checked :
    checkHe4Tree (⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024702402403 = true := by
  have hlo : ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 3 false) = (⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 3 true) = (⟨![0, 25 / 32, 25 / 32, 75 / 8], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 3 false) he4Tree024602460246024602460247024024036 &&
    checkHe4Tree ((⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 3 true) he4Tree024602460246024602460247024024037) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247024024036_checked, he4Tree024602460246024602460247024024037_checked⟩

private def he4Tree0246024602460246024602470240240 : He4Tree := .split 1 he4Tree02460246024602460246024702402402 he4Tree02460246024602460246024702402403

private theorem he4Tree0246024602460246024602470240240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602470240240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 32, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 32, 25 / 32, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024702402402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024702402403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024702402402_checked, he4Tree02460246024602460246024702402403_checked⟩

private def he4Tree024602460246024602460247024024 : He4Tree := .split 0 he4Tree0246024602460246024602470240240 he4Tree0246024602460246024602470240241

private theorem he4Tree024602460246024602460247024024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247024024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 32, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 32, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470240240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602470240241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470240240_checked, he4Tree0246024602460246024602470240241_checked⟩

private def he4Tree02460246024602460246024702402 : He4Tree := .split 2 he4Tree024602460246024602460247024024 he4Tree024602460246024602460247024025

private theorem he4Tree02460246024602460246024702402_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024702402 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 16, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 16, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box).child 2 false) he4Tree024602460246024602460247024024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box).child 2 true) he4Tree024602460246024602460247024025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247024024_checked, he4Tree024602460246024602460247024025_checked⟩

private def he4Tree0246024602460246024602470240 : He4Tree := .split 1 he4Tree02460246024602460246024702402 he4Tree02460246024602460246024702403

private theorem he4Tree0246024602460246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 16, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 16, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024702402_checked, he4Tree02460246024602460246024702403_checked⟩

private def he4Tree024602460246024602460247024 : He4Tree := .split 0 he4Tree0246024602460246024602470240 he4Tree0246024602460246024602470241

private theorem he4Tree024602460246024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 16, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 16, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470240_checked, he4Tree0246024602460246024602470241_checked⟩

private def he4Tree02460246024602460246024702502 : He4Tree := .split 0 he4Tree024602460246024602460247025020 he4Tree024602460246024602460247025021

private theorem he4Tree02460246024602460246024702502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024702502 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 32, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 32, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460247025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602460247025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247025020_checked, he4Tree024602460246024602460247025021_checked⟩

private def he4Tree0246024602460246024602470250 : He4Tree := .split 1 he4Tree02460246024602460246024702502 he4Tree02460246024602460246024702503

private theorem he4Tree0246024602460246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 16, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024702502_checked, he4Tree02460246024602460246024702503_checked⟩

private def he4Tree024602460246024602460247025 : He4Tree := .split 0 he4Tree0246024602460246024602470250 he4Tree0246024602460246024602470251

private theorem he4Tree024602460246024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 16, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470250_checked, he4Tree0246024602460246024602470251_checked⟩

private def he4Tree02460246024602460246024702 : He4Tree := .split 2 he4Tree024602460246024602460247024 he4Tree024602460246024602460247025

private theorem he4Tree02460246024602460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 8, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 2 false) he4Tree024602460246024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box).child 2 true) he4Tree024602460246024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247024_checked, he4Tree024602460246024602460247025_checked⟩

private def he4Tree0246024602460246024602470300 : He4Tree := .split 3 he4Tree02460246024602460246024703006 he4Tree02460246024602460246024703007

private theorem he4Tree0246024602460246024602470300_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602470300 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 false) = (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 true) = (⟨![0, 25 / 8, 25 / 8, 75 / 8], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 false) he4Tree02460246024602460246024703006 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 true) he4Tree02460246024602460246024703007) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024703006_checked, he4Tree02460246024602460246024703007_checked⟩

private def he4Tree024602460246024602460247030 : He4Tree := .split 0 he4Tree0246024602460246024602470300 he4Tree0246024602460246024602470301

private theorem he4Tree024602460246024602460247030_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247030 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 32, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470300 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602470301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470300_checked, he4Tree0246024602460246024602470301_checked⟩

private def he4Tree02460246024602460246024703 : He4Tree := .split 0 he4Tree024602460246024602460247030 he4Tree024602460246024602460247031

private theorem he4Tree02460246024602460246024703_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024703 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 16, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460247030 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460247030_checked, he4Tree024602460246024602460247031_checked⟩

private def he4Tree0246024602460246024602470 : He4Tree := .split 1 he4Tree02460246024602460246024702 he4Tree02460246024602460246024703

private theorem he4Tree0246024602460246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 8, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 8, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 1 false) he4Tree02460246024602460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 1 true) he4Tree02460246024602460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024702_checked, he4Tree02460246024602460246024703_checked⟩

private def he4Tree024602460246024602460247 : He4Tree := .split 0 he4Tree0246024602460246024602470 he4Tree0246024602460246024602471

private theorem he4Tree024602460246024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 4], ![25 / 8, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 8, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602470_checked, he4Tree0246024602460246024602471_checked⟩

private def he4Tree02460246024602460246024 : He4Tree := .split 3 he4Tree024602460246024602460246 he4Tree024602460246024602460247

private theorem he4Tree02460246024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 4]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25 / 4], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 false) he4Tree024602460246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box).child 3 true) he4Tree024602460246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460246_checked, he4Tree024602460246024602460247_checked⟩

private def he4Tree02460246024602460246025020 : He4Tree := .split 1 he4Tree024602460246024602460250202 he4Tree024602460246024602460250203

private theorem he4Tree02460246024602460246025020_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246025020 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 16, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 16, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) he4Tree024602460246024602460250202 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) he4Tree024602460246024602460250203) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460250202_checked, he4Tree024602460246024602460250203_checked⟩

private def he4Tree0246024602460246024602502 : He4Tree := .split 0 he4Tree02460246024602460246025020 he4Tree02460246024602460246025021

private theorem he4Tree0246024602460246024602502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602502 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 16, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 16, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree02460246024602460246025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree02460246024602460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246025020_checked, he4Tree02460246024602460246025021_checked⟩

private def he4Tree0246024602460246024602503004 : He4Tree := .split 3 he4Tree02460246024602460246025030046 he4Tree02460246024602460246025030047

private theorem he4Tree0246024602460246024602503004_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602503004 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box).child 3 false) = (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 75 / 8]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box).child 3 true) = (⟨![0, 25 / 8, 25 / 4, 75 / 8], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box).child 3 false) he4Tree02460246024602460246025030046 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box).child 3 true) he4Tree02460246024602460246025030047) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246025030046_checked, he4Tree02460246024602460246025030047_checked⟩

private def he4Tree024602460246024602460250300 : He4Tree := .split 2 he4Tree0246024602460246024602503004 he4Tree0246024602460246024602503005

private theorem he4Tree024602460246024602460250300_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460250300 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 false) = (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 75 / 8, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 true) = (⟨![0, 25 / 8, 75 / 8, 75 / 8], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 false) he4Tree0246024602460246024602503004 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 true) he4Tree0246024602460246024602503005) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602503004_checked, he4Tree0246024602460246024602503005_checked⟩

private def he4Tree02460246024602460246025030 : He4Tree := .split 0 he4Tree024602460246024602460250300 he4Tree024602460246024602460250301

private theorem he4Tree02460246024602460246025030_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246025030 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 32, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460250300 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602460250301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460250300_checked, he4Tree024602460246024602460250301_checked⟩

private def he4Tree0246024602460246024602503 : He4Tree := .split 0 he4Tree02460246024602460246025030 he4Tree02460246024602460246025031

private theorem he4Tree0246024602460246024602503_checked :
    checkHe4Tree (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602503 = true := by
  have hlo : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 16, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree02460246024602460246025030 &&
    checkHe4Tree ((⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree02460246024602460246025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246025030_checked, he4Tree02460246024602460246025031_checked⟩

private def he4Tree024602460246024602460250 : He4Tree := .split 1 he4Tree0246024602460246024602502 he4Tree0246024602460246024602503

private theorem he4Tree024602460246024602460250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460250 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 8, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) he4Tree0246024602460246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602502_checked, he4Tree0246024602460246024602503_checked⟩

private def he4Tree02460246024602460246025 : He4Tree := .split 0 he4Tree024602460246024602460250 he4Tree024602460246024602460251

private theorem he4Tree02460246024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 8, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460250_checked, he4Tree024602460246024602460251_checked⟩

private def he4Tree0246024602460246024602 : He4Tree := .split 2 he4Tree02460246024602460246024 he4Tree02460246024602460246025

private theorem he4Tree0246024602460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 4, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 4, 25 / 4], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 false) he4Tree02460246024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box).child 2 true) he4Tree02460246024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246024_checked, he4Tree02460246024602460246025_checked⟩

private def he4Tree024602460246024602460300 : He4Tree := .split 0 he4Tree0246024602460246024603000 he4Tree0246024602460246024603001

private theorem he4Tree024602460246024602460300_checked :
    checkHe4Tree (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460300 = true := by
  have hlo : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 32, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 32, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree0246024602460246024603000 &&
    checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree0246024602460246024603001) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024603000_checked, he4Tree0246024602460246024603001_checked⟩

private def he4Tree02460246024602460246030 : He4Tree := .split 0 he4Tree024602460246024602460300 he4Tree024602460246024602460301

private theorem he4Tree02460246024602460246030_checked :
    checkHe4Tree (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246030 = true := by
  have hlo : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 16, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 16, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460300 &&
    checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602460301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460300_checked, he4Tree024602460246024602460301_checked⟩

private def he4Tree0246024602460246024603 : He4Tree := .split 0 he4Tree02460246024602460246030 he4Tree02460246024602460246031

private theorem he4Tree0246024602460246024603_checked :
    checkHe4Tree (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree0246024602460246024603 = true := by
  have hlo : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 8, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree02460246024602460246030 &&
    checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree02460246024602460246031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246030_checked, he4Tree02460246024602460246031_checked⟩

private def he4Tree024602460246024602460 : He4Tree := .split 1 he4Tree0246024602460246024602 he4Tree0246024602460246024603

private theorem he4Tree024602460246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree024602460246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25 / 4, 25 / 4, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25 / 4, 25 / 4], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 1 false) he4Tree0246024602460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 1 true) he4Tree0246024602460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024602_checked, he4Tree0246024602460246024603_checked⟩

private def he4Tree02460246024602460246 : He4Tree := .split 0 he4Tree024602460246024602460 he4Tree024602460246024602461

private theorem he4Tree02460246024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) he4Tree02460246024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25 / 4, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25 / 4, 25 / 4], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 false) he4Tree024602460246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box).child 0 true) he4Tree024602460246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602460_checked, he4Tree024602460246024602461_checked⟩

private def he4Tree0246024602460246024702402 : He4Tree := .split 2 he4Tree02460246024602460247024024 he4Tree02460246024602460247024025

private theorem he4Tree0246024602460246024702402_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box) he4Tree0246024602460246024702402 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 8, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 8, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box).child 2 false) he4Tree02460246024602460247024024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box).child 2 true) he4Tree02460246024602460247024025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460247024024_checked, he4Tree02460246024602460247024025_checked⟩

private def he4Tree024602460246024602470240 : He4Tree := .split 1 he4Tree0246024602460246024702402 he4Tree0246024602460246024702403

private theorem he4Tree024602460246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box) he4Tree024602460246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 8, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 8, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 1 false) he4Tree0246024602460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 1 true) he4Tree0246024602460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024702402_checked, he4Tree0246024602460246024702403_checked⟩

private def he4Tree02460246024602460247024 : He4Tree := .split 0 he4Tree024602460246024602470240 he4Tree024602460246024602470241

private theorem he4Tree02460246024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box) he4Tree02460246024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 8, 25 / 4, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 8, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 0 false) he4Tree024602460246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box).child 0 true) he4Tree024602460246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602470240_checked, he4Tree024602460246024602470241_checked⟩

private def he4Tree024602460246024602470250 : He4Tree := .split 1 he4Tree0246024602460246024702502 he4Tree0246024602460246024702503

private theorem he4Tree024602460246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box) he4Tree024602460246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 8, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 1 false) he4Tree0246024602460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 1 true) he4Tree0246024602460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024702502_checked, he4Tree0246024602460246024702503_checked⟩

private def he4Tree02460246024602460247025 : He4Tree := .split 0 he4Tree024602460246024602470250 he4Tree024602460246024602470251

private theorem he4Tree02460246024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box) he4Tree02460246024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 4, 25 / 2], ![25 / 8, 25 / 4, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 0 false) he4Tree024602460246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 0 true) he4Tree024602460246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602470250_checked, he4Tree024602460246024602470251_checked⟩

private def he4Tree0246024602460246024702 : He4Tree := .split 2 he4Tree02460246024602460247024 he4Tree02460246024602460247025

private theorem he4Tree0246024602460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box) he4Tree0246024602460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 4, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 4, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 2 false) he4Tree02460246024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box).child 2 true) he4Tree02460246024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460247024_checked, he4Tree02460246024602460247025_checked⟩

private def he4Tree0246024602460246024703 : He4Tree := .split 0 he4Tree02460246024602460247030 he4Tree02460246024602460247031

private theorem he4Tree0246024602460246024703_checked :
    checkHe4Tree (⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box) he4Tree0246024602460246024703 = true := by
  have hlo : ((⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 8, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 false) he4Tree02460246024602460247030 &&
    checkHe4Tree ((⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 true) he4Tree02460246024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460247030_checked, he4Tree02460246024602460247031_checked⟩

private def he4Tree024602460246024602470 : He4Tree := .split 1 he4Tree0246024602460246024702 he4Tree0246024602460246024703

private theorem he4Tree024602460246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box) he4Tree024602460246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 4, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25 / 4, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 1 false) he4Tree0246024602460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 1 true) he4Tree0246024602460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024702_checked, he4Tree0246024602460246024703_checked⟩

private def he4Tree02460246024602460247 : He4Tree := .split 0 he4Tree024602460246024602470 he4Tree024602460246024602471

private theorem he4Tree02460246024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box) he4Tree02460246024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25 / 2], ![25 / 4, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25 / 4, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 false) he4Tree024602460246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 0 true) he4Tree024602460246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602470_checked, he4Tree024602460246024602471_checked⟩

private def he4Tree0246024602460246024 : He4Tree := .split 3 he4Tree02460246024602460246 he4Tree02460246024602460247

private theorem he4Tree0246024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box) he4Tree0246024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25 / 2]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25 / 2], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 3 false) he4Tree02460246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box).child 3 true) he4Tree02460246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460246_checked, he4Tree02460246024602460247_checked⟩

private def he4Tree0246024602460246025020 : He4Tree := .split 1 he4Tree02460246024602460250202 he4Tree02460246024602460250203

private theorem he4Tree0246024602460246025020_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box) he4Tree0246024602460246025020 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 8, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 8, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box).child 1 false) he4Tree02460246024602460250202 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box).child 1 true) he4Tree02460246024602460250203) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460250202_checked, he4Tree02460246024602460250203_checked⟩

private def he4Tree024602460246024602502 : He4Tree := .split 0 he4Tree0246024602460246025020 he4Tree0246024602460246025021

private theorem he4Tree024602460246024602502_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box) he4Tree024602460246024602502 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 8, 25 / 4, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 8, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box).child 0 false) he4Tree0246024602460246025020 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box).child 0 true) he4Tree0246024602460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246025020_checked, he4Tree0246024602460246025021_checked⟩

private def he4Tree024602460246024602503 : He4Tree := .split 0 he4Tree0246024602460246025030 he4Tree0246024602460246025031

private theorem he4Tree024602460246024602503_checked :
    checkHe4Tree (⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box) he4Tree024602460246024602503 = true := by
  have hlo : ((⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 8, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 0 false) he4Tree0246024602460246025030 &&
    checkHe4Tree ((⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 0 true) he4Tree0246024602460246025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246025030_checked, he4Tree0246024602460246025031_checked⟩

private def he4Tree02460246024602460250 : He4Tree := .split 1 he4Tree024602460246024602502 he4Tree024602460246024602503

private theorem he4Tree02460246024602460250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box) he4Tree02460246024602460250 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 4, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 1 false) he4Tree024602460246024602502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box).child 1 true) he4Tree024602460246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602502_checked, he4Tree024602460246024602503_checked⟩

private def he4Tree0246024602460246025 : He4Tree := .split 0 he4Tree02460246024602460250 he4Tree02460246024602460251

private theorem he4Tree0246024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box) he4Tree0246024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 4, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 0 false) he4Tree02460246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 0 true) he4Tree02460246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460250_checked, he4Tree02460246024602460251_checked⟩

private def he4Tree024602460246024602 : He4Tree := .split 2 he4Tree0246024602460246024 he4Tree0246024602460246025

private theorem he4Tree024602460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box) he4Tree024602460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25 / 2, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 2, 25 / 2], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 2 false) he4Tree0246024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box).child 2 true) he4Tree0246024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246024_checked, he4Tree0246024602460246025_checked⟩

private def he4Tree0246024602460246030 : He4Tree := .split 0 he4Tree02460246024602460300 he4Tree02460246024602460301

private theorem he4Tree0246024602460246030_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box) he4Tree0246024602460246030 = true := by
  have hlo : ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 8, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box).child 0 false) he4Tree02460246024602460300 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box).child 0 true) he4Tree02460246024602460301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460300_checked, he4Tree02460246024602460301_checked⟩

private def he4Tree024602460246024603 : He4Tree := .split 0 he4Tree0246024602460246030 he4Tree0246024602460246031

private theorem he4Tree024602460246024603_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box) he4Tree024602460246024603 = true := by
  have hlo : ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 4, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 0 false) he4Tree0246024602460246030 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 0 true) he4Tree0246024602460246031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246030_checked, he4Tree0246024602460246031_checked⟩

private def he4Tree02460246024602460 : He4Tree := .split 1 he4Tree024602460246024602 he4Tree024602460246024603

private theorem he4Tree02460246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box) he4Tree02460246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25 / 2, 25 / 2, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 25 / 2, 25 / 2], ![25 / 2, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 1 false) he4Tree024602460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box).child 1 true) he4Tree024602460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024602_checked, he4Tree024602460246024603_checked⟩

private def he4Tree0246024602460246 : He4Tree := .split 0 he4Tree02460246024602460 he4Tree02460246024602461

private theorem he4Tree0246024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box) he4Tree0246024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25 / 2, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 25 / 2, 25 / 2], ![25, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box).child 0 false) he4Tree02460246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box).child 0 true) he4Tree02460246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602460_checked, he4Tree02460246024602461_checked⟩

private def he4Tree02460246024602470240 : He4Tree := .split 1 he4Tree024602460246024702402 he4Tree024602460246024702403

private theorem he4Tree02460246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box) he4Tree02460246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25], ![25 / 4, 25 / 4, 25 / 2, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25 / 4, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 1 false) he4Tree024602460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 1 true) he4Tree024602460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024702402_checked, he4Tree024602460246024702403_checked⟩

private def he4Tree0246024602460247024 : He4Tree := .split 0 he4Tree02460246024602470240 he4Tree02460246024602470241

private theorem he4Tree0246024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box) he4Tree0246024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25], ![25 / 4, 25 / 2, 25 / 2, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25 / 4, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 0 false) he4Tree02460246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box).child 0 true) he4Tree02460246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602470240_checked, he4Tree02460246024602470241_checked⟩

private def he4Tree02460246024602470250 : He4Tree := .split 1 he4Tree024602460246024702502 he4Tree024602460246024702503

private theorem he4Tree02460246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box) he4Tree02460246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 4, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box).child 1 false) he4Tree024602460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box).child 1 true) he4Tree024602460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024702502_checked, he4Tree024602460246024702503_checked⟩

private def he4Tree0246024602460247025 : He4Tree := .split 0 he4Tree02460246024602470250 he4Tree02460246024602470251

private theorem he4Tree0246024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box) he4Tree0246024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25 / 2, 25], ![25 / 4, 25 / 2, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 0 false) he4Tree02460246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 0 true) he4Tree02460246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602470250_checked, he4Tree02460246024602470251_checked⟩

private def he4Tree024602460246024702 : He4Tree := .split 2 he4Tree0246024602460247024 he4Tree0246024602460247025

private theorem he4Tree024602460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box) he4Tree024602460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25 / 2, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25 / 2, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 2 false) he4Tree0246024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box).child 2 true) he4Tree0246024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460247024_checked, he4Tree0246024602460247025_checked⟩

private def he4Tree0246024602460247030 : He4Tree := .split 0 he4Tree02460246024602470300 he4Tree02460246024602470301

private theorem he4Tree0246024602460247030_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box) he4Tree0246024602460247030 = true := by
  have hlo : ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25 / 2, 25], ![25 / 8, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 8, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box).child 0 false) he4Tree02460246024602470300 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box).child 0 true) he4Tree02460246024602470301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602470300_checked, he4Tree02460246024602470301_checked⟩

private def he4Tree024602460246024703 : He4Tree := .split 0 he4Tree0246024602460247030 he4Tree0246024602460247031

private theorem he4Tree024602460246024703_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box) he4Tree024602460246024703 = true := by
  have hlo : ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25 / 2, 25], ![25 / 4, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 0 false) he4Tree0246024602460247030 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 0 true) he4Tree0246024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460247030_checked, he4Tree0246024602460247031_checked⟩

private def he4Tree02460246024602470 : He4Tree := .split 1 he4Tree024602460246024702 he4Tree024602460246024703

private theorem he4Tree02460246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box) he4Tree02460246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 25], ![25 / 2, 25 / 2, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 25 / 2, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 1 false) he4Tree024602460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box).child 1 true) he4Tree024602460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024702_checked, he4Tree024602460246024703_checked⟩

private def he4Tree0246024602460247 : He4Tree := .split 0 he4Tree02460246024602470 he4Tree02460246024602471

private theorem he4Tree0246024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box) he4Tree0246024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 25], ![25 / 2, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 25 / 2, 25], ![25, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box).child 0 false) he4Tree02460246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box).child 0 true) he4Tree02460246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602470_checked, he4Tree02460246024602471_checked⟩

private def he4Tree024602460246024 : He4Tree := .split 3 he4Tree0246024602460246 he4Tree0246024602460247

private theorem he4Tree024602460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box) he4Tree024602460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![25, 25, 25, 25]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 25], ![25, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box).child 3 false) he4Tree0246024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box).child 3 true) he4Tree0246024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460246_checked, he4Tree0246024602460247_checked⟩

private def he4Tree024602460246025020 : He4Tree := .split 1 he4Tree0246024602460250202 he4Tree0246024602460250203

private theorem he4Tree024602460246025020_checked :
    checkHe4Tree (⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box) he4Tree024602460246025020 = true := by
  have hlo : ((⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25, 25], ![25 / 4, 25 / 4, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 4, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box).child 1 false) he4Tree0246024602460250202 &&
    checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box).child 1 true) he4Tree0246024602460250203) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460250202_checked, he4Tree0246024602460250203_checked⟩

private def he4Tree02460246024602502 : He4Tree := .split 0 he4Tree024602460246025020 he4Tree024602460246025021

private theorem he4Tree02460246024602502_checked :
    checkHe4Tree (⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box) he4Tree02460246024602502 = true := by
  have hlo : ((⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25, 25], ![25 / 4, 25 / 2, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 4, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box).child 0 false) he4Tree024602460246025020 &&
    checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box).child 0 true) he4Tree024602460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246025020_checked, he4Tree024602460246025021_checked⟩

private def he4Tree02460246024602503 : He4Tree := .split 0 he4Tree024602460246025030 he4Tree024602460246025031

private theorem he4Tree02460246024602503_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box) he4Tree02460246024602503 = true := by
  have hlo : ((⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25, 25], ![25 / 4, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 0 false) he4Tree024602460246025030 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 0 true) he4Tree024602460246025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246025030_checked, he4Tree024602460246025031_checked⟩

private def he4Tree0246024602460250 : He4Tree := .split 1 he4Tree02460246024602502 he4Tree02460246024602503

private theorem he4Tree0246024602460250_checked :
    checkHe4Tree (⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box) he4Tree0246024602460250 = true := by
  have hlo : ((⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25, 25], ![25 / 2, 25 / 2, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 1 false) he4Tree02460246024602502 &&
    checkHe4Tree ((⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box).child 1 true) he4Tree02460246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602502_checked, he4Tree02460246024602503_checked⟩

private def he4Tree024602460246025 : He4Tree := .split 0 he4Tree0246024602460250 he4Tree0246024602460251

private theorem he4Tree024602460246025_checked :
    checkHe4Tree (⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box) he4Tree024602460246025 = true := by
  have hlo : ((⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25, 25], ![25 / 2, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 25, 25], ![25, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box).child 0 false) he4Tree0246024602460250 &&
    checkHe4Tree ((⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box).child 0 true) he4Tree0246024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460250_checked, he4Tree0246024602460251_checked⟩

private def he4Tree02460246024602 : He4Tree := .split 2 he4Tree024602460246024 he4Tree024602460246025

private theorem he4Tree02460246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box) he4Tree02460246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![25, 25, 25, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25, 25], ![25, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box).child 2 false) he4Tree024602460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box).child 2 true) he4Tree024602460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246024_checked, he4Tree024602460246025_checked⟩

private def he4Tree024602460246030 : He4Tree := .split 0 he4Tree0246024602460300 he4Tree0246024602460301

private theorem he4Tree024602460246030_checked :
    checkHe4Tree (⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box) he4Tree024602460246030 = true := by
  have hlo : ((⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 25, 25, 25], ![25 / 4, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box).child 0 false) he4Tree0246024602460300 &&
    checkHe4Tree ((⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box).child 0 true) he4Tree0246024602460301) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460300_checked, he4Tree0246024602460301_checked⟩

private def he4Tree02460246024603 : He4Tree := .split 0 he4Tree024602460246030 he4Tree024602460246031

private theorem he4Tree02460246024603_checked :
    checkHe4Tree (⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box) he4Tree02460246024603 = true := by
  have hlo : ((⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 25, 25, 25], ![25 / 2, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box).child 0 false) he4Tree024602460246030 &&
    checkHe4Tree ((⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box).child 0 true) he4Tree024602460246031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246030_checked, he4Tree024602460246031_checked⟩

private def he4Tree0246024602460 : He4Tree := .split 1 he4Tree02460246024602 he4Tree02460246024603

private theorem he4Tree0246024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box) he4Tree0246024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![25, 25, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box).child 1 true) = (⟨![0, 25, 25, 25], ![25, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box).child 1 false) he4Tree02460246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box).child 1 true) he4Tree02460246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024602_checked, he4Tree02460246024603_checked⟩

private def he4Tree024602460246 : He4Tree := .split 0 he4Tree0246024602460 he4Tree0246024602461

private theorem he4Tree024602460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box) he4Tree024602460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![25, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box).child 0 true) = (⟨![25, 25, 25, 25], ![50, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box).child 0 false) he4Tree0246024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box).child 0 true) he4Tree0246024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602460_checked, he4Tree0246024602461_checked⟩

private def he4Tree0246024602470240 : He4Tree := .split 1 he4Tree02460246024702402 he4Tree02460246024702403

private theorem he4Tree0246024602470240_checked :
    checkHe4Tree (⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box) he4Tree0246024602470240 = true := by
  have hlo : ((⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 50], ![25 / 2, 25 / 2, 25, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 25 / 2, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box).child 1 false) he4Tree02460246024702402 &&
    checkHe4Tree ((⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box).child 1 true) he4Tree02460246024702403) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024702402_checked, he4Tree02460246024702403_checked⟩

private def he4Tree024602460247024 : He4Tree := .split 0 he4Tree0246024602470240 he4Tree0246024602470241

private theorem he4Tree024602460247024_checked :
    checkHe4Tree (⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box) he4Tree024602460247024 = true := by
  have hlo : ((⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 50], ![25 / 2, 25, 25, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 25 / 2, 50], ![25, 25, 25, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box).child 0 false) he4Tree0246024602470240 &&
    checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box).child 0 true) he4Tree0246024602470241) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602470240_checked, he4Tree0246024602470241_checked⟩

private def he4Tree02460246024702503 : He4Tree := .split 0 he4Tree024602460247025030 he4Tree024602460247025031

private theorem he4Tree02460246024702503_checked :
    checkHe4Tree (⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box) he4Tree02460246024702503 = true := by
  have hlo : ((⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 0 false) = (⟨![0, 25 / 2, 25, 50], ![25 / 4, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 4, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 0 false) he4Tree024602460247025030 &&
    checkHe4Tree ((⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 0 true) he4Tree024602460247025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460247025030_checked, he4Tree024602460247025031_checked⟩

private def he4Tree0246024602470250 : He4Tree := .split 1 he4Tree02460246024702502 he4Tree02460246024702503

private theorem he4Tree0246024602470250_checked :
    checkHe4Tree (⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box) he4Tree0246024602470250 = true := by
  have hlo : ((⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 25, 50], ![25 / 2, 25 / 2, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 1 false) he4Tree02460246024702502 &&
    checkHe4Tree ((⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box).child 1 true) he4Tree02460246024702503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024702502_checked, he4Tree02460246024702503_checked⟩

private def he4Tree024602460247025 : He4Tree := .split 0 he4Tree0246024602470250 he4Tree0246024602470251

private theorem he4Tree024602460247025_checked :
    checkHe4Tree (⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box) he4Tree024602460247025 = true := by
  have hlo : ((⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 25, 50], ![25 / 2, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 25, 50], ![25, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box).child 0 false) he4Tree0246024602470250 &&
    checkHe4Tree ((⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box).child 0 true) he4Tree0246024602470251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602470250_checked, he4Tree0246024602470251_checked⟩

private def he4Tree02460246024702 : He4Tree := .split 2 he4Tree024602460247024 he4Tree024602460247025

private theorem he4Tree02460246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box) he4Tree02460246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 50], ![25, 25, 25, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box).child 2 true) = (⟨![0, 0, 25, 50], ![25, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box).child 2 false) he4Tree024602460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box).child 2 true) he4Tree024602460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460247024_checked, he4Tree024602460247025_checked⟩

private def he4Tree02460246024703 : He4Tree := .split 0 he4Tree024602460247030 he4Tree024602460247031

private theorem he4Tree02460246024703_checked :
    checkHe4Tree (⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box) he4Tree02460246024703 = true := by
  have hlo : ((⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box).child 0 false) = (⟨![0, 25, 25, 50], ![25 / 2, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box).child 0 false) he4Tree024602460247030 &&
    checkHe4Tree ((⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box).child 0 true) he4Tree024602460247031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460247030_checked, he4Tree024602460247031_checked⟩

private def he4Tree0246024602470 : He4Tree := .split 1 he4Tree02460246024702 he4Tree02460246024703

private theorem he4Tree0246024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box) he4Tree0246024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 50], ![25, 25, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box).child 1 true) = (⟨![0, 25, 25, 50], ![25, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box).child 1 false) he4Tree02460246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box).child 1 true) he4Tree02460246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024702_checked, he4Tree02460246024703_checked⟩

private def he4Tree024602460247 : He4Tree := .split 0 he4Tree0246024602470 he4Tree0246024602471

private theorem he4Tree024602460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box) he4Tree024602460247 = true := by
  have hlo : ((⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 50], ![25, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box).child 0 true) = (⟨![25, 25, 25, 50], ![50, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box).child 0 false) he4Tree0246024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box).child 0 true) he4Tree0246024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602470_checked, he4Tree0246024602471_checked⟩

private def he4Tree02460246024 : He4Tree := .split 3 he4Tree024602460246 he4Tree024602460247

private theorem he4Tree02460246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box) he4Tree02460246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![50, 50, 50, 50]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 50], ![50, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box).child 3 false) he4Tree024602460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box).child 3 true) he4Tree024602460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460246_checked, he4Tree024602460247_checked⟩

private def he4Tree02460246025020 : He4Tree := .split 1 he4Tree024602460250202 he4Tree024602460250203

private theorem he4Tree02460246025020_checked :
    checkHe4Tree (⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box) he4Tree02460246025020 = true := by
  have hlo : ((⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 50, 50], ![25 / 2, 25 / 2, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box).child 1 true) = (⟨![0, 25 / 2, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box).child 1 false) he4Tree024602460250202 &&
    checkHe4Tree ((⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box).child 1 true) he4Tree024602460250203) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460250202_checked, he4Tree024602460250203_checked⟩

private def he4Tree0246024602502 : He4Tree := .split 0 he4Tree02460246025020 he4Tree02460246025021

private theorem he4Tree0246024602502_checked :
    checkHe4Tree (⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box) he4Tree0246024602502 = true := by
  have hlo : ((⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 50, 50], ![25 / 2, 25, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25 / 2, 50, 50], ![25, 25, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box).child 0 false) he4Tree02460246025020 &&
    checkHe4Tree ((⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box).child 0 true) he4Tree02460246025021) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246025020_checked, he4Tree02460246025021_checked⟩

private def he4Tree0246024602503 : He4Tree := .split 0 he4Tree02460246025030 he4Tree02460246025031

private theorem he4Tree0246024602503_checked :
    checkHe4Tree (⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box) he4Tree0246024602503 = true := by
  have hlo : ((⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 0 false) = (⟨![0, 25, 50, 50], ![25 / 2, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 0 true) = (⟨![25 / 2, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 0 false) he4Tree02460246025030 &&
    checkHe4Tree ((⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 0 true) he4Tree02460246025031) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246025030_checked, he4Tree02460246025031_checked⟩

private def he4Tree024602460250 : He4Tree := .split 1 he4Tree0246024602502 he4Tree0246024602503

private theorem he4Tree024602460250_checked :
    checkHe4Tree (⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box) he4Tree024602460250 = true := by
  have hlo : ((⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 50, 50], ![25, 25, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 1 true) = (⟨![0, 25, 50, 50], ![25, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 1 false) he4Tree0246024602502 &&
    checkHe4Tree ((⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box).child 1 true) he4Tree0246024602503) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602502_checked, he4Tree0246024602503_checked⟩

private def he4Tree02460246025 : He4Tree := .split 0 he4Tree024602460250 he4Tree024602460251

private theorem he4Tree02460246025_checked :
    checkHe4Tree (⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box) he4Tree02460246025 = true := by
  have hlo : ((⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 50, 50], ![25, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box).child 0 true) = (⟨![25, 25, 50, 50], ![50, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box).child 0 false) he4Tree024602460250 &&
    checkHe4Tree ((⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box).child 0 true) he4Tree024602460251) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460250_checked, he4Tree024602460251_checked⟩

private def he4Tree0246024602 : He4Tree := .split 2 he4Tree02460246024 he4Tree02460246025

private theorem he4Tree0246024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box) he4Tree0246024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![50, 50, 50, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box).child 2 true) = (⟨![0, 0, 50, 50], ![50, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box).child 2 false) he4Tree02460246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box).child 2 true) he4Tree02460246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246024_checked, he4Tree02460246025_checked⟩

private def he4Tree024602460 : He4Tree := .split 1 he4Tree0246024602 he4Tree0246024603

private theorem he4Tree024602460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box) he4Tree024602460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![50, 50, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box).child 1 true) = (⟨![0, 50, 50, 50], ![50, 100, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box).child 1 false) he4Tree0246024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box).child 1 true) he4Tree0246024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024602_checked, he4Tree0246024603_checked⟩

private def he4Tree02460246 : He4Tree := .split 0 he4Tree024602460 he4Tree024602461

private theorem he4Tree02460246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box) he4Tree02460246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![50, 100, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box).child 0 true) = (⟨![50, 50, 50, 50], ![100, 100, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box).child 0 false) he4Tree024602460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box).child 0 true) he4Tree024602461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602460_checked, he4Tree024602461_checked⟩

private def he4Tree0246024702 : He4Tree := .split 2 he4Tree02460247024 he4Tree02460247025

private theorem he4Tree0246024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box) he4Tree0246024702 = true := by
  have hlo : ((⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 100], ![50, 50, 50, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box).child 2 true) = (⟨![0, 0, 50, 100], ![50, 50, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box).child 2 false) he4Tree02460247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box).child 2 true) he4Tree02460247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460247024_checked, he4Tree02460247025_checked⟩

private def he4Tree024602470 : He4Tree := .split 1 he4Tree0246024702 he4Tree0246024703

private theorem he4Tree024602470_checked :
    checkHe4Tree (⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box) he4Tree024602470 = true := by
  have hlo : ((⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 100], ![50, 50, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box).child 1 true) = (⟨![0, 50, 50, 100], ![50, 100, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box).child 1 false) he4Tree0246024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box).child 1 true) he4Tree0246024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024702_checked, he4Tree0246024703_checked⟩

private def he4Tree02460247 : He4Tree := .split 0 he4Tree024602470 he4Tree024602471

private theorem he4Tree02460247_checked :
    checkHe4Tree (⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box) he4Tree02460247 = true := by
  have hlo : ((⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 100], ![50, 100, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box).child 0 true) = (⟨![50, 50, 50, 100], ![100, 100, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box).child 0 false) he4Tree024602470 &&
    checkHe4Tree ((⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box).child 0 true) he4Tree024602471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602470_checked, he4Tree024602471_checked⟩

private def he4Tree0246024 : He4Tree := .split 3 he4Tree02460246 he4Tree02460247

private theorem he4Tree0246024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box) he4Tree0246024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![100, 100, 100, 100]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 100], ![100, 100, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box).child 3 false) he4Tree02460246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box).child 3 true) he4Tree02460247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460246_checked, he4Tree02460247_checked⟩

private def he4Tree024602 : He4Tree := .split 2 he4Tree0246024 he4Tree0246025

private theorem he4Tree024602_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box) he4Tree024602 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![100, 100, 100, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box).child 2 true) = (⟨![0, 0, 100, 100], ![100, 100, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box).child 2 false) he4Tree0246024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box).child 2 true) he4Tree0246025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246024_checked, he4Tree0246025_checked⟩

private def he4Tree02460 : He4Tree := .split 1 he4Tree024602 he4Tree024603

private theorem he4Tree02460_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box) he4Tree02460 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![100, 100, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box).child 1 true) = (⟨![0, 100, 100, 100], ![100, 200, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box).child 1 false) he4Tree024602 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box).child 1 true) he4Tree024603) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024602_checked, he4Tree024603_checked⟩

private def he4Tree0246 : He4Tree := .split 0 he4Tree02460 he4Tree02461

private theorem he4Tree0246_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box) he4Tree0246 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 0], ![100, 200, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box).child 0 true) = (⟨![100, 100, 100, 100], ![200, 200, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box).child 0 false) he4Tree02460 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box).child 0 true) he4Tree02461) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02460_checked, he4Tree02461_checked⟩

private def he4Tree024702 : He4Tree := .split 2 he4Tree0247024 he4Tree0247025

private theorem he4Tree024702_checked :
    checkHe4Tree (⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box) he4Tree024702 = true := by
  have hlo : ((⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 200], ![100, 100, 100, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box).child 2 true) = (⟨![0, 0, 100, 200], ![100, 100, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box).child 2 false) he4Tree0247024 &&
    checkHe4Tree ((⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box).child 2 true) he4Tree0247025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0247024_checked, he4Tree0247025_checked⟩

private def he4Tree02470 : He4Tree := .split 1 he4Tree024702 he4Tree024703

private theorem he4Tree02470_checked :
    checkHe4Tree (⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box) he4Tree02470 = true := by
  have hlo : ((⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 200], ![100, 100, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box).child 1 true) = (⟨![0, 100, 100, 200], ![100, 200, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box).child 1 false) he4Tree024702 &&
    checkHe4Tree ((⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box).child 1 true) he4Tree024703) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024702_checked, he4Tree024703_checked⟩

private def he4Tree0247 : He4Tree := .split 0 he4Tree02470 he4Tree02471

private theorem he4Tree0247_checked :
    checkHe4Tree (⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box) he4Tree0247 = true := by
  have hlo : ((⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box).child 0 false) = (⟨![0, 0, 0, 200], ![100, 200, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box).child 0 true) = (⟨![100, 100, 100, 200], ![200, 200, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box).child 0 false) he4Tree02470 &&
    checkHe4Tree ((⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box).child 0 true) he4Tree02471) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02470_checked, he4Tree02471_checked⟩

private def he4Tree024 : He4Tree := .split 3 he4Tree0246 he4Tree0247

private theorem he4Tree024_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box) he4Tree024 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box).child 3 false) = (⟨![0, 0, 0, 0], ![200, 200, 200, 200]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box).child 3 true) = (⟨![0, 0, 0, 200], ![200, 200, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box).child 3 false) he4Tree0246 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box).child 3 true) he4Tree0247) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0246_checked, he4Tree0247_checked⟩

private def he4Tree02 : He4Tree := .split 2 he4Tree024 he4Tree025

private theorem he4Tree02_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box) he4Tree02 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box).child 2 false) = (⟨![0, 0, 0, 0], ![200, 200, 200, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box).child 2 true) = (⟨![0, 0, 200, 200], ![200, 200, 400, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box).child 2 false) he4Tree024 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box).child 2 true) he4Tree025) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree024_checked, he4Tree025_checked⟩

private def he4Tree0 : He4Tree := .split 1 he4Tree02 he4Tree03

private theorem he4Tree0_checked :
    checkHe4Tree (⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box) he4Tree0 = true := by
  have hlo : ((⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box).child 1 false) = (⟨![0, 0, 0, 0], ![200, 200, 400, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : ((⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box).child 1 true) = (⟨![0, 200, 200, 200], ![200, 400, 400, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box).child 1 false) he4Tree02 &&
    checkHe4Tree ((⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box).child 1 true) he4Tree03) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree02_checked, he4Tree03_checked⟩

private def he4Tree : He4Tree := .split 0 he4Tree0 he4Tree1

private theorem he4Tree_checked :
    checkHe4Tree He4Box.root he4Tree = true := by
  have hlo : (He4Box.root.child 0 false) = (⟨![0, 0, 0, 0], ![200, 400, 400, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  have hhi : (He4Box.root.child 0 true) = (⟨![200, 200, 200, 200], ![400, 400, 400, 400]⟩ : He4Box) := by
    apply boxes_eq
    · funext i
      fin_cases i <;> decide +kernel
    · funext i
      fin_cases i <;> decide +kernel
  change (checkHe4Tree (He4Box.root.child 0 false) he4Tree0 &&
    checkHe4Tree (He4Box.root.child 0 true) he4Tree1) = true
  rewrite [hlo, hhi]
  exact Bool.and_eq_true_iff.mpr ⟨he4Tree0_checked, he4Tree1_checked⟩

theorem he4_geometry_ge_25 (x : He4Config) (hx : Function.Injective x) :
    25 ≤ he4GeomPotential x := he4_geometry_of_check he4Tree he4Tree_checked x hx

end W4Ionization.HeliumDianion
