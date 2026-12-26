module

public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData1
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData2
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData3
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData4

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

theorem boxes_eq (a b : He4Box) (lo : a.lo = b.lo)
    (hi : a.hi = b.hi) : a = b := by
  cases a
  cases b
  rw [He4Box.mk.injEq]
  exact ⟨lo, hi⟩

def he4Tree02460246024602460246024602460246024 : He4Tree := .split 3 he4Tree024602460246024602460246024602460246 he4Tree024602460246024602460246024602460247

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

def he4Tree02460246024602460246024602460246025 : He4Tree := .split 0 he4Tree024602460246024602460246024602460250 he4Tree024602460246024602460246024602460251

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

def he4Tree0246024602460246024602460246024602 : He4Tree := .split 2 he4Tree02460246024602460246024602460246024 he4Tree02460246024602460246024602460246025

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

def he4Tree024602460246024602460246024602460 : He4Tree := .split 1 he4Tree0246024602460246024602460246024602 he4Tree0246024602460246024602460246024603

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

def he4Tree02460246024602460246024602460246 : He4Tree := .split 0 he4Tree024602460246024602460246024602460 he4Tree024602460246024602460246024602461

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

def he4Tree024602460246024602460246024602470240 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702402 he4Tree0246024602460246024602460246024702403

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

def he4Tree02460246024602460246024602460247024 : He4Tree := .split 0 he4Tree024602460246024602460246024602470240 he4Tree024602460246024602460246024602470241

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

def he4Tree024602460246024602460246024602470250 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702502 he4Tree0246024602460246024602460246024702503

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

def he4Tree02460246024602460246024602460247025 : He4Tree := .split 0 he4Tree024602460246024602460246024602470250 he4Tree024602460246024602460246024602470251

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

def he4Tree0246024602460246024602460246024702 : He4Tree := .split 2 he4Tree02460246024602460246024602460247024 he4Tree02460246024602460246024602460247025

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

def he4Tree0246024602460246024602460246024703 : He4Tree := .split 0 he4Tree02460246024602460246024602460247030 he4Tree02460246024602460246024602460247031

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

def he4Tree024602460246024602460246024602470 : He4Tree := .split 1 he4Tree0246024602460246024602460246024702 he4Tree0246024602460246024602460246024703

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

def he4Tree02460246024602460246024602460247 : He4Tree := .split 0 he4Tree024602460246024602460246024602470 he4Tree024602460246024602460246024602471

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

def he4Tree0246024602460246024602460246024 : He4Tree := .split 3 he4Tree02460246024602460246024602460246 he4Tree02460246024602460246024602460247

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

def he4Tree024602460246024602460246024602502 : He4Tree := .split 0 he4Tree0246024602460246024602460246025020 he4Tree0246024602460246024602460246025021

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

def he4Tree02460246024602460246024602460250 : He4Tree := .split 1 he4Tree024602460246024602460246024602502 he4Tree024602460246024602460246024602503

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

def he4Tree0246024602460246024602460246025 : He4Tree := .split 0 he4Tree02460246024602460246024602460250 he4Tree02460246024602460246024602460251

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

def he4Tree024602460246024602460246024602 : He4Tree := .split 2 he4Tree0246024602460246024602460246024 he4Tree0246024602460246024602460246025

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

def he4Tree024602460246024602460246024603 : He4Tree := .split 0 he4Tree0246024602460246024602460246030 he4Tree0246024602460246024602460246031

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

def he4Tree02460246024602460246024602460 : He4Tree := .split 1 he4Tree024602460246024602460246024602 he4Tree024602460246024602460246024603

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

def he4Tree0246024602460246024602460246 : He4Tree := .split 0 he4Tree02460246024602460246024602460 he4Tree02460246024602460246024602461

theorem he4Tree0246024602460246024602460246_checked :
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

def he4Tree02460246024602460246024602470240240 : He4Tree := .split 1 he4Tree024602460246024602460246024702402402 he4Tree024602460246024602460246024702402403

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

def he4Tree0246024602460246024602460247024024 : He4Tree := .split 0 he4Tree02460246024602460246024602470240240 he4Tree02460246024602460246024602470240241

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

def he4Tree02460246024602460246024602470240250 : He4Tree := .split 1 he4Tree024602460246024602460246024702402502 he4Tree024602460246024602460246024702402503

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

def he4Tree02460246024602460246024602470240251 : He4Tree := .split 3 he4Tree024602460246024602460246024702402516 he4Tree024602460246024602460246024702402517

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

def he4Tree0246024602460246024602460247024025 : He4Tree := .split 0 he4Tree02460246024602460246024602470240250 he4Tree02460246024602460246024602470240251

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

def he4Tree024602460246024602460246024702402 : He4Tree := .split 2 he4Tree0246024602460246024602460247024024 he4Tree0246024602460246024602460247024025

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

def he4Tree02460246024602460246024602470240 : He4Tree := .split 1 he4Tree024602460246024602460246024702402 he4Tree024602460246024602460246024702403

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

def he4Tree0246024602460246024602460247024 : He4Tree := .split 0 he4Tree02460246024602460246024602470240 he4Tree02460246024602460246024602470241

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

def he4Tree024602460246024602460246024702502 : He4Tree := .split 0 he4Tree0246024602460246024602460247025020 he4Tree0246024602460246024602460247025021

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

def he4Tree02460246024602460246024602470250 : He4Tree := .split 1 he4Tree024602460246024602460246024702502 he4Tree024602460246024602460246024702503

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

def he4Tree0246024602460246024602460247025 : He4Tree := .split 0 he4Tree02460246024602460246024602470250 he4Tree02460246024602460246024602470251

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

def he4Tree024602460246024602460246024702 : He4Tree := .split 2 he4Tree0246024602460246024602460247024 he4Tree0246024602460246024602460247025

theorem he4Tree024602460246024602460246024702_checked :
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

def he4Tree024602460246024602460246024703 : He4Tree := .split 0 he4Tree0246024602460246024602460247030 he4Tree0246024602460246024602460247031

end AtomicIonization.HeliumDianion
