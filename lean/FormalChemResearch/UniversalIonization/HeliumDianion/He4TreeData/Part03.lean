module

public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion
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

def he4Tree0246024602460246024602503004 : He4Tree := .split 3 he4Tree02460246024602460246025030046 he4Tree02460246024602460246025030047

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

def he4Tree024602460246024602460250300 : He4Tree := .split 2 he4Tree0246024602460246024602503004 he4Tree0246024602460246024602503005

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

def he4Tree02460246024602460246025030 : He4Tree := .split 0 he4Tree024602460246024602460250300 he4Tree024602460246024602460250301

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

def he4Tree0246024602460246024602503 : He4Tree := .split 0 he4Tree02460246024602460246025030 he4Tree02460246024602460246025031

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

def he4Tree024602460246024602460250 : He4Tree := .split 1 he4Tree0246024602460246024602502 he4Tree0246024602460246024602503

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

def he4Tree02460246024602460246025 : He4Tree := .split 0 he4Tree024602460246024602460250 he4Tree024602460246024602460251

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

def he4Tree0246024602460246024602 : He4Tree := .split 2 he4Tree02460246024602460246024 he4Tree02460246024602460246025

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

def he4Tree024602460246024602460300 : He4Tree := .split 0 he4Tree0246024602460246024603000 he4Tree0246024602460246024603001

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

def he4Tree02460246024602460246030 : He4Tree := .split 0 he4Tree024602460246024602460300 he4Tree024602460246024602460301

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

def he4Tree0246024602460246024603 : He4Tree := .split 0 he4Tree02460246024602460246030 he4Tree02460246024602460246031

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

def he4Tree024602460246024602460 : He4Tree := .split 1 he4Tree0246024602460246024602 he4Tree0246024602460246024603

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

def he4Tree02460246024602460246 : He4Tree := .split 0 he4Tree024602460246024602460 he4Tree024602460246024602461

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

def he4Tree0246024602460246024702402 : He4Tree := .split 2 he4Tree02460246024602460247024024 he4Tree02460246024602460247024025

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

def he4Tree024602460246024602470240 : He4Tree := .split 1 he4Tree0246024602460246024702402 he4Tree0246024602460246024702403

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

def he4Tree02460246024602460247024 : He4Tree := .split 0 he4Tree024602460246024602470240 he4Tree024602460246024602470241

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

def he4Tree024602460246024602470250 : He4Tree := .split 1 he4Tree0246024602460246024702502 he4Tree0246024602460246024702503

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

def he4Tree02460246024602460247025 : He4Tree := .split 0 he4Tree024602460246024602470250 he4Tree024602460246024602470251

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

def he4Tree0246024602460246024702 : He4Tree := .split 2 he4Tree02460246024602460247024 he4Tree02460246024602460247025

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

def he4Tree0246024602460246024703 : He4Tree := .split 0 he4Tree02460246024602460247030 he4Tree02460246024602460247031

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

def he4Tree024602460246024602470 : He4Tree := .split 1 he4Tree0246024602460246024702 he4Tree0246024602460246024703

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

def he4Tree02460246024602460247 : He4Tree := .split 0 he4Tree024602460246024602470 he4Tree024602460246024602471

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

def he4Tree0246024602460246024 : He4Tree := .split 3 he4Tree02460246024602460246 he4Tree02460246024602460247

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

def he4Tree0246024602460246025020 : He4Tree := .split 1 he4Tree02460246024602460250202 he4Tree02460246024602460250203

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

def he4Tree024602460246024602502 : He4Tree := .split 0 he4Tree0246024602460246025020 he4Tree0246024602460246025021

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

def he4Tree024602460246024602503 : He4Tree := .split 0 he4Tree0246024602460246025030 he4Tree0246024602460246025031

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

def he4Tree02460246024602460250 : He4Tree := .split 1 he4Tree024602460246024602502 he4Tree024602460246024602503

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

def he4Tree0246024602460246025 : He4Tree := .split 0 he4Tree02460246024602460250 he4Tree02460246024602460251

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

def he4Tree024602460246024602 : He4Tree := .split 2 he4Tree0246024602460246024 he4Tree0246024602460246025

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

def he4Tree0246024602460246030 : He4Tree := .split 0 he4Tree02460246024602460300 he4Tree02460246024602460301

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

def he4Tree024602460246024603 : He4Tree := .split 0 he4Tree0246024602460246030 he4Tree0246024602460246031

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

def he4Tree02460246024602460 : He4Tree := .split 1 he4Tree024602460246024602 he4Tree024602460246024603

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

def he4Tree0246024602460246 : He4Tree := .split 0 he4Tree02460246024602460 he4Tree02460246024602461

theorem he4Tree0246024602460246_checked :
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

def he4Tree02460246024602470240 : He4Tree := .split 1 he4Tree024602460246024702402 he4Tree024602460246024702403

theorem he4Tree02460246024602470240_checked :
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

def he4Tree0246024602460247024 : He4Tree := .split 0 he4Tree02460246024602470240 he4Tree02460246024602470241

end AtomicIonization.HeliumDianion
