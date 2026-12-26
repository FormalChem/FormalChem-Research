module

public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData.Part04

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion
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

def he4Tree024602460 : He4Tree := .split 1 he4Tree0246024602 he4Tree0246024603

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

def he4Tree02460246 : He4Tree := .split 0 he4Tree024602460 he4Tree024602461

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

def he4Tree0246024702 : He4Tree := .split 2 he4Tree02460247024 he4Tree02460247025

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

def he4Tree024602470 : He4Tree := .split 1 he4Tree0246024702 he4Tree0246024703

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

def he4Tree02460247 : He4Tree := .split 0 he4Tree024602470 he4Tree024602471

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

def he4Tree0246024 : He4Tree := .split 3 he4Tree02460246 he4Tree02460247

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

def he4Tree024602 : He4Tree := .split 2 he4Tree0246024 he4Tree0246025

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

def he4Tree02460 : He4Tree := .split 1 he4Tree024602 he4Tree024603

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

def he4Tree0246 : He4Tree := .split 0 he4Tree02460 he4Tree02461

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

def he4Tree024702 : He4Tree := .split 2 he4Tree0247024 he4Tree0247025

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

def he4Tree02470 : He4Tree := .split 1 he4Tree024702 he4Tree024703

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

def he4Tree0247 : He4Tree := .split 0 he4Tree02470 he4Tree02471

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

def he4Tree024 : He4Tree := .split 3 he4Tree0246 he4Tree0247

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

def he4Tree02 : He4Tree := .split 2 he4Tree024 he4Tree025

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

def he4Tree0 : He4Tree := .split 1 he4Tree02 he4Tree03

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

def he4Tree : He4Tree := .split 0 he4Tree0 he4Tree1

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

end AtomicIonization.HeliumDianion
