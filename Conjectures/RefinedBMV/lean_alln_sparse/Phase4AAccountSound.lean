import Phase4APackedSound
import Phase4AWindows
import Phase4ATerms

namespace RefinedBMV.AllNCubic.Interior
open Finset Phase4ARatio

abbrev Phase4ACheckedReceipts := Phase4AWindow 0 149732 0x33aee6b244c8721eb97a0dd7000000008faa1c5b3e8868b43fb1fbea00000000bedef6a62746fb9ac69805aa000000003c45028d7cf018359ce3109d00000000522484d1e99337cbb7cf120a000000008546d306291b68d6c5fb6dd400000000fefbffb6daa5365eece447c400000000386ae5fb7afa66e4c6dbf33b000000007c8248b7860ccab967ec586900000000ff44af6cc4a379c428c5009600000000fff2e4f57477356186d6933c

theorem phase4a_record_checked (verified : Phase4ACheckedReceipts) (i : Fin phase4aCount) :
    phase4aRecordOK rectWitness i.val = true := by
  apply List.all_eq_true.mp verified.valid
  exact List.mem_range'.mpr ⟨i.val,i.isLt,by simp⟩

def phase4aNegSet : Finset (Fin phase4aCount) :=
  univ.filter fun i => phase4aNegative i.val = true

def phase4aAssign (i : Fin phase4aCount) : Fin 11 :=
  ⟨phase4aOwner i.val % 11, Nat.mod_lt _ (by decide +kernel)⟩

theorem phase4a_owner_val (verified : Phase4ACheckedReceipts) {i : Fin phase4aCount} (hi : i ∈ phase4aNegSet) :
    (phase4aAssign i).val = phase4aOwner i.val := by
  have h := phase4a_record_checked verified i
  have hn := (mem_filter.mp hi).2
  simp only [phase4aRecordOK,hn,ite_true,decide_eq_true_eq] at h
  exact Nat.mod_eq_of_lt h.1

private theorem debit_lt (i : Nat) : phase4aDebit i < 2^96 := by
  unfold phase4aDebit phase4aReceipt
  split
  · rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (by decide +kernel : 0 < 2^30)).2
    apply (Nat.mod_lt _ (by decide +kernel : 0 < 2^126)).trans_le
    decide +kernel
  · decide +kernel

def phase4aSpent (j : Fin 11) :=
  ∑ i ∈ phase4aNegSet.filter (fun i => phase4aAssign i = j), phase4aDebit i.val

private theorem spent_small (j : Fin 11) : phase4aSpent j < 2^128 := by
  let s := phase4aNegSet.filter fun i => phase4aAssign i = j
  have hcard : s.card ≤ phase4aCount := (card_le_univ s).trans_eq (Fintype.card_fin phase4aCount)
  calc
    phase4aSpent j ≤ ∑ _i ∈ s, (2:Nat)^96 := sum_le_sum fun i _ => (debit_lt i.val).le
    _ = s.card * 2^96 := by simp
    _ ≤ 149732 * 2^96 := Nat.mul_le_mul_right _ hcard
    _ < 2^128 := by decide +kernel

private theorem canon_small : ∀ j : Fin 11, phase4aAnchorTotal j.val < 2^96 := by decide +kernel

private theorem total_mass (verified : Phase4ACheckedReceipts) :
    ∑ i : Fin phase4aCount, phase4aReceiptMass i.val =
    ∑ j : Fin 11, phase4aAnchorTotal j.val * (2^128)^j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := verified.budget
  rw [← List.range_eq_range'] at h
  rw [← List.sum_toFinset phase4aReceiptMass (List.nodup_range (n := 149732))] at h
  simp only [List.toFinset_range] at h
  exact h.trans (by decide +kernel)

theorem phase4a_spent_exact (verified : Phase4ACheckedReceipts) (j : Fin 11) : phase4aSpent j = phase4aAnchorTotal j.val := by
  have hsum : ∑ j : Fin 11, phase4aSpent j * (2^128)^j.val =
      ∑ j : Fin 11, phase4aAnchorTotal j.val * (2^128)^j.val := by
    rw [← total_mass verified]
    let f (i : Fin phase4aCount) := phase4aDebit i.val * (2^128)^(phase4aAssign i).val
    calc
      _ = ∑ j : Fin 11, ∑ i ∈ phase4aNegSet.filter (fun i => phase4aAssign i = j), f i := by
        apply sum_congr rfl
        intro a _
        rw [phase4aSpent,sum_mul]
        apply sum_congr rfl
        intro i hi
        simp [f,(mem_filter.mp hi).2]
      _ = ∑ i ∈ phase4aNegSet, f i := sum_fiberwise _ _ _
      _ = _ := by
        rw [phase4aNegSet,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hn : phase4aNegative i.val = true
        · have hi : i ∈ phase4aNegSet := mem_filter.mpr ⟨mem_univ _,hn⟩
          simp [phase4aReceiptMass,hn,f,phase4a_owner_val verified hi]
        · simp [phase4aReceiptMass,hn]
  have hj := phase4a_packing_unique (univ : Finset (Fin 11)) Fin.val
    (fun a => (phase4aSpent a:ℤ)) (fun a => (phase4aAnchorTotal a.val:ℤ))
    (B := (2:ℤ)^128) (by positivity) (fun _ _ _ _ h => Fin.ext h)
    (by
      intro a _
      have h₁ : (phase4aSpent a:ℤ) < 2^128 := by exact_mod_cast spent_small a
      have h₂ : (phase4aAnchorTotal a.val:ℤ) < 2^96 := by exact_mod_cast canon_small a
      have h₃ : (2:ℤ)^96 < 2^128 := by decide +kernel
      rw [abs_lt]; omega)
    (by exact_mod_cast hsum) j (mem_univ j)
  exact_mod_cast hj

end RefinedBMV.AllNCubic.Interior
