module

public import FormalChemResearch.CoupledCluster.SD.ThreeHoles

@[expose] public section


noncomputable section
open Matrix Module

namespace FormalChemResearch.CCSD.Four

abbrev I : Type := Fin 4

def triple (i : I) : Occ 4 3 :=
  ⟨Finset.erase Finset.univ i, by simp⟩

def dualIndex : I ≃ Occ 4 3 := Equiv.ofBijective (fun i => triple i) (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h => (Finset.erase_inj _ (Finset.mem_univ _)).mp
    (congrArg Subtype.val h), by simp [Occ, I, Fintype.card_finset_len]⟩)

def gap (i j : I) (h : i ≠ j) : Occ 4 2 :=
  ⟨Finset.erase (triple i).1 j, by
    rw [Finset.card_erase_of_mem (by simp [triple,h.symm]), (triple i).property]⟩

theorem gap_swap (i j : I) (h : i ≠ j) : gap i j h = gap j i h.symm :=
  Subtype.ext Finset.erase_right_comm

theorem fits (i j : I) (h : i ≠ j) : (gap i j h).val ⊆ (triple i).val :=
  Finset.erase_subset _ _

theorem missing (i j : I) (h : i ≠ j) : remainder (triple i) (gap i j h) (fits i j h) = atom j := by
  apply Subtype.ext
  ext a
  simp [remainder, complement, gap, atom, triple]
  grind

theorem parity (i j : I) (h : i ≠ j) :
    (invCount (gap i j h).val (atom j).val + j.val) % 2 ≠
    (invCount (gap j i h.symm).val (atom i).val + i.val) % 2 := by
  revert i j
  decide +kernel

variable {F : Type} [Field F]

def sign (F : Type) [Field F] (i : I) : F := (-1:F) ^ (i : ℕ)
def eps (F : Type) [Field F] (i j : I) (h : i ≠ j) : F :=
  (-1 : F) ^ invCount (gap i j h).1 (atom j).1

theorem eps_sign (i j : I) (h : i ≠ j) :
    eps F j i h.symm * sign F i = -(eps F i j h * sign F j) := by
  unfold eps sign
  rw [← pow_add, ← pow_add]
  have hp := parity i j h
  have e (n : ℕ) : (-1:F)^n = (-1:F)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
    simp
  rw [e, e (invCount (gap i j h).val (atom j).val + j.val)]
  generalize invCount (gap i j h).val (atom j).val + j.val = a at *
  generalize invCount (gap j i h.symm).val (atom i).val + i.val = b at *
  rcases (show a%2 = 0 ∧ b%2 = 1 ∨ a%2 = 1 ∧ b%2 = 0 by omega) with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp [ha,hb]

abbrev Singles (F : Type) := (a : Exc 4 4 1) → F
abbrev Covector (F : Type) := (a : Exc 4 4 3) → F

def cols (s : Singles F) (a i : I) : F := s (atom i, atom a)
def dual (t : Covector F) (a i : I) : F := sign F i * sign F a * t (triple i,triple a)

theorem dual_zero (t : Covector F) (h : ∀ a, dual t a = 0) : t = 0 := by
  funext z
  obtain ⟨i,hi⟩ := dualIndex.surjective z.1
  obtain ⟨a,ha⟩ := dualIndex.surjective z.2
  rw [← Prod.mk.eta (p := z), ← hi, ← ha]
  simpa [dual, sign, dualIndex] using congrFun (h a) i

theorem inc_gap (s : Singles F) (i j a b : I) (h : i ≠ j) (g : a ≠ b) :
    incMatrix s (triple i,triple a) (gap i j h,gap a b g) =
      eps F i j h * eps F a b g * cols s b j := by
  let u := (gap i j h,gap a b g)
  let w := (triple i,triple a)
  have hu : inside u w := ⟨fits i j h, fits a b g⟩
  have he : rest u w hu (show 3=2+1 from rfl) = (atom j,atom b) :=
    Prod.ext (missing i j h) (missing a b g)
  rw [inc_entry, dite_eq_left hu, he, crossings, pow_add]
  rfl

/-- Polarization of every two by two minor. Columns are indexed first. -/
def Polar (M X : I → I → F) : Prop :=
  ∀ a b i j : I, M a i * X b j + M b j * X a i = M a j * X b i + M b i * X a j

theorem polar_of_annihilator (s : Singles F) (t : Covector F)
    (ht : t ∈ (incMatrix s)ᵀ.mulVecLin.ker) : Polar (cols s) (dual t) := by
  intro a b i j
  by_cases h : i = j
  · subst j; rfl
  by_cases g : a = b
  · subst b; ring
  let u := (gap i j h, gap a b g)
  let f (r c : I) := incMatrix s (triple r,triple c) u * t (triple r,triple c)
  have h0 : ∑ r, ∑ c, f r c = 0 := by
    have he := congrFun (LinearMap.mem_ker.mp ht) u
    rw [mulVecLin_apply, mulVec_apply, dotProduct] at he
    rw [← Fintype.sum_prod_type (fun p : I × I => f p.1 p.2)]
    exact (Fintype.sum_equiv (Equiv.prodCongr dualIndex dualIndex) _ _ (fun _ => rfl)).trans he
  have fit (r u v : I) (hu : u ≠ v) (hr : (gap u v hu).val ⊆ (triple r).val) :
      r ∈ ({u,v} : Finset I) := by
    by_contra hn
    have hmem : r ∈ (gap u v hu).val := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [gap, triple, hn.1, hn.2]
    simpa [triple] using hr hmem
  have h4 : f i a + f i b + (f j a + f j b) = 0 := by
    rw [← Finset.sum_pair g, ← Finset.sum_pair g, ← Finset.sum_pair (f := fun r => ∑ c ∈ ({a,b} : Finset I), f r c) h]
    refine Eq.trans ?_ h0
    calc
      _ = ∑ r ∈ ({i,j} : Finset I), ∑ c, f r c := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c _ hc
        unfold f
        rw [inc_entry, dite_eq_right (show ¬ inside u (triple r, triple c) from
          fun e => hc (fit c a b g e.2)), zero_mul]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        apply Finset.sum_eq_zero
        intro c _
        unfold f
        rw [inc_entry, dite_eq_right (show ¬ inside u (triple r, triple c) from
          fun e => hr (fit r i j h e.1)), zero_mul]
  have hia := inc_gap s i j a b h g
  have hib := inc_gap s i j b a h (Ne.symm g)
  have hja := inc_gap s j i a b (Ne.symm h) g
  have hjb := inc_gap s j i b a (Ne.symm h) (Ne.symm g)
  rw [← gap_swap a b g] at hib hjb
  rw [← gap_swap i j h] at hja hjb
  unfold f u at h4
  rw [hia,hib,hja,hjb] at h4
  have hs (k : I) : sign F k * sign F k = 1 := by
    unfold sign; rw [← pow_add, ← two_mul, pow_mul]; simp
  have e (k l : I) (hne : k ≠ l) :
      eps F l k hne.symm = -eps F k l hne * sign F l * sign F k := by
    rw [neg_mul, ← eps_sign k l hne, mul_assoc, hs, mul_one]
  rw [e a b g, e i j h] at h4
  apply mul_left_cancel₀ (show eps F i j h * eps F a b g ≠ 0 by simp [eps])
  unfold dual
  have hsq (k : I) : sign F k ^ 2 = 1 := by rw [sq, hs]
  linear_combination (norm := (ring_nf; simp only [hsq]; ring)) sign F i * sign F a * h4

end FormalChemResearch.CCSD.Four
