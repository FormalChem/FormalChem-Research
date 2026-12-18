import Conjectures.CoupledCluster.CCBeH2ContinuousBranch
import Conjectures.CoupledCluster.CCBeH2ActiveBridge
import Conjectures.CoupledCluster.CCN2ActiveBridge

/-! Real-valued Slater–Condon bridges for the 36-determinant BeH₂ CCSD active space
and the 103-determinant N₂ spin-orbital CCD active space.

Part 1 generalizes `CCBeH2ActiveBridge` directly to arbitrary real active integrals
`BeH2ActiveIntegralsR`, proves full integral symmetry (`symH`, `symG`) and selection
rules (`selH`, `selG`) for Stage 8's first-principles `beh2ActiveFockCore` and
`beh2ActiveERI`, proves all 20 symmetry-forbidden active-space projections vanish
identically from `selH`/`selG` alone, and identifies the real 36-determinant BCH
residual with `CCBeH2ContinuousBranch.beh2ContinuousCCSD` and `beh2Poly6`.

Part 2 generalizes `CCN2ActiveBridge` directly to arbitrary real active integrals
`N2ActiveIntegralsR`, constructs the exact linear-in-integrals decomposition over
the 6 diagonal one-body energies and 45 symmetry-allowed D₂ₕ active ERIs (with the
constant and quadratic parts depending solely on the 15 spatial `<kl||cd>` ERIs),
and proves the exact shifted quadratic Taylor expansion around any center `t₀`. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace W4_CoupledCluster.CCRealSlaterCondonBridge

open Matrix CCIntervalNorm CCBeH2N2TensorCert

/-! ## Part 1: Real-Valued 36-Determinant BeH₂ Slater–Condon Bridge -/

section BeH2

abbrev BeH2Orb := CCBeH2ActiveBridge.Orb
abbrev BeH2Det := CCBeH2ActiveBridge.Det

/-- Real-valued frozen-core BeH₂ active-space integrals in hartree, matching
`CCBeH2ActiveBridge.BeH2ActiveIntegrals` verbatim over `ℝ`. -/
structure BeH2ActiveIntegralsR where
  h : Fin 4 → Fin 4 → ℝ
  g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  symH : ∀ p q, h p q = h q p
  symG : ∀ p q r s, g p q r s = g q p r s ∧ g p q r s = g r s p q
  selH : ∀ p q,
    CCBeH2ActiveBridge.character p ≠ CCBeH2ActiveBridge.character q → h p q = 0
  selG : ∀ p q r s,
    CCBeH2ActiveBridge.character p ^^^ CCBeH2ActiveBridge.character q ≠
      CCBeH2ActiveBridge.character r ^^^ CCBeH2ActiveBridge.character s →
    g p q r s = 0

noncomputable section

/-- Convert Stage 7's quantized integer BeH₂ integral table (units of 10⁻¹² hartree)
into real-valued active integrals in hartree. -/
def ofIntegerBeH2 (I : CCBeH2ActiveBridge.BeH2ActiveIntegrals) : BeH2ActiveIntegralsR where
  h p q := CCBeH2ActiveBridge.hartree (I.h p q)
  g p q r s := CCBeH2ActiveBridge.hartree (I.g p q r s)
  symH p q := by rw [I.symH p q]
  symG p q r s := ⟨by rw [(I.symG p q r s).1], by rw [(I.symG p q r s).2]⟩
  selH p q hne := by simp [CCBeH2ActiveBridge.hartree, I.selH p q hne]
  selG p q r s hne := by simp [CCBeH2ActiveBridge.hartree, I.selG p q r s hne]

/-! ### Symmetry of Stage 8 First-Principles BeH₂ Active Integrals -/

private theorem beh2_sort4_symm :
    ∀ i j k l : CCBeH2Integrals.AO,
      CCBeH2Integrals.Sym.sort4 i j k l = CCBeH2Integrals.Sym.sort4 j i k l ∧
      CCBeH2Integrals.Sym.sort4 i j k l = CCBeH2Integrals.Sym.sort4 k l i j := by
  decide +kernel

theorem beh2SAOCoreH_symm (z : ℝ) (i j : CCBeH2Integrals.AO) :
    CCBeH2Integrals.beh2SAOCoreH z i j = CCBeH2Integrals.beh2SAOCoreH z j i := by
  have hc : CCBeH2Integrals.Sym.core i j = CCBeH2Integrals.Sym.core j i := by
    rw [CCBeH2Integrals.Sym.core, CCBeH2Integrals.Sym.core, min_comm i j, max_comm i j]
    split <;> rename_i hij
    · simp only [hij.symm, ↓reduceIte]
    · simp only [Ne.symm hij, ↓reduceIte]
  simp only [CCBeH2Integrals.beh2SAOCoreH, hc]

theorem beh2SAOERI_symm (z : ℝ) (i j k l : CCBeH2Integrals.AO) :
    CCBeH2Integrals.beh2SAOERI z i j k l = CCBeH2Integrals.beh2SAOERI z j i k l ∧
    CCBeH2Integrals.beh2SAOERI z i j k l = CCBeH2Integrals.beh2SAOERI z k l i j := by
  obtain ⟨h1, h2⟩ := beh2_sort4_symm i j k l
  exact ⟨by simp only [CCBeH2Integrals.beh2SAOERI, h1],
         by simp only [CCBeH2Integrals.beh2SAOERI, h2]⟩

private theorem beh2_eriMO_symm (z : ℝ) (M : CCBeH2Integrals.Mat)
    (p q r s : CCBeH2Integrals.AO) :
    CCBeH2RHFBranch.eriMO z M p q r s = CCBeH2RHFBranch.eriMO z M q p r s ∧
    CCBeH2RHFBranch.eriMO z M p q r s = CCBeH2RHFBranch.eriMO z M r s p q := by
  have expand (a b c d : CCBeH2Integrals.AO) :
      CCBeH2RHFBranch.eriMO z M a b c d =
        ∑ i, ∑ j, ∑ k, ∑ l,
          M i a * M j b * M k c * M l d * CCBeH2Integrals.beh2SAOERI z i j k l := by
    unfold CCBeH2RHFBranch.eriMO
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  constructor
  · rw [expand, expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(beh2SAOERI_symm z i j k l).1]
    ring
  · rw [expand, expand]
    have swap13 :
        (∑ i, ∑ j, ∑ k, ∑ l,
          M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l) =
        ∑ k, ∑ l, ∑ i, ∑ j,
          M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l := by
      calc
        (∑ i, ∑ j, ∑ k, ∑ l,
            M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l)
            = ∑ i, ∑ k, ∑ j, ∑ l,
                M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l,
              M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l :=
            Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j,
              M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j,
              M i p * M j q * M k r * M l s * CCBeH2Integrals.beh2SAOERI z i j k l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [swap13]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(beh2SAOERI_symm z i j k l).2]
    ring

theorem beh2ActiveERI_symm (hMixed : CCBeH2Integrals.Bank.MixedChecks) (z : ℝ)
    (p q r s : Fin 4) :
    CCBeH2RHFBranch.beh2ActiveERI hMixed z p q r s =
      CCBeH2RHFBranch.beh2ActiveERI hMixed z q p r s ∧
    CCBeH2RHFBranch.beh2ActiveERI hMixed z p q r s =
      CCBeH2RHFBranch.beh2ActiveERI hMixed z r s p q :=
  beh2_eriMO_symm z (CCBeH2RHFBranch.beh2RHFOrbitals hMixed z) _ _ _ _

theorem beh2ActiveFockCore_symm (hMixed : CCBeH2Integrals.Bank.MixedChecks) (z : ℝ)
    (p q : Fin 4) :
    CCBeH2RHFBranch.beh2ActiveFockCore hMixed z p q =
      CCBeH2RHFBranch.beh2ActiveFockCore hMixed z q p := by
  unfold CCBeH2RHFBranch.beh2ActiveFockCore CCBeH2RHFBranch.frozenCore
  set M := CCBeH2RHFBranch.beh2RHFOrbitals hMixed z
  set a := CCBeH2RHFBranch.active p
  set b := CCBeH2RHFBranch.active q
  have h1 : (Mᵀ * CCBeH2Integrals.beh2SAOCoreH z * M) a b =
      (Mᵀ * CCBeH2Integrals.beh2SAOCoreH z * M) b a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [beh2SAOCoreH_symm z i j]
    ring
  have h2 : CCBeH2RHFBranch.eriMO z M a b 0 0 = CCBeH2RHFBranch.eriMO z M b a 0 0 :=
    (beh2_eriMO_symm z M a b 0 0).1
  have h3 : CCBeH2RHFBranch.eriMO z M a 0 0 b = CCBeH2RHFBranch.eriMO z M b 0 0 a := by
    calc
      CCBeH2RHFBranch.eriMO z M a 0 0 b
          = CCBeH2RHFBranch.eriMO z M 0 b a 0 := (beh2_eriMO_symm z M a 0 0 b).2
      _ = CCBeH2RHFBranch.eriMO z M b 0 a 0 := (beh2_eriMO_symm z M 0 b a 0).1
      _ = CCBeH2RHFBranch.eriMO z M a 0 b 0 := (beh2_eriMO_symm z M b 0 a 0).2
      _ = CCBeH2RHFBranch.eriMO z M 0 a b 0 := (beh2_eriMO_symm z M a 0 b 0).1
      _ = CCBeH2RHFBranch.eriMO z M b 0 0 a := (beh2_eriMO_symm z M 0 a b 0).2
  rw [h1, h2, h3]

/-- First-principles real-valued BeH₂ active-space integrals instantiated from Stage 8's
continuous STO-3G RHF branch for any geometry parameter `z : ℝ`. -/
def beh2ActiveIntegralsR (z : ℝ) : BeH2ActiveIntegralsR where
  h := CCBeH2RHFBranch.beh2ActiveFockCore CCBeH2AllERIs.beh2_mixed_checks z
  g := CCBeH2RHFBranch.beh2ActiveERI CCBeH2AllERIs.beh2_mixed_checks z
  symH := beh2ActiveFockCore_symm CCBeH2AllERIs.beh2_mixed_checks z
  symG := beh2ActiveERI_symm CCBeH2AllERIs.beh2_mixed_checks z
  selH := CCBeH2RHFBranch.beh2ActiveFockCore_selection CCBeH2AllERIs.beh2_mixed_checks z
  selG := CCBeH2RHFBranch.beh2ActiveERI_selection CCBeH2AllERIs.beh2_mixed_checks z

/-! ### Real-Valued Slater–Condon Matrix Elements and 36-Determinant BCH CCSD -/

def beh2DirectR (I : BeH2ActiveIntegralsR) (p q r s : ℕ) : ℝ :=
  if p % 2 = r % 2 ∧ q % 2 = s % 2 then
    I.g (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb r)
      (CCBeH2ActiveBridge.orb q) (CCBeH2ActiveBridge.orb s)
  else 0

def beh2AntiR (I : BeH2ActiveIntegralsR) (p q r s : ℕ) : ℝ :=
  beh2DirectR I p q r s - beh2DirectR I p q s r

def beh2TotalR (l : BeH2Det) (f : ℕ → ℝ) : ℝ :=
  (l.map f).sum

/-- Unguarded real-valued Slater–Condon matrix element between two determinants in the
BeH₂ active space. Vanishing across distinct C₂ᵥ symmetry blocks is proved below directly
from `I.selH` and `I.selG`. -/
def beh2EntryR (I : BeH2ActiveIntegralsR) (a b : BeH2Det) : ℝ :=
  match CCBeH2ActiveBridge.diff a b, CCBeH2ActiveBridge.diff b a with
  | [], [] => beh2TotalR a fun p => I.h (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb p) +
      beh2TotalR (a.filter (p < ·)) fun q => beh2AntiR I p q p q
  | [p], [q] => (CCBeH2ActiveBridge.phase a b : ℝ) *
      ((if p % 2 = q % 2 then I.h (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb q) else 0) +
        beh2TotalR (a.filter (· ∈ b)) fun k => beh2AntiR I p k q k)
  | [p, q], [r, s] => (CCBeH2ActiveBridge.phase a b : ℝ) * beh2AntiR I p q r s
  | _, _ => 0

private theorem beh2_rep_filter_split (l : BeH2Det) (P : ℕ → Bool) :
    CCBeH2ActiveBridge.rep l =
      CCBeH2ActiveBridge.rep (l.filter P) ^^^
        CCBeH2ActiveBridge.rep (l.filter fun x => !P x) := by
  induction l with
  | nil => simp [CCBeH2ActiveBridge.rep]
  | cons x xs ih =>
    cases hpx : P x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      change _ ^^^ CCBeH2ActiveBridge.rep xs =
        CCBeH2ActiveBridge.rep (xs.filter P) ^^^
          (_ ^^^ CCBeH2ActiveBridge.rep (xs.filter fun x => !P x))
      rw [ih, Nat.xor_left_comm]
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      change _ ^^^ CCBeH2ActiveBridge.rep xs =
        (_ ^^^ CCBeH2ActiveBridge.rep (xs.filter P)) ^^^
          CCBeH2ActiveBridge.rep (xs.filter fun x => !P x)
      rw [ih, Nat.xor_assoc]

private theorem beh2_rep_perm {l₁ l₂ : BeH2Det} (h : l₁.Perm l₂) :
    CCBeH2ActiveBridge.rep l₁ = CCBeH2ActiveBridge.rep l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [CCBeH2ActiveBridge.rep, List.foldr_cons]
    exact congrArg (CCBeH2ActiveBridge.character (CCBeH2ActiveBridge.orb x) ^^^ ·) ih
  | swap x y l =>
    simp only [CCBeH2ActiveBridge.rep, List.foldr_cons]
    exact Nat.xor_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem beh2_rep_diff_ne {a b : BeH2Det} (ha : a.Nodup) (hb : b.Nodup)
    (hrep : CCBeH2ActiveBridge.rep a ≠ CCBeH2ActiveBridge.rep b) :
    CCBeH2ActiveBridge.rep (CCBeH2ActiveBridge.diff a b) ≠
      CCBeH2ActiveBridge.rep (CCBeH2ActiveBridge.diff b a) := by
  have hperm : (a.filter (· ∈ b)).Perm (b.filter (· ∈ a)) := by
    rw [List.perm_ext_iff_of_nodup (ha.filter _) (hb.filter _)]
    intro x
    simp [and_comm]
  have ha' := beh2_rep_filter_split a (fun x => decide (x ∉ b))
  have hb' := beh2_rep_filter_split b (fun x => decide (x ∉ a))
  have hna : (a.filter fun x => !decide (x ∉ b)) = a.filter (· ∈ b) := by
    congr 1; funext x; by_cases hx : x ∈ b <;> simp [hx]
  have hnb : (b.filter fun x => !decide (x ∉ a)) = b.filter (· ∈ a) := by
    congr 1; funext x; by_cases hx : x ∈ a <;> simp [hx]
  rw [hna] at ha'
  rw [hnb] at hb'
  intro heq
  apply hrep
  rw [ha', hb']
  change CCBeH2ActiveBridge.rep (CCBeH2ActiveBridge.diff a b) ^^^ _ =
    CCBeH2ActiveBridge.rep (CCBeH2ActiveBridge.diff b a) ^^^ _
  rw [heq, beh2_rep_perm hperm]

private theorem xor_ne_zero_of_ne {x y : ℕ} (h : x ≠ y) : x ^^^ y ≠ 0 := by
  intro hz
  apply h
  have h1 := congrArg (· ^^^ y) hz
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
  exact h1

private theorem xor_cancel_ne {x y z : ℕ} (h : x ≠ y) : x ^^^ z ≠ z ^^^ y := by
  intro heq
  apply h
  have h1 := congrArg (· ^^^ z) heq
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      Nat.xor_comm z y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
  exact h1

private theorem xor_swap_ne {a b c d : ℕ} (h : a ^^^ b ≠ c ^^^ d) :
    a ^^^ c ≠ b ^^^ d := by
  intro heq
  apply h
  have h1 := congrArg (· ^^^ (b ^^^ c)) heq
  have hl : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
    rw [Nat.xor_comm b c, Nat.xor_assoc, ← Nat.xor_assoc c c b, Nat.xor_self, Nat.zero_xor]
  have hr : (b ^^^ d) ^^^ (b ^^^ c) = c ^^^ d := by
    calc
      (b ^^^ d) ^^^ (b ^^^ c) = (b ^^^ b) ^^^ (d ^^^ c) := by
        rw [Nat.xor_assoc, Nat.xor_left_comm d b c, ← Nat.xor_assoc]
      _ = c ^^^ d := by rw [Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
  rw [hl, hr] at h1
  exact h1

/-- Vanishing of the unguarded real-valued BeH₂ Slater–Condon matrix element across
distinct C₂ᵥ symmetry blocks, derived solely from `I.selH` and `I.selG`. -/
theorem beh2EntryR_eq_zero_of_rep_ne (I : BeH2ActiveIntegralsR)
    {a b : BeH2Det} (ha : a.Nodup) (hb : b.Nodup)
    (hrep : CCBeH2ActiveBridge.rep a ≠ CCBeH2ActiveBridge.rep b) :
    beh2EntryR I a b = 0 := by
  have hdiff := beh2_rep_diff_ne ha hb hrep
  unfold beh2EntryR
  cases hda : CCBeH2ActiveBridge.diff a b with
  | nil =>
    cases hdb : CCBeH2ActiveBridge.diff b a with
    | nil =>
      rw [hda, hdb] at hdiff
      exact absurd rfl hdiff
    | cons _ _ => rfl
  | cons p ps =>
    cases ps with
    | nil =>
      cases hdb : CCBeH2ActiveBridge.diff b a with
      | nil => rfl
      | cons q qs =>
        cases qs with
        | nil =>
          rw [hda, hdb] at hdiff
          simp only [CCBeH2ActiveBridge.rep, List.foldr_cons, List.foldr_nil, Nat.xor_zero] at hdiff
          have hh : I.h (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb q) = 0 :=
            I.selH _ _ hdiff
          have ha0 (k : ℕ) : beh2AntiR I p k q k = 0 := by
            unfold beh2AntiR beh2DirectR
            have hg1 : I.g (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb q)
                (CCBeH2ActiveBridge.orb k) (CCBeH2ActiveBridge.orb k) = 0 := by
              apply I.selG
              rw [Nat.xor_self]
              exact xor_ne_zero_of_ne hdiff
            have hg2 : I.g (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb k)
                (CCBeH2ActiveBridge.orb k) (CCBeH2ActiveBridge.orb q) = 0 := by
              apply I.selG
              exact xor_cancel_ne hdiff
            simp [hg1, hg2]
          have htot : beh2TotalR (a.filter (· ∈ b)) (fun k => beh2AntiR I p k q k) = 0 := by
            unfold beh2TotalR
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
            exact ha0 k
          simp [hh, htot]
        | cons _ _ => rfl
    | cons q qs =>
      cases qs with
      | nil =>
        cases hdb : CCBeH2ActiveBridge.diff b a with
        | nil => rfl
        | cons r rs =>
          cases rs with
          | nil => rfl
          | cons s ss =>
            cases ss with
            | nil =>
              rw [hda, hdb] at hdiff
              simp only [CCBeH2ActiveBridge.rep, List.foldr_cons, List.foldr_nil,
                Nat.xor_zero] at hdiff
              have ha0 : beh2AntiR I p q r s = 0 := by
                unfold beh2AntiR beh2DirectR
                have hg1 : I.g (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb r)
                    (CCBeH2ActiveBridge.orb q) (CCBeH2ActiveBridge.orb s) = 0 :=
                  I.selG _ _ _ _ (xor_swap_ne hdiff)
                have hg2 : I.g (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb s)
                    (CCBeH2ActiveBridge.orb q) (CCBeH2ActiveBridge.orb r) = 0 :=
                  I.selG _ _ _ _ (xor_swap_ne (by rwa [Nat.xor_comm (CCBeH2ActiveBridge.character
                    (CCBeH2ActiveBridge.orb s))]))
                simp [hg1, hg2]
              simp [ha0]
            | cons _ _ => rfl
      | cons _ _ => rfl

private theorem beh2_totalR_hartree (l : BeH2Det) (f : ℕ → ℤ) :
    beh2TotalR l (fun x => CCBeH2ActiveBridge.hartree (f x)) =
      CCBeH2ActiveBridge.hartree (CCBeH2ActiveBridge.total l f) := by
  induction l with
  | nil => simp [beh2TotalR, CCBeH2ActiveBridge.total, CCBeH2ActiveBridge.hartree]
  | cons x xs ih =>
    simp only [beh2TotalR, CCBeH2ActiveBridge.total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, CCBeH2ActiveBridge.hartree, CCBeH2ActiveBridge.hartree, CCBeH2ActiveBridge.hartree]
    push_cast
    ring

private theorem beh2_antiR_ofInteger (I : CCBeH2ActiveBridge.BeH2ActiveIntegrals)
    (p q r s : ℕ) :
    beh2AntiR (ofIntegerBeH2 I) p q r s =
      CCBeH2ActiveBridge.hartree (CCBeH2ActiveBridge.anti I p q r s) := by
  unfold beh2AntiR beh2DirectR ofIntegerBeH2 CCBeH2ActiveBridge.anti
    CCBeH2ActiveBridge.direct CCBeH2ActiveBridge.hartree
  split_ifs <;> simp <;> ring

theorem beh2EntryR_ofInteger (I : CCBeH2ActiveBridge.BeH2ActiveIntegrals)
    {a b : BeH2Det} (ha : a.Nodup) (hb : b.Nodup) :
    beh2EntryR (ofIntegerBeH2 I) a b = CCBeH2ActiveBridge.hop I a b := by
  by_cases hrep : CCBeH2ActiveBridge.rep a = CCBeH2ActiveBridge.rep b
  · unfold beh2EntryR CCBeH2ActiveBridge.hop CCBeH2ActiveBridge.entry
    simp only [hrep, ↓reduceIte]
    cases CCBeH2ActiveBridge.diff a b with
    | nil =>
      cases CCBeH2ActiveBridge.diff b a with
      | nil =>
        have hf (p : ℕ) :
            (ofIntegerBeH2 I).h (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb p) +
              beh2TotalR (a.filter (p < ·)) (fun q => beh2AntiR (ofIntegerBeH2 I) p q p q) =
            CCBeH2ActiveBridge.hartree (I.h (CCBeH2ActiveBridge.orb p) (CCBeH2ActiveBridge.orb p) +
              CCBeH2ActiveBridge.total (a.filter (p < ·))
                (fun q => CCBeH2ActiveBridge.anti I p q p q)) := by
          simp only [beh2_antiR_ofInteger, beh2_totalR_hartree]
          simp only [ofIntegerBeH2, CCBeH2ActiveBridge.hartree]
          push_cast
          ring
        simp only [hf, beh2_totalR_hartree]
      | cons _ _ => simp [CCBeH2ActiveBridge.hartree]
    | cons p ps =>
      cases ps with
      | nil =>
        cases CCBeH2ActiveBridge.diff b a with
        | nil => simp [CCBeH2ActiveBridge.hartree]
        | cons q qs =>
          cases qs with
          | nil =>
            simp only [beh2_antiR_ofInteger, beh2_totalR_hartree]
            simp only [ofIntegerBeH2, CCBeH2ActiveBridge.hartree]
            split_ifs <;> push_cast <;> ring
          | cons _ _ => simp [CCBeH2ActiveBridge.hartree]
      | cons q qs =>
        cases qs with
        | nil =>
          cases CCBeH2ActiveBridge.diff b a with
          | nil => simp [CCBeH2ActiveBridge.hartree]
          | cons r rs =>
            cases rs with
            | nil => simp [CCBeH2ActiveBridge.hartree]
            | cons s ss =>
              cases ss with
              | nil =>
                simp only [beh2_antiR_ofInteger, CCBeH2ActiveBridge.hartree]
                push_cast
                ring
              | cons _ _ => simp [CCBeH2ActiveBridge.hartree]
        | cons _ _ => simp [CCBeH2ActiveBridge.hartree]
  · rw [beh2EntryR_eq_zero_of_rep_ne (ofIntegerBeH2 I) ha hb hrep]
    simp [CCBeH2ActiveBridge.hop, CCBeH2ActiveBridge.entry, CCBeH2ActiveBridge.hartree, hrep]

/-- Full 26-component (6 symmetry-allowed + 20 symmetry-forbidden) singles-and-doubles
projection of `exp(-T) H exp(T)` on the 36-determinant BeH₂ active space over `ℝ`. -/
def beh2FullCCSD_R (I : BeH2ActiveIntegralsR)
    (t : CCBeH2ActiveBridge.AllAmp) : CCBeH2ActiveBridge.AllAmp :=
  let proj := CCBeH2ActiveBridge.applyExp true t fun a =>
    CCBeH2ActiveBridge.applyExp false t (beh2EntryR I a) CCBeH2ActiveBridge.ref
  (WithLp.toLp 2 fun i => proj (CCBeH2ActiveBridge.sd i),
   fun i => proj (CCBeH2ActiveBridge.other i))

/-- The 6 symmetry-allowed singles-and-doubles BCH CCSD projections over `ℝ`. -/
def beh2CCSD_R (I : BeH2ActiveIntegralsR) (t : E 6) : E 6 :=
  (beh2FullCCSD_R I (CCBeH2ActiveBridge.lift t)).1

/-- The 20 symmetry-forbidden singles-and-doubles BCH CCSD projections over `ℝ`. -/
def beh2CCSD_R_forbidden (I : BeH2ActiveIntegralsR) (t : E 6) : Fin 20 → ℝ :=
  (beh2FullCCSD_R I (CCBeH2ActiveBridge.lift t)).2

/-- Real-valued CI expansion `⟨a | H exp(T) | ref⟩` for symmetry-adapted amplitudes `t : E 6`. -/
def beh2CIR (I : BeH2ActiveIntegralsR) (t : E 6) (a : BeH2Det) : ℝ :=
  beh2EntryR I a CCBeH2ActiveBridge.ref +
    (∑ j, beh2EntryR I a (CCBeH2ActiveBridge.sd j) * t j) +
    beh2EntryR I a (CCBeH2ActiveBridge.sd 2) * t 0 * t 1 +
    beh2EntryR I a CCBeH2ActiveBridge.ta * t 0 * t 5 +
    beh2EntryR I a CCBeH2ActiveBridge.tb * t 1 * t 5 +
    beh2EntryR I a CCBeH2ActiveBridge.topDet * (t 2 * t 5 + t 3 * t 4 + t 0 * t 1 * t 5)

/-- Explicit 6-component BCH CCSD polynomial from `beh2CIR` (real counterpart of `beh2Poly6`). -/
def beh2Poly6R (I : BeH2ActiveIntegralsR) (t : E 6) : E 6 := WithLp.toLp 2 fun i =>
  beh2CIR I t (CCBeH2ActiveBridge.sd i) - t i * beh2CIR I t CCBeH2ActiveBridge.ref +
    if i = 2 then
      t 0 * t 1 * beh2CIR I t CCBeH2ActiveBridge.ref -
        t 0 * beh2CIR I t (CCBeH2ActiveBridge.sd 1) -
        t 1 * beh2CIR I t (CCBeH2ActiveBridge.sd 0)
    else 0

private theorem beh2_apply_lift (bra : Bool) (t : E 6) (ψ : BeH2Det → ℝ) (d : BeH2Det) :
    CCBeH2ActiveBridge.applyExp bra (CCBeH2ActiveBridge.lift t) ψ d =
      CCBeH2ActiveBridge.value t ψ (CCBeH2ActiveBridge.paths bra CCBeH2ActiveBridge.sd d) := by
  classical
  simp [CCBeH2ActiveBridge.applyExp, CCBeH2ActiveBridge.lift, CCBeH2ActiveBridge.expand,
    CCBeH2ActiveBridge.value, CCBeH2ActiveBridge.paths]

private theorem beh2_ket_paths :
    CCBeH2ActiveBridge.paths false CCBeH2ActiveBridge.sd CCBeH2ActiveBridge.ref =
      [⟨CCBeH2ActiveBridge.ref, 1, []⟩, ⟨CCBeH2ActiveBridge.sd 0, 1, [0]⟩,
       ⟨CCBeH2ActiveBridge.sd 1, 1, [1]⟩, ⟨CCBeH2ActiveBridge.sd 2, 1, [1, 0]⟩,
       ⟨CCBeH2ActiveBridge.sd 2, 1, [2]⟩, ⟨CCBeH2ActiveBridge.sd 3, 1, [3]⟩,
       ⟨CCBeH2ActiveBridge.sd 4, 1, [4]⟩, ⟨CCBeH2ActiveBridge.topDet, 1, [4, 3]⟩,
       ⟨CCBeH2ActiveBridge.sd 5, 1, [5]⟩, ⟨CCBeH2ActiveBridge.ta, 1, [5, 0]⟩,
       ⟨CCBeH2ActiveBridge.tb, 1, [5, 1]⟩, ⟨CCBeH2ActiveBridge.topDet, 1, [5, 1, 0]⟩,
       ⟨CCBeH2ActiveBridge.topDet, 1, [5, 2]⟩] := by
  decide +kernel

private theorem beh2_bra_paths : ∀ i : Fin 6,
    CCBeH2ActiveBridge.paths true CCBeH2ActiveBridge.sd (CCBeH2ActiveBridge.sd i) =
      if i = 2 then
        [⟨CCBeH2ActiveBridge.sd i, 1, []⟩, ⟨CCBeH2ActiveBridge.sd 1, -1, [0]⟩,
         ⟨CCBeH2ActiveBridge.sd 0, -1, [1]⟩, ⟨CCBeH2ActiveBridge.ref, 1, [1, 0]⟩,
         ⟨CCBeH2ActiveBridge.ref, -1, [i]⟩]
      else [⟨CCBeH2ActiveBridge.sd i, 1, []⟩, ⟨CCBeH2ActiveBridge.ref, -1, [i]⟩] := by
  decide +kernel

private theorem beh2_ket_action (I : BeH2ActiveIntegralsR) (t : E 6) (a : BeH2Det) :
    CCBeH2ActiveBridge.applyExp false (CCBeH2ActiveBridge.lift t)
      (beh2EntryR I a) CCBeH2ActiveBridge.ref = beh2CIR I t a := by
  rw [beh2_apply_lift, beh2_ket_paths]
  simp [CCBeH2ActiveBridge.value, beh2CIR, Fin.sum_univ_succ]
  ring

private theorem beh2_other_bra_paths_valid :
    ∀ i : Fin 20, ∀ p ∈ CCBeH2ActiveBridge.paths true CCBeH2ActiveBridge.sd
      (CCBeH2ActiveBridge.other i),
      p.d.Nodup ∧ CCBeH2ActiveBridge.rep p.d ≠ 0 := by
  decide +kernel

private theorem beh2_ket_dets_nodup :
    CCBeH2ActiveBridge.ref.Nodup ∧
    (∀ j : Fin 6, (CCBeH2ActiveBridge.sd j).Nodup) ∧
    CCBeH2ActiveBridge.ta.Nodup ∧
    CCBeH2ActiveBridge.tb.Nodup ∧
    CCBeH2ActiveBridge.topDet.Nodup := by
  decide +kernel

private theorem beh2_cir_forbidden_zero (I : BeH2ActiveIntegralsR) (t : E 6)
    {a : BeH2Det} (ha : a.Nodup) (hrep : CCBeH2ActiveBridge.rep a ≠ 0) :
    beh2CIR I t a = 0 := by
  have hz {b : BeH2Det} (hb : b.Nodup) (hbr : CCBeH2ActiveBridge.rep b = 0) :
      beh2EntryR I a b = 0 :=
    beh2EntryR_eq_zero_of_rep_ne I ha hb (by rw [hbr]; exact hrep)
  obtain ⟨href, hsd, hta, htb, htop⟩ := beh2_ket_dets_nodup
  have hs (j : Fin 6) : beh2EntryR I a (CCBeH2ActiveBridge.sd j) = 0 :=
    hz (hsd j) (CCBeH2ActiveBridge.determinant_basis.2.2.2.1 j).1
  simp [beh2CIR, hs, hz href (by decide), hz hta (by decide),
    hz htb (by decide), hz htop (by decide)]

/-- All 20 symmetry-forbidden active-space singles and doubles projections vanish identically
for any real-valued BeH₂ active integral table satisfying `selH` and `selG`. -/
theorem beh2CCSD_R_forbidden_zero (I : BeH2ActiveIntegralsR) (t : E 6) (i : Fin 20) :
    beh2CCSD_R_forbidden I t i = 0 := by
  unfold beh2CCSD_R_forbidden beh2FullCCSD_R
  simp only [beh2_ket_action]
  simp only [beh2_apply_lift]
  change CCBeH2ActiveBridge.value t (beh2CIR I t)
    (CCBeH2ActiveBridge.paths true CCBeH2ActiveBridge.sd (CCBeH2ActiveBridge.other i)) = 0
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hnd, hrep⟩ := beh2_other_bra_paths_valid i p hp
  rw [beh2_cir_forbidden_zero I t hnd hrep, mul_zero]

theorem beh2CCSD_R_eq_poly6R (I : BeH2ActiveIntegralsR) (t : E 6) :
    beh2CCSD_R I t = beh2Poly6R I t := by
  ext i
  unfold beh2CCSD_R beh2FullCCSD_R
  simp only [beh2_ket_action]
  simp only [beh2_apply_lift]
  change CCBeH2ActiveBridge.value t (beh2CIR I t)
    (CCBeH2ActiveBridge.paths true CCBeH2ActiveBridge.sd (CCBeH2ActiveBridge.sd i)) = _
  rw [beh2_bra_paths]
  by_cases hi : i = 2 <;> simp [beh2Poly6R, hi, CCBeH2ActiveBridge.value] <;> ring

theorem beh2FullCCSD_R_symmetry_closure (I : BeH2ActiveIntegralsR) (t : E 6) :
    beh2FullCCSD_R I (CCBeH2ActiveBridge.lift t) =
      CCBeH2ActiveBridge.lift (beh2CCSD_R I t) := by
  apply Prod.ext
  · rfl
  · funext i
    exact beh2CCSD_R_forbidden_zero I t i

/-! ### Exact Agreement Between 36-Determinant `beh2CCSD_R` and `realPoly` -/

private theorem beh2_swapFirst (I : BeH2ActiveIntegralsR) (p q r s : Fin 4) :
    I.g p q r s = I.g q p r s := (I.symG p q r s).1

private theorem beh2_swapPairs (I : BeH2ActiveIntegralsR) (p q r s : Fin 4) :
    I.g p q r s = I.g r s p q := (I.symG p q r s).2

private theorem beh2_swapLast (I : BeH2ActiveIntegralsR) (p q r s : Fin 4) :
    I.g p q r s = I.g p q s r := by
  rw [beh2_swapPairs, beh2_swapFirst I r, beh2_swapPairs]

section BeH2Elems
variable (I : BeH2ActiveIntegralsR)

private theorem bElem00 : beh2EntryR I CCBeH2ActiveBridge.ref CCBeH2ActiveBridge.ref =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 1 1 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + 0))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + 0)) + ((I.h 1 1 + 0) + 0)))) := rfl
private theorem bElem01 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 0) =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 1 1 - 0) + 0)))) := rfl
private theorem bElem02 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 1) =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + 0)))) := rfl
private theorem bElem03 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 2) =
    ((1 : ℤ) : ℝ) * (I.g 0 2 0 2 - 0) := rfl
private theorem bElem04 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 3) =
    ((1 : ℤ) : ℝ) * (I.g 0 3 0 3 - 0) := rfl
private theorem bElem05 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 4) =
    ((1 : ℤ) : ℝ) * (I.g 1 2 1 2 - 0) := rfl
private theorem bElem06 : beh2EntryR I CCBeH2ActiveBridge.ref (CCBeH2ActiveBridge.sd 5) =
    ((1 : ℤ) : ℝ) * (I.g 1 3 1 3 - 0) := rfl
private theorem bElem07 : beh2EntryR I CCBeH2ActiveBridge.ref CCBeH2ActiveBridge.ta = 0 := rfl
private theorem bElem08 : beh2EntryR I CCBeH2ActiveBridge.ref CCBeH2ActiveBridge.tb = 0 := rfl
private theorem bElem09 : beh2EntryR I CCBeH2ActiveBridge.ref CCBeH2ActiveBridge.topDet = 0 := rfl
private theorem bElem10 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.h 2 0 + ((I.g 2 0 0 0 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 1 1 - 0) + 0)))) := rfl
private theorem bElem11 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 0) =
    ((I.h 0 0 + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0))) + ((I.h 1 1 + ((I.g 1 1 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem bElem12 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 1) =
    ((-1 : ℤ) : ℝ) * (0 - I.g 0 2 2 0) := rfl
private theorem bElem13 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 2) =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 2 2 - 0) + 0)))) := rfl
private theorem bElem14 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 3) =
    ((-1 : ℤ) : ℝ) * (0 - I.g 0 3 2 3) := rfl
private theorem bElem15 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 4) =
    ((-1 : ℤ) : ℝ) * (I.g 1 0 1 2 - 0) := rfl
private theorem bElem16 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) (CCBeH2ActiveBridge.sd 5) = 0 := rfl
private theorem bElem17 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) CCBeH2ActiveBridge.ta =
    ((1 : ℤ) : ℝ) * (I.g 1 3 1 3 - 0) := rfl
private theorem bElem18 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) CCBeH2ActiveBridge.tb = 0 := rfl
private theorem bElem19 : beh2EntryR I (CCBeH2ActiveBridge.sd 0) CCBeH2ActiveBridge.topDet = 0 := rfl
private theorem bElem20 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.h 2 0 + ((I.g 2 0 0 0 - 0) + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + 0)))) := rfl
private theorem bElem21 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 0) =
    ((-1 : ℤ) : ℝ) * (0 - I.g 0 2 2 0) := rfl
private theorem bElem22 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 1) =
    ((I.h 0 0 + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - 0) + 0))) + ((I.h 1 1 + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem bElem23 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 2) =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 2 2 - 0) + 0)))) := rfl
private theorem bElem24 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 3) =
    ((1 : ℤ) : ℝ) * (I.g 0 3 2 3 - 0) := rfl
private theorem bElem25 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 4) =
    ((1 : ℤ) : ℝ) * (0 - I.g 1 2 1 0) := rfl
private theorem bElem26 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) (CCBeH2ActiveBridge.sd 5) = 0 := rfl
private theorem bElem27 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) CCBeH2ActiveBridge.ta = 0 := rfl
private theorem bElem28 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) CCBeH2ActiveBridge.tb =
    ((1 : ℤ) : ℝ) * (I.g 1 3 1 3 - 0) := rfl
private theorem bElem29 : beh2EntryR I (CCBeH2ActiveBridge.sd 1) CCBeH2ActiveBridge.topDet = 0 := rfl
private theorem bElem30 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.g 2 0 2 0 - 0) := rfl
private theorem bElem31 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 0) =
    ((1 : ℤ) : ℝ) * (I.h 2 0 + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 2 2 - 0) + 0)))) := rfl
private theorem bElem32 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 1) =
    ((1 : ℤ) : ℝ) * (I.h 2 0 + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 2 2 - 0) + 0)))) := rfl
private theorem bElem33 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 2) =
    ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + ((I.g 1 1 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 2 2 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0))) + ((I.h 2 2 + ((I.g 2 2 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem bElem34 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 3) =
    ((1 : ℤ) : ℝ) * (I.g 2 3 2 3 - 0) := rfl
private theorem bElem35 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 4) =
    ((1 : ℤ) : ℝ) * (I.g 1 0 1 0 - 0) := rfl
private theorem bElem36 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) (CCBeH2ActiveBridge.sd 5) = 0 := rfl
private theorem bElem37 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) CCBeH2ActiveBridge.ta = 0 := rfl
private theorem bElem38 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) CCBeH2ActiveBridge.tb = 0 := rfl
private theorem bElem39 : beh2EntryR I (CCBeH2ActiveBridge.sd 2) CCBeH2ActiveBridge.topDet =
    ((1 : ℤ) : ℝ) * (I.g 1 3 1 3 - 0) := rfl
private theorem bElem40 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.g 3 0 3 0 - 0) := rfl
private theorem bElem41 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 0) =
    ((-1 : ℤ) : ℝ) * (0 - I.g 3 2 3 0) := rfl
private theorem bElem42 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 1) =
    ((1 : ℤ) : ℝ) * (I.g 3 0 3 2 - 0) := rfl
private theorem bElem43 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 2) =
    ((1 : ℤ) : ℝ) * (I.g 3 2 3 2 - 0) := rfl
private theorem bElem44 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 3) =
    ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 3 3 - I.g 1 3 3 1) + ((I.g 1 1 3 3 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 3 3 - 0) + ((I.g 1 1 3 3 - I.g 1 3 3 1) + 0))) + ((I.h 3 3 + ((I.g 3 3 3 3 - 0) + 0)) + ((I.h 3 3 + 0) + 0)))) := rfl
private theorem bElem45 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 4) = 0 := rfl
private theorem bElem46 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) (CCBeH2ActiveBridge.sd 5) =
    ((1 : ℤ) : ℝ) * (I.g 1 0 1 0 - 0) := rfl
private theorem bElem47 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) CCBeH2ActiveBridge.ta =
    ((-1 : ℤ) : ℝ) * (0 - I.g 1 2 1 0) := rfl
private theorem bElem48 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) CCBeH2ActiveBridge.tb =
    ((1 : ℤ) : ℝ) * (I.g 1 0 1 2 - 0) := rfl
private theorem bElem49 : beh2EntryR I (CCBeH2ActiveBridge.sd 3) CCBeH2ActiveBridge.topDet =
    ((1 : ℤ) : ℝ) * (I.g 1 2 1 2 - 0) := rfl
private theorem bElem50 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.g 2 1 2 1 - 0) := rfl
private theorem bElem51 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 0) =
    ((-1 : ℤ) : ℝ) * (I.g 0 1 2 1 - 0) := rfl
private theorem bElem52 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 1) =
    ((1 : ℤ) : ℝ) * (0 - I.g 0 1 2 1) := rfl
private theorem bElem53 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 2) =
    ((1 : ℤ) : ℝ) * (I.g 0 1 0 1 - 0) := rfl
private theorem bElem54 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 3) = 0 := rfl
private theorem bElem55 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 4) =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 2 2 - I.g 0 2 2 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 2 2 - 0) + ((I.g 0 0 2 2 - I.g 0 2 2 0) + 0))) + ((I.h 2 2 + ((I.g 2 2 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem bElem56 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) (CCBeH2ActiveBridge.sd 5) =
    ((1 : ℤ) : ℝ) * (I.g 2 3 2 3 - 0) := rfl
private theorem bElem57 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) CCBeH2ActiveBridge.ta =
    ((-1 : ℤ) : ℝ) * (I.g 0 3 2 3 - 0) := rfl
private theorem bElem58 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) CCBeH2ActiveBridge.tb =
    ((1 : ℤ) : ℝ) * (0 - I.g 0 3 2 3) := rfl
private theorem bElem59 : beh2EntryR I (CCBeH2ActiveBridge.sd 4) CCBeH2ActiveBridge.topDet =
    ((1 : ℤ) : ℝ) * (I.g 0 3 0 3 - 0) := rfl
private theorem bElem60 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) CCBeH2ActiveBridge.ref =
    ((1 : ℤ) : ℝ) * (I.g 3 1 3 1 - 0) := rfl
private theorem bElem61 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 0) = 0 := rfl
private theorem bElem62 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 1) = 0 := rfl
private theorem bElem63 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 2) = 0 := rfl
private theorem bElem64 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 3) =
    ((1 : ℤ) : ℝ) * (I.g 0 1 0 1 - 0) := rfl
private theorem bElem65 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 4) =
    ((1 : ℤ) : ℝ) * (I.g 3 2 3 2 - 0) := rfl
private theorem bElem66 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) (CCBeH2ActiveBridge.sd 5) =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 3 3 - I.g 0 3 3 0) + ((I.g 0 0 3 3 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 3 3 - 0) + ((I.g 0 0 3 3 - I.g 0 3 3 0) + 0))) + ((I.h 3 3 + ((I.g 3 3 3 3 - 0) + 0)) + ((I.h 3 3 + 0) + 0)))) := rfl
private theorem bElem67 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) CCBeH2ActiveBridge.ta =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 3 3 - I.g 0 3 3 2) + ((I.g 0 2 3 3 - 0) + 0)))) := rfl
private theorem bElem68 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) CCBeH2ActiveBridge.tb =
    ((1 : ℤ) : ℝ) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 3 3 - 0) + ((I.g 0 2 3 3 - I.g 0 3 3 2) + 0)))) := rfl
private theorem bElem69 : beh2EntryR I (CCBeH2ActiveBridge.sd 5) CCBeH2ActiveBridge.topDet =
    ((1 : ℤ) : ℝ) * (I.g 0 2 0 2 - 0) := rfl

private theorem bRow0 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 0 =
    (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) - ((a.h 0 0) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2)) * t 0 + (a.g 0 2 0 2) * t 1 + ((a.h 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 2 + (a.g 0 3 2 3) * t 3 - (a.g 0 1 1 2) * t 4 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 0 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 - (a.g 0 2 0 2) * t 0 * t 2 - (a.g 0 3 0 3) * t 0 * t 3 - (a.g 1 2 1 2) * t 0 * t 4 - (a.g 0 2 0 2) * t 0 * t 0 * t 1 := rfl
private theorem bRow1 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 1 =
    (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 0 2) * t 0 - ((a.h 0 0) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2)) * t 1 + ((a.h 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 2 + (a.g 0 3 2 3) * t 3 - (a.g 0 1 1 2) * t 4 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 1 - (a.g 0 2 0 2) * t 1 * t 2 - (a.g 0 3 0 3) * t 1 * t 3 - (a.g 1 2 1 2) * t 1 * t 4 - (a.g 0 2 0 2) * t 0 * t 1 * t 1 := rfl
private theorem bRow2 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 2 =
    (a.g 0 2 0 2) - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 1 - ((a.h 0 0) + (a.h 0 0) - (a.h 2 2) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 1 0 1) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2) + (a.g 1 2 1 2) - (a.g 2 2 2 2)) * t 2 + (a.g 2 3 2 3) * t 3 + (a.g 0 1 0 1) * t 4 - (a.g 0 2 0 2) * t 0 * t 0 + ((a.g 0 0 0 0) - (a.g 0 0 2 2) - (a.g 0 0 2 2) + (a.g 2 2 2 2)) * t 0 * t 1 - ((a.h 0 2) + (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 0 * t 2 - (a.g 0 3 2 3) * t 0 * t 3 + (a.g 0 1 1 2) * t 0 * t 4 - (a.g 0 2 0 2) * t 1 * t 1 - ((a.h 0 2) + (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 1 * t 2 - (a.g 0 3 2 3) * t 1 * t 3 + (a.g 0 1 1 2) * t 1 * t 4 - (a.g 0 2 0 2) * t 2 * t 2 - (a.g 0 3 0 3) * t 2 * t 3 - (a.g 1 2 1 2) * t 2 * t 4 + (a.g 1 3 1 3) * t 3 * t 4 + ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 0 * t 1 + ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 * t 1 + (a.g 0 3 0 3) * t 0 * t 1 * t 3 + (a.g 1 2 1 2) * t 0 * t 1 * t 4 + (a.g 0 2 0 2) * t 0 * t 0 * t 1 * t 1 := rfl
private theorem bRow3 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 3 =
    (a.g 0 3 0 3) + (a.g 0 3 2 3) * t 0 + (a.g 0 3 2 3) * t 1 + (a.g 2 3 2 3) * t 2 - ((a.h 0 0) + (a.h 0 0) - (a.h 3 3) - (a.h 3 3) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 1 0 1) - (a.g 0 1 0 1) - (a.g 1 1 3 3) - (a.g 1 1 3 3) - (a.g 1 1 3 3) - (a.g 1 1 3 3) + (a.g 1 3 1 3) + (a.g 1 3 1 3) - (a.g 3 3 3 3)) * t 3 + (a.g 0 1 0 1) * t 5 + (a.g 2 3 2 3) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 3 + (a.g 0 1 1 2) * t 0 * t 5 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 3 + (a.g 0 1 1 2) * t 1 * t 5 - (a.g 0 2 0 2) * t 2 * t 3 + (a.g 1 2 1 2) * t 2 * t 5 - (a.g 0 3 0 3) * t 3 * t 3 - (a.g 1 3 1 3) * t 3 * t 5 - (a.g 0 2 0 2) * t 0 * t 1 * t 3 + (a.g 1 2 1 2) * t 0 * t 1 * t 5 := rfl
private theorem bRow4 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 4 =
    (a.g 1 2 1 2) - (a.g 0 1 1 2) * t 0 - (a.g 0 1 1 2) * t 1 + (a.g 0 1 0 1) * t 2 - ((a.h 1 1) + (a.h 1 1) - (a.h 2 2) - (a.h 2 2) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 0 1 0 1) + (a.g 0 2 0 2) + (a.g 0 2 0 2) + (a.g 1 1 1 1) - (a.g 2 2 2 2)) * t 4 + (a.g 2 3 2 3) * t 5 + (a.g 0 1 0 1) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 4 - (a.g 0 3 2 3) * t 0 * t 5 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 4 - (a.g 0 3 2 3) * t 1 * t 5 - (a.g 0 2 0 2) * t 2 * t 4 + (a.g 0 3 0 3) * t 2 * t 5 - (a.g 1 2 1 2) * t 4 * t 4 - (a.g 1 3 1 3) * t 4 * t 5 - (a.g 0 2 0 2) * t 0 * t 1 * t 4 + (a.g 0 3 0 3) * t 0 * t 1 * t 5 := rfl
private theorem bRow5 (a : CCBeH2ContinuousBranch.RealIntegrals) (t : E 6) :
    CCBeH2ContinuousBranch.realPoly a t 5 =
    (a.g 1 3 1 3) + (a.g 0 1 0 1) * t 3 + (a.g 2 3 2 3) * t 4 - ((a.h 1 1) + (a.h 1 1) - (a.h 3 3) - (a.h 3 3) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 1 0 1) - (a.g 0 1 0 1) + (a.g 0 3 0 3) + (a.g 0 3 0 3) + (a.g 1 1 1 1) - (a.g 3 3 3 3)) * t 5 + ((a.g 0 1 1 2) - (a.g 0 2 1 1) - (a.g 0 2 1 1) + (a.g 0 2 3 3) + (a.g 0 2 3 3) - (a.g 0 3 2 3)) * t 0 * t 5 + ((a.g 0 1 1 2) - (a.g 0 2 1 1) - (a.g 0 2 1 1) + (a.g 0 2 3 3) + (a.g 0 2 3 3) - (a.g 0 3 2 3)) * t 1 * t 5 + (a.g 0 2 0 2) * t 3 * t 4 - (a.g 0 3 0 3) * t 3 * t 5 - (a.g 1 2 1 2) * t 4 * t 5 - (a.g 1 3 1 3) * t 5 * t 5 := rfl

end BeH2Elems

/-- Exact identification of the real-valued 36-determinant BCH CCSD residual with
Stage 8's explicit polynomial `CCBeH2ContinuousBranch.realPoly`. -/
theorem beh2CCSD_R_eq_realPoly (I : BeH2ActiveIntegralsR) (t : E 6) :
    beh2CCSD_R I t = CCBeH2ContinuousBranch.realPoly ⟨I.h, I.g⟩ t := by
  rw [beh2CCSD_R_eq_poly6R]
  ext j
  fin_cases j <;>
    simp [beh2Poly6R, beh2CIR, bRow0, bRow1, bRow2, bRow3, bRow4, bRow5, Fin.sum_univ_six,
      bElem00, bElem01, bElem02, bElem03, bElem04, bElem05, bElem06, bElem07, bElem08, bElem09,
      bElem10, bElem11, bElem12, bElem13, bElem14, bElem15, bElem16, bElem17, bElem18, bElem19,
      bElem20, bElem21, bElem22, bElem23, bElem24, bElem25, bElem26, bElem27, bElem28, bElem29,
      bElem30, bElem31, bElem32, bElem33, bElem34, bElem35, bElem36, bElem37, bElem38, bElem39,
      bElem40, bElem41, bElem42, bElem43, bElem44, bElem45, bElem46, bElem47, bElem48, bElem49,
      bElem50, bElem51, bElem52, bElem53, bElem54, bElem55, bElem56, bElem57, bElem58, bElem59,
      bElem60, bElem61, bElem62, bElem63, bElem64, bElem65, bElem66, bElem67, bElem68, bElem69,
      I.symH, beh2_swapFirst, beh2_swapLast, beh2_swapPairs] <;> ring

/-- Unconditional identification of the real-valued 36-determinant BCH CCSD residual at
Stage 8's first-principles active integrals with `beh2ContinuousCCSD` for every `z : ℝ`. -/
theorem beh2CCSD_R_eq_beh2ContinuousCCSD (z : ℝ) (t : E 6) :
    beh2CCSD_R (beh2ActiveIntegralsR z) t = CCBeH2ContinuousBranch.beh2ContinuousCCSD z t :=
  beh2CCSD_R_eq_realPoly (beh2ActiveIntegralsR z) t

/-- Exact agreement with Stage 7's integer-quantized BeH₂ bridge `beh2Poly6`. -/
theorem beh2CCSD_R_ofInteger (I : CCBeH2ActiveBridge.BeH2ActiveIntegrals) (t : E 6) :
    beh2CCSD_R (ofIntegerBeH2 I) t = CCBeH2ActiveBridge.beh2Poly6 I t := by
  rw [beh2CCSD_R_eq_realPoly]
  exact CCBeH2ContinuousBranch.beh2ContinuousCCSD_eq_bridge I t

/-- Exact agreement of all 26 singles-and-doubles projections (6 symmetry-allowed +
20 symmetry-forbidden) with Stage 7's `CCBeH2ActiveBridge.beh2CCSD`. -/
theorem beh2FullCCSD_R_ofInteger (I : CCBeH2ActiveBridge.BeH2ActiveIntegrals) (t : E 6) :
    beh2FullCCSD_R (ofIntegerBeH2 I) (CCBeH2ActiveBridge.lift t) =
      CCBeH2ActiveBridge.beh2CCSD I (CCBeH2ActiveBridge.lift t) := by
  rw [beh2FullCCSD_R_symmetry_closure, beh2CCSD_R_ofInteger,
      CCBeH2ActiveBridge.beh2_symmetry_closure]

/-- Every root of Stage 8's continuous 6-amplitude BeH₂ CCSD system automatically solves
the full 26-equation (36-determinant) real-integral BCH CCSD equations. -/
theorem beh2FullCCSD_R_continuous_zero {z : ℝ} {t : E 6}
    (ht : CCBeH2ContinuousBranch.beh2ContinuousCCSD z t = 0) :
    beh2FullCCSD_R (beh2ActiveIntegralsR z) (CCBeH2ActiveBridge.lift t) = 0 := by
  rw [beh2FullCCSD_R_symmetry_closure, beh2CCSD_R_eq_beh2ContinuousCCSD, ht]
  rfl

end
end BeH2

/-! ## Part 2: Real-Valued 103-Determinant N₂ Slater–Condon Bridge -/

section N2

abbrev N2Orb := CCN2ActiveBridge.Orb
abbrev N2Ix := CCN2ActiveBridge.Ix
abbrev N2Det := CCN2ActiveBridge.Det

/-- Real-valued frozen-core N₂ active-space integrals in hartree, matching
`CCN2ActiveBridge.N2ActiveIntegrals` verbatim over `ℝ` (`character = ![6,7,0,2,3,5]`). -/
structure N2ActiveIntegralsR where
  h : Fin 6 → ℝ
  g : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ
  symG : ∀ p q r s, g p q r s = g q p r s ∧ g p q r s = g r s p q
  selG : ∀ p q r s,
    CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q ≠
      CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s →
    g p q r s = 0

/-- Convert Stage 7's quantized integer N₂ integral table (units of 10⁻¹² hartree)
into real-valued active integrals in hartree. -/
noncomputable def ofIntegerN2 (I : CCN2ActiveBridge.N2ActiveIntegrals) : N2ActiveIntegralsR where
  h p := (I.h p : ℝ) / (1000000000000 : ℝ)
  g p q r s := (I.g p q r s : ℝ) / (1000000000000 : ℝ)
  symG p q r s := ⟨by rw [(I.symG p q r s).1], by rw [(I.symG p q r s).2]⟩
  selG p q r s hne := by simp [I.selG p q r s hne]

/-! ### Canonical 45 D₂ₕ Active ERIs and 15 Spatial `<kl||cd>` Quadratic ERIs -/

def n2Pair (p q : Fin 6) : ℕ := 6 * min p.val q.val + max p.val q.val

def n2Canon4 (p q r s : Fin 6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  let a := n2Pair p q
  let b := n2Pair r s
  if a ≤ b then (min p q, max p q, min r s, max r s)
  else (min r s, max r s, min p q, max p q)

/-- All 45 canonical symmetry-allowed D₂ₕ active ERIs in sorted chemists' index order. -/
def n2ERIKey : Fin 45 → Fin 6 × Fin 6 × Fin 6 × Fin 6 := ![
  (0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 2, 2), (0, 0, 3, 3), (0, 0, 4, 4), (0, 0, 5, 5),
  (0, 1, 0, 1), (0, 1, 3, 4), (0, 2, 0, 2), (0, 2, 4, 5), (0, 3, 0, 3), (0, 3, 1, 4),
  (0, 4, 0, 4), (0, 4, 1, 3), (0, 4, 2, 5), (0, 5, 0, 5), (0, 5, 2, 4), (1, 1, 1, 1),
  (1, 1, 2, 2), (1, 1, 3, 3), (1, 1, 4, 4), (1, 1, 5, 5), (1, 2, 1, 2), (1, 2, 3, 5),
  (1, 3, 1, 3), (1, 3, 2, 5), (1, 4, 1, 4), (1, 5, 1, 5), (1, 5, 2, 3), (2, 2, 2, 2),
  (2, 2, 3, 3), (2, 2, 4, 4), (2, 2, 5, 5), (2, 3, 2, 3), (2, 4, 2, 4), (2, 5, 2, 5),
  (3, 3, 3, 3), (3, 3, 4, 4), (3, 3, 5, 5), (3, 4, 3, 4), (3, 5, 3, 5), (4, 4, 4, 4),
  (4, 4, 5, 5), (4, 5, 4, 5), (5, 5, 5, 5)]

/-- The 15 canonical spatial `<kl||cd>` (occ-virt | occ-virt) active ERIs entering the
constant vector and quadratic operator of N₂ CCD. -/
def n2QuadERIKey : Fin 15 → Fin 6 × Fin 6 × Fin 6 × Fin 6 := ![
  (0, 3, 0, 3), (0, 3, 1, 4), (0, 4, 0, 4), (0, 4, 1, 3), (0, 4, 2, 5),
  (0, 5, 0, 5), (0, 5, 2, 4), (1, 3, 1, 3), (1, 3, 2, 5), (1, 4, 1, 4),
  (1, 5, 1, 5), (1, 5, 2, 3), (2, 3, 2, 3), (2, 4, 2, 4), (2, 5, 2, 5)]

/-- Injection of the 15 quadratic ERIs into the 45 canonical D₂ₕ active ERIs. -/
def n2QuadERIIndex : Fin 15 → Fin 45 := ![
  10, 11, 12, 13, 14, 15, 16, 24, 25, 26, 27, 28, 33, 34, 35]

private theorem n2QuadERIIndex_eq :
    ∀ r : Fin 15, n2ERIKey (n2QuadERIIndex r) = n2QuadERIKey r := by
  decide +kernel

private theorem n2QuadERIIndex_inj : Function.Injective n2QuadERIIndex := by
  intro a b
  exact (show ∀ x y : Fin 15, n2QuadERIIndex x = n2QuadERIIndex y → x = y by decide +kernel) a b

private theorem n2ERIKey_inj : Function.Injective n2ERIKey := by
  intro a b
  exact (show ∀ x y : Fin 45, n2ERIKey x = n2ERIKey y → x = y by decide +kernel) a b

private theorem n2Canon4_symm :
    ∀ p q r s : Fin 6,
      n2Canon4 p q r s = n2Canon4 q p r s ∧ n2Canon4 p q r s = n2Canon4 r s p q := by
  decide +kernel

private def n2ERIKeyIndex (p q r s : Fin 6) : Option (Fin 45) :=
  let a := n2Pair p q
  let b := n2Pair r s
  match 36 * min a b + max a b with
  | 0 => some ⟨0, by decide⟩
  | 7 => some ⟨1, by decide⟩
  | 14 => some ⟨2, by decide⟩
  | 21 => some ⟨3, by decide⟩
  | 28 => some ⟨4, by decide⟩
  | 35 => some ⟨5, by decide⟩
  | 37 => some ⟨6, by decide⟩
  | 58 => some ⟨7, by decide⟩
  | 74 => some ⟨8, by decide⟩
  | 101 => some ⟨9, by decide⟩
  | 111 => some ⟨10, by decide⟩
  | 118 => some ⟨11, by decide⟩
  | 148 => some ⟨12, by decide⟩
  | 153 => some ⟨13, by decide⟩
  | 161 => some ⟨14, by decide⟩
  | 185 => some ⟨15, by decide⟩
  | 196 => some ⟨16, by decide⟩
  | 259 => some ⟨17, by decide⟩
  | 266 => some ⟨18, by decide⟩
  | 273 => some ⟨19, by decide⟩
  | 280 => some ⟨20, by decide⟩
  | 287 => some ⟨21, by decide⟩
  | 296 => some ⟨22, by decide⟩
  | 311 => some ⟨23, by decide⟩
  | 333 => some ⟨24, by decide⟩
  | 341 => some ⟨25, by decide⟩
  | 370 => some ⟨26, by decide⟩
  | 407 => some ⟨27, by decide⟩
  | 411 => some ⟨28, by decide⟩
  | 518 => some ⟨29, by decide⟩
  | 525 => some ⟨30, by decide⟩
  | 532 => some ⟨31, by decide⟩
  | 539 => some ⟨32, by decide⟩
  | 555 => some ⟨33, by decide⟩
  | 592 => some ⟨34, by decide⟩
  | 629 => some ⟨35, by decide⟩
  | 777 => some ⟨36, by decide⟩
  | 784 => some ⟨37, by decide⟩
  | 791 => some ⟨38, by decide⟩
  | 814 => some ⟨39, by decide⟩
  | 851 => some ⟨40, by decide⟩
  | 1036 => some ⟨41, by decide⟩
  | 1043 => some ⟨42, by decide⟩
  | 1073 => some ⟨43, by decide⟩
  | 1295 => some ⟨44, by decide⟩
  | _ => none

private def n2ERIKeyIndexOk (p q r s : Fin 6) : Bool :=
  let hall := decide (CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
    CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s)
  match n2ERIKeyIndex p q r s with
  | some k => hall && decide (n2Canon4 p q r s = n2ERIKey k)
  | none => !hall

private theorem n2ERIKeyIndex_spec : ∀ p q r s : Fin 6, n2ERIKeyIndexOk p q r s = true := by
  decide +kernel

private theorem n2ERIKey_allowed :
    ∀ k : Fin 45,
      let c := n2ERIKey k
      CCN2ActiveBridge.character c.1 ^^^ CCN2ActiveBridge.character c.2.1 =
        CCN2ActiveBridge.character c.2.2.1 ^^^ CCN2ActiveBridge.character c.2.2.2 := by
  decide +kernel

private theorem n2Canon4_char :
    ∀ p q r s : Fin 6,
      let c := n2Canon4 p q r s
      (CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
        CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s) ↔
      (CCN2ActiveBridge.character c.1 ^^^ CCN2ActiveBridge.character c.2.1 =
        CCN2ActiveBridge.character c.2.2.1 ^^^ CCN2ActiveBridge.character c.2.2.2) := by
  decide +kernel

private theorem n2Canon4_allowed_iff (p q r s : Fin 6) :
    (CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
      CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s) ↔
    ∃ k : Fin 45, n2Canon4 p q r s = n2ERIKey k := by
  constructor
  · intro hall
    have h := n2ERIKeyIndex_spec p q r s
    unfold n2ERIKeyIndexOk at h
    cases hi : n2ERIKeyIndex p q r s with
    | none => simp [hi, hall] at h
    | some k =>
      simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, h.2⟩
  · rintro ⟨k, hk⟩
    have hc := (n2Canon4_char p q r s).mpr
    rw [hk] at hc
    exact hc (n2ERIKey_allowed k)

/-- Integer unit basis tables for the 6 diagonal one-body energies `h`. -/
def n2BasisH_Z (m : Fin 6) : CCN2ActiveBridge.N2ActiveIntegrals where
  h p := if p = m then 1 else 0
  g _ _ _ _ := 0
  symG _ _ _ _ := ⟨rfl, rfl⟩
  selG _ _ _ _ _ := rfl

/-- Integer unit basis tables for the 45 symmetry-allowed D₂ₕ active ERIs `g`. -/
def n2BasisG_Z (k : Fin 45) : CCN2ActiveBridge.N2ActiveIntegrals where
  h _ := 0
  g p q r s := if n2Canon4 p q r s = n2ERIKey k then 1 else 0
  symG p q r s := by
    obtain ⟨h1, h2⟩ := n2Canon4_symm p q r s
    exact ⟨by simp [h1], by simp [h2]⟩
  selG p q r s hne := by
    have hnot : n2Canon4 p q r s ≠ n2ERIKey k := by
      intro heq
      exact hne ((n2Canon4_allowed_iff p q r s).mpr ⟨k, heq⟩)
    simp [hnot]

/-- Integer unit basis tables for the 15 spatial `<kl||cd>` quadratic ERIs. -/
def n2BasisQuadG_Z (r : Fin 15) : CCN2ActiveBridge.N2ActiveIntegrals :=
  n2BasisG_Z (n2QuadERIIndex r)

/-- Combined 51-element integer basis (`6` diagonal `h` + `45` D₂ₕ ERIs). -/
def n2Basis_Z : Fin 51 → CCN2ActiveBridge.N2ActiveIntegrals :=
  Fin.append n2BasisH_Z n2BasisG_Z

/-- Integer basis vectors for `n2ConstVec` (indexed by the 15 `<kl||cd>` ERIs). -/
def n2ConstBasis (r : Fin 15) (i : N2Ix) : ℤ :=
  CCN2ActiveBridge.src (n2BasisQuadG_Z r) i 0

/-- Integer basis matrices for the `h`-part of `n2LinMat` (6 diagonal energies). -/
def n2LinBasisH (m : Fin 6) : ZMat 51 51 :=
  CCN2ActiveBridge.lin (n2BasisH_Z m)

/-- Integer basis matrices for the `g`-part of `n2LinMat` (45 D₂ₕ active ERIs). -/
def n2LinBasisG (k : Fin 45) : ZMat 51 51 :=
  CCN2ActiveBridge.lin (n2BasisG_Z k)

/-- Combined 51 integer basis matrices for `n2LinMat`. -/
def n2LinBasis (α : Fin 51) : ZMat 51 51 :=
  CCN2ActiveBridge.lin (n2Basis_Z α)

/-- Integer basis coefficients for the symmetric quadratic operator (15 `<kl||cd>` ERIs). -/
def n2QuadBasis (r : Fin 15) (i j k : N2Ix) : ℤ :=
  CCN2ActiveBridge.coeff (n2BasisQuadG_Z r) i j k

/-- Integer basis tensor matrices `51 × 51²` for the quadratic operator (15 `<kl||cd>` ERIs). -/
def n2QuadTensorBasis (r : Fin 15) : ZMat 51 (51 ^ 2) :=
  CCN2ActiveBridge.d2 (n2BasisQuadG_Z r)

private theorem n2_step_symm : ∀ j k : N2Ix,
    CCN2ActiveBridge.step j k = CCN2ActiveBridge.step k j := by
  decide +kernel

theorem n2QuadBasis_symm (r : Fin 15) (i j k : N2Ix) :
    n2QuadBasis r i j k = n2QuadBasis r i k j := by
  unfold n2QuadBasis CCN2ActiveBridge.coeff
  rw [n2_step_symm j k]
  ring

private def isOccVirtQuad (p q r s : Fin 6) : Bool :=
  ((p.val < 3 && 3 ≤ q.val) || (3 ≤ p.val && q.val < 3)) &&
  ((r.val < 3 && 3 ≤ s.val) || (3 ≤ r.val && s.val < 3))

private theorem isOccVirtQuad_canon :
    ∀ p q r s : Fin 6,
      let c := n2Canon4 p q r s
      isOccVirtQuad p q r s = isOccVirtQuad c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  decide +kernel

private theorem isOccVirtQuad_key_iff :
    ∀ k : Fin 45,
      isOccVirtQuad (n2ERIKey k).1 (n2ERIKey k).2.1 (n2ERIKey k).2.2.1 (n2ERIKey k).2.2.2 = true ↔
      ∃ r : Fin 15, n2QuadERIIndex r = k := by
  decide +kernel

private def sdRefOccVirtOk (i : N2Ix) : Bool :=
  match CCN2ActiveBridge.diff (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref,
        CCN2ActiveBridge.diff CCN2ActiveBridge.ref (CCN2ActiveBridge.sd i) with
  | [p, q], [r, s] =>
      isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb r)
        (CCN2ActiveBridge.orb q) (CCN2ActiveBridge.orb s) &&
      isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb s)
        (CCN2ActiveBridge.orb q) (CCN2ActiveBridge.orb r)
  | _, _ => false

private theorem n2_sd_ref_occVirt : ∀ i : N2Ix, sdRefOccVirtOk i = true := by
  decide +kernel

private def sdQuadOccVirtOk (i q : N2Ix) : Bool :=
  match CCN2ActiveBridge.diff (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.quad q),
        CCN2ActiveBridge.diff (CCN2ActiveBridge.quad q) (CCN2ActiveBridge.sd i) with
  | [p, p'], [r, s] =>
      isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb r)
        (CCN2ActiveBridge.orb p') (CCN2ActiveBridge.orb s) &&
      isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb s)
        (CCN2ActiveBridge.orb p') (CCN2ActiveBridge.orb r)
  | [], [] => false
  | [_], [_] => false
  | _, _ => true

private theorem n2_sd_quad_occVirt : ∀ i q : N2Ix, sdQuadOccVirtOk i q = true := by
  decide +kernel

private theorem n2_anti_zero_of_occVirt (J : CCN2ActiveBridge.N2ActiveIntegrals)
    (hJ : ∀ p q r s, isOccVirtQuad p q r s = true → J.g p q r s = 0)
    {p q r s : ℕ}
    (h1 : isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb r)
      (CCN2ActiveBridge.orb q) (CCN2ActiveBridge.orb s) = true)
    (h2 : isOccVirtQuad (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb s)
      (CCN2ActiveBridge.orb q) (CCN2ActiveBridge.orb r) = true) :
    CCN2ActiveBridge.anti J p q r s = 0 := by
  unfold CCN2ActiveBridge.anti CCN2ActiveBridge.direct
  rw [hJ _ _ _ _ h1, hJ _ _ _ _ h2]
  simp

private theorem n2_entry_sd_ref_zero (J : CCN2ActiveBridge.N2ActiveIntegrals)
    (hJ : ∀ p q r s, isOccVirtQuad p q r s = true → J.g p q r s = 0) (i : N2Ix) :
    CCN2ActiveBridge.entry J (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref = 0 := by
  have hshape := n2_sd_ref_occVirt i
  unfold sdRefOccVirtOk at hshape
  unfold CCN2ActiveBridge.entry
  split_ifs
  · cases h1 : CCN2ActiveBridge.diff (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref with
    | nil => simp [h1] at hshape
    | cons p ps =>
      cases ps with
      | nil => simp [h1] at hshape
      | cons q qs =>
        cases qs with
        | nil =>
          cases h2 : CCN2ActiveBridge.diff CCN2ActiveBridge.ref (CCN2ActiveBridge.sd i) with
          | nil => simp [h1, h2] at hshape
          | cons r rs =>
            cases rs with
            | nil => simp [h1, h2] at hshape
            | cons s ss =>
              cases ss with
              | nil =>
                simp only [h1, h2, Bool.and_eq_true] at hshape
                dsimp only
                rw [n2_anti_zero_of_occVirt J hJ hshape.1 hshape.2, mul_zero]
              | cons _ _ => simp [h1, h2] at hshape
        | cons _ _ => simp [h1] at hshape
  · rfl

private theorem n2_entry_sd_quad_zero (J : CCN2ActiveBridge.N2ActiveIntegrals)
    (hJ : ∀ p q r s, isOccVirtQuad p q r s = true → J.g p q r s = 0) (i q : N2Ix) :
    CCN2ActiveBridge.entry J (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.quad q) = 0 := by
  have hshape := n2_sd_quad_occVirt i q
  unfold sdQuadOccVirtOk at hshape
  unfold CCN2ActiveBridge.entry
  split_ifs
  · cases h1 : CCN2ActiveBridge.diff (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.quad q) with
    | nil =>
      cases h2 : CCN2ActiveBridge.diff (CCN2ActiveBridge.quad q) (CCN2ActiveBridge.sd i) with
      | nil => simp [h1, h2] at hshape
      | cons _ _ => rfl
    | cons p ps =>
      cases ps with
      | nil =>
        cases h2 : CCN2ActiveBridge.diff (CCN2ActiveBridge.quad q) (CCN2ActiveBridge.sd i) with
        | nil => rfl
        | cons r rs =>
          cases rs with
          | nil => simp [h1, h2] at hshape
          | cons _ _ => rfl
      | cons p' ps' =>
        cases ps' with
        | nil =>
          cases h2 : CCN2ActiveBridge.diff (CCN2ActiveBridge.quad q) (CCN2ActiveBridge.sd i) with
          | nil => rfl
          | cons r rs =>
            cases rs with
            | nil => rfl
            | cons s ss =>
              cases ss with
              | nil =>
                simp only [h1, h2, Bool.and_eq_true] at hshape
                dsimp only
                rw [n2_anti_zero_of_occVirt J hJ hshape.1 hshape.2, mul_zero]
              | cons _ _ => rfl
        | cons _ _ => rfl
  · rfl

private theorem n2BasisG_nonQuad_occVirt_zero {k : Fin 45}
    (hk : ∀ r : Fin 15, n2QuadERIIndex r ≠ k) (p q r s : Fin 6)
    (hov : isOccVirtQuad p q r s = true) :
    (n2BasisG_Z k).g p q r s = 0 := by
  have hne : n2Canon4 p q r s ≠ n2ERIKey k := by
    intro heq
    have h1 := isOccVirtQuad_canon p q r s
    rw [heq, hov] at h1
    obtain ⟨idx, hidx⟩ := (isOccVirtQuad_key_iff k).mp h1.symm
    exact hk idx hidx
  simp [n2BasisG_Z, hne]

noncomputable section

/-! ### Real-Valued N₂ Slater–Condon Operator and Explicit Quadratic Decomposition -/

def n2ERIVal (I : N2ActiveIntegralsR) (k : Fin 45) : ℝ :=
  let c := n2ERIKey k
  I.g c.1 c.2.1 c.2.2.1 c.2.2.2

def n2QuadERIVal (I : N2ActiveIntegralsR) (r : Fin 15) : ℝ :=
  let c := n2QuadERIKey r
  I.g c.1 c.2.1 c.2.2.1 c.2.2.2

def n2ParamVec (I : N2ActiveIntegralsR) : Fin 51 → ℝ :=
  Fin.append I.h (n2ERIVal I)

theorem n2QuadERIVal_eq_n2ERIVal (I : N2ActiveIntegralsR) (r : Fin 15) :
    n2QuadERIVal I r = n2ERIVal I (n2QuadERIIndex r) := by
  simp only [n2QuadERIVal, n2ERIVal, n2QuadERIIndex_eq]

def n2DirectR (I : N2ActiveIntegralsR) (p q r s : ℕ) : ℝ :=
  if p % 2 = r % 2 ∧ q % 2 = s % 2 then
    I.g (CCN2ActiveBridge.orb p) (CCN2ActiveBridge.orb r)
      (CCN2ActiveBridge.orb q) (CCN2ActiveBridge.orb s)
  else 0

def n2AntiR (I : N2ActiveIntegralsR) (p q r s : ℕ) : ℝ :=
  n2DirectR I p q r s - n2DirectR I p q s r

def n2TotalR (l : N2Det) (f : ℕ → ℝ) : ℝ :=
  (l.map f).sum

/-- Exact real-valued Slater–Condon matrix element in sorted determinant order
(verbatim real counterpart of `CCN2ActiveBridge.entry`). -/
def n2EntryR (I : N2ActiveIntegralsR) (a b : N2Det) : ℝ :=
  if CCN2ActiveBridge.rep a = CCN2ActiveBridge.rep b then
    match CCN2ActiveBridge.diff a b, CCN2ActiveBridge.diff b a with
    | [], [] => n2TotalR a fun p => I.h (CCN2ActiveBridge.orb p) +
        n2TotalR (a.filter (p < ·)) fun q => n2AntiR I p q p q
    | [p], [q] => (CCN2ActiveBridge.sign a b : ℝ) *
        n2TotalR (a.filter (· ∈ b)) fun k => n2AntiR I p k q k
    | [p, q], [r, s] => (CCN2ActiveBridge.sign a b : ℝ) * n2AntiR I p q r s
    | _, _ => 0
  else 0

/-- Ordered real ket contribution `⟨Dᵢ | H τⱼ τₖ | ref⟩` in hartree. -/
def n2KetR (I : N2ActiveIntegralsR) (i j k : N2Ix) : ℝ :=
  match CCN2ActiveBridge.act j k with
  | none => 0
  | some (s, q) =>
      (s : ℝ) * (CCN2ActiveBridge.phase i : ℝ) * n2EntryR I (CCN2ActiveBridge.sd i) q

/-- Exact real-valued 103-determinant spin-orbital CCD residual over `ℝ`
(matching `CCN2ActiveBridge.n2CCD` verbatim). -/
def n2CCD_R (I : N2ActiveIntegralsR) (t : E 51) : E 51 := WithLp.toLp 2 fun i =>
  (CCN2ActiveBridge.phase i : ℝ) * n2EntryR I (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref +
    (∑ j, (CCN2ActiveBridge.phase i : ℝ) * (CCN2ActiveBridge.phase j : ℝ) *
      n2EntryR I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.sd j) * t j) +
    (2 : ℝ)⁻¹ * (∑ j, ∑ k, n2KetR I i j k * (t j * t k)) -
    t i * (n2EntryR I CCN2ActiveBridge.ref CCN2ActiveBridge.ref +
      ∑ j, (CCN2ActiveBridge.phase j : ℝ) *
        n2EntryR I CCN2ActiveBridge.ref (CCN2ActiveBridge.sd j) * t j)

/-! ### Linearity of `n2EntryR` in `(I.h, n2ERIVal I)` -/

private theorem n2_g_swapFirst (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g q p r s := (I.symG p q r s).1

private theorem n2_g_swapPairs (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g r s p q := (I.symG p q r s).2

private theorem n2_g_swapLast (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = I.g p q s r := by
  rw [n2_g_swapPairs, n2_g_swapFirst I r, n2_g_swapPairs]

private theorem n2_g_eq_canon (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    let c := n2Canon4 p q r s
    I.g p q r s = I.g c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have h1 (a b c d : Fin 6) : I.g a b c d = I.g (min a b) (max a b) c d := by
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, n2_g_swapFirst I a b]
  have h2 (a b c d : Fin 6) : I.g a b c d = I.g a b (min c d) (max c d) := by
    rcases le_total c d with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, n2_g_swapLast I a b c d]
  dsimp only [n2Canon4]
  split_ifs
  · rw [h1 p q r s, h2]
  · rw [n2_g_swapPairs I p q r s, h1 r s p q, h2]

theorem n2Integrals_h_eq_sum (I : N2ActiveIntegralsR) (p : Fin 6) :
    I.h p = ∑ m : Fin 6, I.h m * ((n2BasisH_Z m).h p : ℝ) := by
  simp [n2BasisH_Z]

theorem n2Integrals_g_eq_sum (I : N2ActiveIntegralsR) (p q r s : Fin 6) :
    I.g p q r s = ∑ k : Fin 45, n2ERIVal I k * ((n2BasisG_Z k).g p q r s : ℝ) := by
  by_cases hall :
      CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q =
        CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character s
  · obtain ⟨k₀, hk₀⟩ := (n2Canon4_allowed_iff p q r s).mp hall
    rw [Finset.sum_eq_single k₀]
    · have hgc := n2_g_eq_canon I p q r s
      simp only [n2BasisG_Z, hk₀, ↓reduceIte, Int.cast_one, mul_one, n2ERIVal]
      simpa only [hk₀] using hgc
    · intro k _ hk
      have hne : n2Canon4 p q r s ≠ n2ERIKey k := by
        rw [hk₀]
        exact fun h => hk (n2ERIKey_inj h).symm
      simp [n2BasisG_Z, hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [I.selG p q r s hall]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : n2Canon4 p q r s ≠ n2ERIKey k := fun h =>
      hall ((n2Canon4_allowed_iff p q r s).mpr ⟨k, h⟩)
    simp [n2BasisG_Z, hne]

private theorem n2_directR_eq_sum (I : N2ActiveIntegralsR) (p q r s : ℕ) :
    n2DirectR I p q r s =
      ∑ k : Fin 45, n2ERIVal I k *
        (CCN2ActiveBridge.direct (n2BasisG_Z k) p q r s : ℝ) := by
  unfold n2DirectR CCN2ActiveBridge.direct
  split_ifs
  · exact n2Integrals_g_eq_sum I _ _ _ _
  · simp

private theorem n2_antiR_eq_sum (I : N2ActiveIntegralsR) (p q r s : ℕ) :
    n2AntiR I p q r s =
      ∑ k : Fin 45, n2ERIVal I k *
        (CCN2ActiveBridge.anti (n2BasisG_Z k) p q r s : ℝ) := by
  unfold n2AntiR CCN2ActiveBridge.anti
  rw [n2_directR_eq_sum, n2_directR_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

private theorem n2_totalR_sum {ι : Type} [Fintype ι] (l : N2Det) (c : ι → ℝ) (f : ι → ℕ → ℤ) :
    n2TotalR l (fun x => ∑ α : ι, c α * (f α x : ℝ)) =
      ∑ α : ι, c α * (CCN2ActiveBridge.total l (f α) : ℝ) := by
  induction l with
  | nil => simp [n2TotalR, CCN2ActiveBridge.total]
  | cons x xs ih =>
    simp only [n2TotalR, CCN2ActiveBridge.total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring

private theorem n2_totalR_add (l : N2Det) (f g : ℕ → ℝ) :
    n2TotalR l (fun x => f x + g x) = n2TotalR l f + n2TotalR l g := by
  induction l with
  | nil => simp [n2TotalR]
  | cons x xs ih =>
    simp only [n2TotalR, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem n2_anti_basisH_zero (m : Fin 6) (p q r s : ℕ) :
    CCN2ActiveBridge.anti (n2BasisH_Z m) p q r s = 0 := by
  simp [CCN2ActiveBridge.anti, CCN2ActiveBridge.direct, n2BasisH_Z]

private theorem n2_total_zero (l : N2Det) :
    CCN2ActiveBridge.total l (fun _ => (0 : ℤ)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [CCN2ActiveBridge.total] at ih ⊢

/-- Every real-valued N₂ Slater–Condon matrix element is an exact linear combination of the
6 diagonal one-body energies `I.h` and the 45 symmetry-allowed D₂ₕ active ERIs `n2ERIVal I`. -/
theorem n2EntryR_eq_linear_comb (I : N2ActiveIntegralsR) (a b : N2Det) :
    n2EntryR I a b =
      (∑ m : Fin 6, I.h m * (CCN2ActiveBridge.entry (n2BasisH_Z m) a b : ℝ)) +
      (∑ k : Fin 45, n2ERIVal I k * (CCN2ActiveBridge.entry (n2BasisG_Z k) a b : ℝ)) := by
  unfold n2EntryR CCN2ActiveBridge.entry
  split_ifs with hrep
  · cases hda : CCN2ActiveBridge.diff a b with
    | nil =>
      cases hdb : CCN2ActiveBridge.diff b a with
      | nil =>
        dsimp only
        have h1 :
            n2TotalR a (fun p => I.h (CCN2ActiveBridge.orb p) +
              n2TotalR (a.filter (p < ·)) fun q => n2AntiR I p q p q) =
            n2TotalR a (fun p => ∑ m : Fin 6, I.h m * ((n2BasisH_Z m).h (CCN2ActiveBridge.orb p) : ℝ)) +
            n2TotalR a (fun p => ∑ k : Fin 45, n2ERIVal I k *
              (CCN2ActiveBridge.total (a.filter (p < ·))
                (fun q => CCN2ActiveBridge.anti (n2BasisG_Z k) p q p q) : ℝ)) := by
          rw [← n2_totalR_add]
          congr 1; funext p
          rw [n2Integrals_h_eq_sum I (CCN2ActiveBridge.orb p)]
          congr 1
          simp only [n2_antiR_eq_sum, n2_totalR_sum]
        rw [h1, n2_totalR_sum, n2_totalR_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          have hz (p : ℕ) :
              CCN2ActiveBridge.total (a.filter (p < ·))
                (fun q => CCN2ActiveBridge.anti (n2BasisH_Z m) p q p q) = 0 := by
            simp only [n2_anti_basisH_zero, n2_total_zero]
          simp only [hz, add_zero]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [n2BasisG_Z, zero_add]
      | cons _ _ => simp
    | cons p ps =>
      cases ps with
      | nil =>
        cases hdb : CCN2ActiveBridge.diff b a with
        | nil => simp
        | cons q qs =>
          cases qs with
          | nil =>
            dsimp only
            have hh : ∑ m : Fin 6, I.h m *
                ((CCN2ActiveBridge.sign a b *
                  CCN2ActiveBridge.total (a.filter (· ∈ b))
                    (fun k => CCN2ActiveBridge.anti (n2BasisH_Z m) p k q k) : ℤ) : ℝ) = 0 := by
              apply Finset.sum_eq_zero
              intro m _
              simp [n2_anti_basisH_zero, n2_total_zero]
            rw [hh, zero_add]
            simp only [n2_antiR_eq_sum, n2_totalR_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast
            ring
          | cons _ _ => simp
      | cons q qs =>
        cases qs with
        | nil =>
          cases hdb : CCN2ActiveBridge.diff b a with
          | nil => simp
          | cons r rs =>
            cases rs with
            | nil => simp
            | cons s ss =>
              cases ss with
              | nil =>
                dsimp only
                have hh : ∑ m : Fin 6, I.h m *
                    ((CCN2ActiveBridge.sign a b *
                      CCN2ActiveBridge.anti (n2BasisH_Z m) p q r s : ℤ) : ℝ) = 0 := by
                  apply Finset.sum_eq_zero
                  intro m _
                  simp [n2_anti_basisH_zero]
                rw [hh, zero_add, n2_antiR_eq_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                push_cast
                ring
              | cons _ _ => simp
        | cons _ _ => simp
  · simp

theorem n2EntryR_eq_param_sum (I : N2ActiveIntegralsR) (a b : N2Det) :
    n2EntryR I a b =
      ∑ α : Fin 51, n2ParamVec I α * (CCN2ActiveBridge.entry (n2Basis_Z α) a b : ℝ) := by
  rw [n2EntryR_eq_linear_comb]
  symm
  change (∑ α : Fin (6 + 45), n2ParamVec I α *
      (CCN2ActiveBridge.entry (n2Basis_Z α) a b : ℝ)) = _
  rw [Fin.sum_univ_add]
  simp only [n2ParamVec, n2Basis_Z, Fin.append_left, Fin.append_right]

/-- Exact 15-ERI expansion of `n2EntryR I (sd i) ref`. -/
theorem n2EntryR_sd_ref_eq_quad_sum (I : N2ActiveIntegralsR) (i : N2Ix) :
    n2EntryR I (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref =
      ∑ r : Fin 15, n2QuadERIVal I r *
        (CCN2ActiveBridge.entry (n2BasisQuadG_Z r) (CCN2ActiveBridge.sd i)
          CCN2ActiveBridge.ref : ℝ) := by
  rw [n2EntryR_eq_linear_comb]
  have hh : ∑ m : Fin 6, I.h m *
      (CCN2ActiveBridge.entry (n2BasisH_Z m) (CCN2ActiveBridge.sd i)
        CCN2ActiveBridge.ref : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rw [n2_entry_sd_ref_zero (n2BasisH_Z m) (fun _ _ _ _ _ => rfl) i]
    simp
  rw [hh, zero_add]
  symm
  refine Fintype.sum_of_injective n2QuadERIIndex n2QuadERIIndex_inj _ _ ?_ ?_
  · intro k hk
    have hnot : ∀ r : Fin 15, n2QuadERIIndex r ≠ k := fun r hr => hk ⟨r, hr⟩
    rw [n2_entry_sd_ref_zero (n2BasisG_Z k) (n2BasisG_nonQuad_occVirt_zero hnot) i]
    simp
  · intro r
    rw [n2QuadERIVal_eq_n2ERIVal, n2BasisQuadG_Z]

/-- Exact 15-ERI expansion of `n2EntryR I (sd i) (quad q)`. -/
theorem n2EntryR_sd_quad_eq_quad_sum (I : N2ActiveIntegralsR) (i q : N2Ix) :
    n2EntryR I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.quad q) =
      ∑ r : Fin 15, n2QuadERIVal I r *
        (CCN2ActiveBridge.entry (n2BasisQuadG_Z r) (CCN2ActiveBridge.sd i)
          (CCN2ActiveBridge.quad q) : ℝ) := by
  rw [n2EntryR_eq_linear_comb]
  have hh : ∑ m : Fin 6, I.h m *
      (CCN2ActiveBridge.entry (n2BasisH_Z m) (CCN2ActiveBridge.sd i)
        (CCN2ActiveBridge.quad q) : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rw [n2_entry_sd_quad_zero (n2BasisH_Z m) (fun _ _ _ _ _ => rfl) i q]
    simp
  rw [hh, zero_add]
  symm
  refine Fintype.sum_of_injective n2QuadERIIndex n2QuadERIIndex_inj _ _ ?_ ?_
  · intro k hk
    have hnot : ∀ r : Fin 15, n2QuadERIIndex r ≠ k := fun r hr => hk ⟨r, hr⟩
    rw [n2_entry_sd_quad_zero (n2BasisG_Z k) (n2BasisG_nonQuad_occVirt_zero hnot) i q]
    simp
  · intro r
    rw [n2QuadERIVal_eq_n2ERIVal, n2BasisQuadG_Z]

private theorem n2_antiR_symm (I : N2ActiveIntegralsR) (p q r s : ℕ) :
    n2AntiR I p q r s = n2AntiR I r s p q := by
  have hd1 : n2DirectR I p q r s = n2DirectR I r s p q := by
    unfold n2DirectR
    split_ifs with h1 h2 h2
    · rw [n2_g_swapFirst I (CCN2ActiveBridge.orb p), n2_g_swapLast I]
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · rfl
  have hd2 : n2DirectR I p q s r = n2DirectR I r s q p := by
    unfold n2DirectR
    split_ifs with h1 h2 h2
    · rw [n2_g_swapPairs I, n2_g_swapFirst I, n2_g_swapLast I]
    · exact absurd ⟨h1.2.symm, h1.1.symm⟩ h2
    · exact absurd ⟨h2.2.symm, h2.1.symm⟩ h1
    · rfl
  unfold n2AntiR
  rw [hd1, hd2]

/-- Hermiticity `⟨ref | H | Dⱼ⟩ = ⟨Dⱼ | H | ref⟩` for every real-valued N₂ integral table. -/
theorem n2EntryR_ref_sd (I : N2ActiveIntegralsR) (j : N2Ix) :
    n2EntryR I CCN2ActiveBridge.ref (CCN2ActiveBridge.sd j) =
      n2EntryR I (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref := by
  have hshape := n2_sd_ref_occVirt j
  unfold sdRefOccVirtOk at hshape
  have hsign : CCN2ActiveBridge.sign CCN2ActiveBridge.ref (CCN2ActiveBridge.sd j) =
      CCN2ActiveBridge.sign (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref := by
    unfold CCN2ActiveBridge.sign
    rw [add_comm]
  unfold n2EntryR
  split_ifs with hrep1 hrep2 hrep2
  · cases h1 : CCN2ActiveBridge.diff (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref with
    | nil => simp [h1] at hshape
    | cons p ps =>
      cases ps with
      | nil => simp [h1] at hshape
      | cons q qs =>
        cases qs with
        | nil =>
          cases h2 : CCN2ActiveBridge.diff CCN2ActiveBridge.ref (CCN2ActiveBridge.sd j) with
          | nil => simp [h1, h2] at hshape
          | cons r rs =>
            cases rs with
            | nil => simp [h1, h2] at hshape
            | cons s ss =>
              cases ss with
              | nil =>
                dsimp only
                rw [hsign, n2_antiR_symm]
              | cons _ _ => simp [h1, h2] at hshape
        | cons _ _ => simp [h1] at hshape
  · exact absurd hrep1.symm hrep2
  · exact absurd hrep2.symm hrep1
  · rfl

/-! ### Explicit Quadratic Decomposition `n2RealPoly` -/

/-- Constant vector of the N₂ CCD residual, explicitly linear in the 15 `<kl||cd>` ERIs. -/
def n2ConstVec (I : N2ActiveIntegralsR) : E 51 :=
  WithLp.toLp 2 fun i => ∑ r : Fin 15, n2QuadERIVal I r * (n2ConstBasis r i : ℝ)

/-- Linear matrix of the N₂ CCD residual, explicitly linear in the 6 diagonal `h` entries
and 45 symmetry-allowed D₂ₕ active ERIs. -/
def n2LinMat (I : N2ActiveIntegralsR) : RMat 51 51 :=
  fun i j =>
    (∑ m : Fin 6, I.h m * (n2LinBasisH m i j : ℝ)) +
    (∑ k : Fin 45, n2ERIVal I k * (n2LinBasisG k i j : ℝ))

/-- Symmetric quadratic coupling coefficients, explicitly linear in ONLY the 15 `<kl||cd>` ERIs. -/
def n2QuadCoeff (I : N2ActiveIntegralsR) (i j k : N2Ix) : ℝ :=
  ∑ r : Fin 15, n2QuadERIVal I r * (n2QuadBasis r i j k : ℝ)

/-- Unnormalized quadratic tensor matrix `51 × 51²`, explicitly linear in the 15 `<kl||cd>` ERIs. -/
def n2QuadTensor (I : N2ActiveIntegralsR) : RMat 51 (51 ^ 2) :=
  fun i l =>
    n2QuadCoeff I i (finFunctionFinEquiv.symm l 0) (finFunctionFinEquiv.symm l 1)

/-- Symmetric bilinear quadratic form of N₂ CCD, explicitly linear in ONLY the 15 `<kl||cd>` ERIs. -/
def n2QuadBilin (I : N2ActiveIntegralsR) (u v : E 51) : E 51 :=
  WithLp.toLp 2 fun i =>
    (2 : ℝ)⁻¹ * ∑ j : N2Ix, ∑ k : N2Ix, n2QuadCoeff I i j k * (u j * v k)

/-- Quadratic map `t ↦ n2QuadBilin I t t` of N₂ CCD. -/
def n2QuadMap (I : N2ActiveIntegralsR) (t : E 51) : E 51 :=
  n2QuadBilin I t t

/-- Jacobian matrix of `n2QuadMap I` at `t₀`, explicitly linear in ONLY the 15 `<kl||cd>` ERIs. -/
def n2QuadJac (I : N2ActiveIntegralsR) (t₀ : E 51) : RMat 51 51 :=
  fun i k => ∑ j : N2Ix, n2QuadCoeff I i j k * t₀ j

/-- Clean explicit quadratic decomposition of the 103-determinant N₂ CCD residual. -/
def n2RealPoly (I : N2ActiveIntegralsR) (t : E 51) : E 51 :=
  n2ConstVec I + matCLM (n2LinMat I) t + n2QuadMap I t

theorem n2QuadCoeff_symm (I : N2ActiveIntegralsR) (i j k : N2Ix) :
    n2QuadCoeff I i j k = n2QuadCoeff I i k j := by
  unfold n2QuadCoeff
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [n2QuadBasis_symm]

theorem n2QuadBilin_symm (I : N2ActiveIntegralsR) (u v : E 51) :
    n2QuadBilin I u v = n2QuadBilin I v u := by
  ext i
  simp only [n2QuadBilin, WithLp.ofLp_toLp]
  refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [n2QuadCoeff_symm I i j k]
  ring

theorem n2QuadBilin_add_left (I : N2ActiveIntegralsR) (u₁ u₂ v : E 51) :
    n2QuadBilin I (u₁ + u₂) v = n2QuadBilin I u₁ v + n2QuadBilin I u₂ v := by
  ext i
  simp only [n2QuadBilin, WithLp.ofLp_toLp, PiLp.add_apply]
  rw [← mul_add]
  refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
  simp only [add_mul, mul_add, Finset.sum_add_distrib]

theorem n2QuadBilin_add_right (I : N2ActiveIntegralsR) (u v₁ v₂ : E 51) :
    n2QuadBilin I u (v₁ + v₂) = n2QuadBilin I u v₁ + n2QuadBilin I u v₂ := by
  rw [n2QuadBilin_symm, n2QuadBilin_add_left, n2QuadBilin_symm, n2QuadBilin_symm I v₂ u]

theorem n2LinMat_eq_param_sum (I : N2ActiveIntegralsR) (i j : N2Ix) :
    n2LinMat I i j = ∑ α : Fin 51, n2ParamVec I α * (n2LinBasis α i j : ℝ) := by
  unfold n2LinMat n2LinBasis n2LinBasisH n2LinBasisG
  symm
  change (∑ α : Fin (6 + 45), n2ParamVec I α * (CCN2ActiveBridge.lin (n2Basis_Z α) i j : ℝ)) = _
  rw [Fin.sum_univ_add]
  simp only [n2ParamVec, n2Basis_Z, Fin.append_left, Fin.append_right]

theorem n2QuadTensor_eq_quad_sum (I : N2ActiveIntegralsR) (i : N2Ix) (l : Fin (51 ^ 2)) :
    n2QuadTensor I i l = ∑ r : Fin 15, n2QuadERIVal I r * (n2QuadTensorBasis r i l : ℝ) := by
  rfl

theorem n2QuadJac_eq_quad_sum (I : N2ActiveIntegralsR) (t₀ : E 51) (i k : N2Ix) :
    n2QuadJac I t₀ i k =
      ∑ r : Fin 15, n2QuadERIVal I r * (∑ j : N2Ix, (n2QuadBasis r i j k : ℝ) * t₀ j) := by
  unfold n2QuadJac n2QuadCoeff
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

private theorem n2_pairs_sum {R : Type} [AddCommMonoid R] (f : N2Ix → N2Ix → R) :
    (∑ l : Fin (51 ^ 2), f (finFunctionFinEquiv.symm l 0) (finFunctionFinEquiv.symm l 1)) =
      ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type' f]
  exact (finFunctionFinEquiv.symm.trans (finTwoArrowEquiv N2Ix)).sum_comp
    (fun p => f p.1 p.2)

/-- Exact identification of `n2QuadMap` with `CCBeH2N2TensorCert.tensorMap` for Wave 3
Gram-matrix and Kantorovich bounds. -/
theorem n2QuadMap_eq_tensorMap (I : N2ActiveIntegralsR) (t : E 51) :
    n2QuadMap I t = (2 : ℝ)⁻¹ • tensorMap (k := 2) (n2QuadTensor I) (fun _ => t) := by
  ext i
  simp only [n2QuadMap, n2QuadBilin, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    tensorMap_apply, n2QuadTensor, Fin.prod_univ_two]
  refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
  exact (n2_pairs_sum (fun j k => n2QuadCoeff I i j k * (t j * t k))).symm

theorem n2ConstVec_apply (I : N2ActiveIntegralsR) (i : N2Ix) :
    n2ConstVec I i =
      (CCN2ActiveBridge.phase i : ℝ) * n2EntryR I (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref := by
  simp only [n2ConstVec, WithLp.ofLp_toLp, n2ConstBasis, CCN2ActiveBridge.src]
  rw [n2EntryR_sd_ref_eq_quad_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

theorem n2LinMat_apply (I : N2ActiveIntegralsR) (i j : N2Ix) :
    n2LinMat I i j =
      (CCN2ActiveBridge.phase i : ℝ) * (CCN2ActiveBridge.phase j : ℝ) *
        n2EntryR I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.sd j) -
        if i = j then n2EntryR I CCN2ActiveBridge.ref CCN2ActiveBridge.ref else 0 := by
  unfold n2LinMat n2LinBasisH n2LinBasisG CCN2ActiveBridge.lin
  rw [n2EntryR_eq_linear_comb I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.sd j),
      n2EntryR_eq_linear_comb I CCN2ActiveBridge.ref CCN2ActiveBridge.ref]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, mul_add, Finset.mul_sum]
    have hsplit (a b c d : ℝ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring
    rw [hsplit]
    congr 1 <;> rw [← Finset.sum_sub_distrib] <;>
      refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
  · simp only [hij, ↓reduceIte, sub_zero, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem n2QuadCoeff_apply (I : N2ActiveIntegralsR) (i j k : N2Ix) :
    n2QuadCoeff I i j k =
      n2KetR I i j k -
        (if i = j then
          (CCN2ActiveBridge.phase k : ℝ) *
            n2EntryR I (CCN2ActiveBridge.sd k) CCN2ActiveBridge.ref
         else 0) -
        (if i = k then
          (CCN2ActiveBridge.phase j : ℝ) *
            n2EntryR I (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref
         else 0) := by
  have hket :
      n2KetR I i j k =
        ∑ r : Fin 15, n2QuadERIVal I r *
          ((match CCN2ActiveBridge.step j k with
            | none => (0 : ℤ)
            | some (s, q) => s * CCN2ActiveBridge.coupling (n2BasisQuadG_Z r) i q) : ℝ) := by
    unfold n2KetR
    rw [CCN2ActiveBridge.step_valid]
    cases CCN2ActiveBridge.step j k with
    | none => simp
    | some x =>
      obtain ⟨s, q⟩ := x
      simp only [Option.map_some, CCN2ActiveBridge.coupling]
      rw [n2EntryR_sd_quad_eq_quad_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      ring
  have hsrc (l : N2Ix) :
      (CCN2ActiveBridge.phase l : ℝ) *
        n2EntryR I (CCN2ActiveBridge.sd l) CCN2ActiveBridge.ref =
      ∑ r : Fin 15, n2QuadERIVal I r *
        (CCN2ActiveBridge.src (n2BasisQuadG_Z r) l 0 : ℝ) := by
    rw [← n2ConstVec_apply]
    rfl
  rw [hket, hsrc k, hsrc j]
  have hite (p : Prop) [Decidable p] (f : Fin 15 → ℝ) :
      (if p then ∑ r : Fin 15, f r else 0) = ∑ r : Fin 15, if p then f r else 0 := by
    split_ifs <;> simp
  rw [hite (i = j), hite (i = k), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  unfold n2QuadCoeff n2QuadBasis CCN2ActiveBridge.coeff
  refine Finset.sum_congr rfl fun r _ => ?_
  cases CCN2ActiveBridge.step j k <;> split_ifs <;> push_cast <;> ring

/-- Exact identification of the real-valued 103-determinant spin-orbital N₂ CCD operator
with its explicit quadratic decomposition `n2RealPoly`. -/
theorem n2CCD_R_eq_n2RealPoly (I : N2ActiveIntegralsR) (t : E 51) :
    n2CCD_R I t = n2RealPoly I t := by
  ext i
  simp only [n2CCD_R, n2RealPoly, WithLp.ofLp_toLp, PiLp.add_apply]
  rw [n2ConstVec_apply]
  have hlin :
      matCLM (n2LinMat I) t i =
        (∑ j, (CCN2ActiveBridge.phase i : ℝ) * (CCN2ActiveBridge.phase j : ℝ) *
          n2EntryR I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.sd j) * t j) -
        n2EntryR I CCN2ActiveBridge.ref CCN2ActiveBridge.ref * t i := by
    change (∑ j, n2LinMat I i j * t j) = _
    simp only [n2LinMat_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hquad :
      n2QuadMap I t i =
        (2 : ℝ)⁻¹ * (∑ j, ∑ k, n2KetR I i j k * (t j * t k)) -
        t i * (∑ j, (CCN2ActiveBridge.phase j : ℝ) *
          n2EntryR I (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref * t j) := by
    simp only [n2QuadMap, n2QuadBilin, WithLp.ofLp_toLp, n2QuadCoeff_apply,
      sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    have hx :
        (∑ j : N2Ix, ∑ k : N2Ix,
          if i = j then
            (CCN2ActiveBridge.phase k : ℝ) *
              n2EntryR I (CCN2ActiveBridge.sd k) CCN2ActiveBridge.ref * (t j * t k)
          else 0) =
        t i * ∑ k : N2Ix, (CCN2ActiveBridge.phase k : ℝ) *
          n2EntryR I (CCN2ActiveBridge.sd k) CCN2ActiveBridge.ref * t k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hy :
        (∑ j : N2Ix, ∑ k : N2Ix,
          if i = k then
            (CCN2ActiveBridge.phase j : ℝ) *
              n2EntryR I (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref * (t j * t k)
          else 0) =
        t i * ∑ j : N2Ix, (CCN2ActiveBridge.phase j : ℝ) *
          n2EntryR I (CCN2ActiveBridge.sd j) CCN2ActiveBridge.ref * t j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hx, hy]
    ring
  rw [hlin, hquad]
  simp only [n2EntryR_ref_sd]
  ring

private theorem n2_totalR_ofInteger (l : N2Det) (f : ℕ → ℤ) :
    n2TotalR l (fun x => (f x : ℝ) / (1000000000000 : ℝ)) =
      (CCN2ActiveBridge.total l f : ℝ) / (1000000000000 : ℝ) := by
  induction l with
  | nil => simp [n2TotalR, CCN2ActiveBridge.total]
  | cons x xs ih =>
    simp only [n2TotalR, CCN2ActiveBridge.total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

private theorem n2_antiR_ofInteger (I : CCN2ActiveBridge.N2ActiveIntegrals)
    (p q r s : ℕ) :
    n2AntiR (ofIntegerN2 I) p q r s =
      (CCN2ActiveBridge.anti I p q r s : ℝ) / (1000000000000 : ℝ) := by
  unfold n2AntiR n2DirectR ofIntegerN2 CCN2ActiveBridge.anti CCN2ActiveBridge.direct
  split_ifs <;> simp <;> ring

theorem n2EntryR_ofInteger (I : CCN2ActiveBridge.N2ActiveIntegrals) (a b : N2Det) :
    n2EntryR (ofIntegerN2 I) a b =
      (CCN2ActiveBridge.entry I a b : ℝ) / (1000000000000 : ℝ) := by
  unfold n2EntryR CCN2ActiveBridge.entry
  split_ifs
  · cases CCN2ActiveBridge.diff a b with
    | nil =>
      cases CCN2ActiveBridge.diff b a with
      | nil =>
        have hf (p : ℕ) :
            (ofIntegerN2 I).h (CCN2ActiveBridge.orb p) +
              n2TotalR (a.filter (p < ·)) (fun q => n2AntiR (ofIntegerN2 I) p q p q) =
            ((I.h (CCN2ActiveBridge.orb p) +
              CCN2ActiveBridge.total (a.filter (p < ·))
                (fun q => CCN2ActiveBridge.anti I p q p q) : ℤ) : ℝ) / (1000000000000 : ℝ) := by
          simp only [n2_antiR_ofInteger, n2_totalR_ofInteger]
          simp only [ofIntegerN2]
          push_cast
          ring
        simp only [hf, n2_totalR_ofInteger]
      | cons _ _ => simp
    | cons p ps =>
      cases ps with
      | nil =>
        cases CCN2ActiveBridge.diff b a with
        | nil => simp
        | cons q qs =>
          cases qs with
          | nil =>
            simp only [n2_antiR_ofInteger, n2_totalR_ofInteger]
            push_cast
            ring
          | cons _ _ => simp
      | cons q qs =>
        cases qs with
        | nil =>
          cases CCN2ActiveBridge.diff b a with
          | nil => simp
          | cons r rs =>
            cases rs with
            | nil => simp
            | cons s ss =>
              cases ss with
              | nil =>
                simp only [n2_antiR_ofInteger]
                push_cast
                ring
              | cons _ _ => simp
        | cons _ _ => simp
  · simp

/-- Exact agreement of `n2CCD_R` on converted integer integral tables with Stage 7's
`CCN2ActiveBridge.n2CCD`. -/
theorem n2CCD_R_ofInteger (I : CCN2ActiveBridge.N2ActiveIntegrals) (t : E 51) :
    n2CCD_R (ofIntegerN2 I) t = CCN2ActiveBridge.n2CCD I t := by
  have hket (i j k : N2Ix) :
      n2KetR (ofIntegerN2 I) i j k =
        (CCN2ActiveBridge.ket I i j k : ℝ) / (1000000000000 : ℝ) := by
    unfold n2KetR CCN2ActiveBridge.ket
    cases CCN2ActiveBridge.act j k with
    | none => simp
    | some x =>
      obtain ⟨s, q⟩ := x
      dsimp only
      rw [n2EntryR_ofInteger]
      push_cast
      ring
  ext i
  simp only [n2CCD_R, CCN2ActiveBridge.n2CCD, WithLp.ofLp_toLp, n2EntryR_ofInteger, hket]
  congr 1
  · congr 1
    · congr 1
      · change _ = ((CCN2ActiveBridge.phase i * CCN2ActiveBridge.entry I
          (CCN2ActiveBridge.sd i) CCN2ActiveBridge.ref : ℤ) : ℝ) / (1000000000000 : ℝ)
        push_cast; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        change _ = ((CCN2ActiveBridge.phase i * CCN2ActiveBridge.phase j *
          CCN2ActiveBridge.entry I (CCN2ActiveBridge.sd i) (CCN2ActiveBridge.sd j) : ℤ) : ℝ) /
          (1000000000000 : ℝ) * t j
        push_cast; ring
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ((CCN2ActiveBridge.phase j * CCN2ActiveBridge.entry I
      CCN2ActiveBridge.ref (CCN2ActiveBridge.sd j) : ℤ) : ℝ) / (1000000000000 : ℝ) * t j
    push_cast; ring

/-- Exact shifted quadratic expansion of `n2RealPoly I` around any center `t₀ : E 51`. -/
theorem n2RealPoly_shift (I : N2ActiveIntegralsR) (t₀ δ : E 51) :
    n2RealPoly I (t₀ + δ) =
      n2RealPoly I t₀ + matCLM (n2LinMat I + n2QuadJac I t₀) δ + n2QuadMap I δ := by
  have hcross : n2QuadBilin I t₀ δ + n2QuadBilin I δ t₀ = matCLM (n2QuadJac I t₀) δ := by
    rw [n2QuadBilin_symm I δ t₀]
    ext i
    simp only [PiLp.add_apply, n2QuadBilin]
    change (2 : ℝ)⁻¹ * (∑ j, ∑ k, n2QuadCoeff I i j k * (t₀ j * δ k)) +
        (2 : ℝ)⁻¹ * (∑ j, ∑ k, n2QuadCoeff I i j k * (t₀ j * δ k)) =
      ∑ k, n2QuadJac I t₀ i k * δ k
    rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul,
        Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold n2QuadJac
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlin : matCLM (n2LinMat I + n2QuadJac I t₀) δ =
      matCLM (n2LinMat I) δ + matCLM (n2QuadJac I t₀) δ := by
    ext i
    change (∑ k, (n2LinMat I i k + n2QuadJac I t₀ i k) * δ k) =
      (∑ k, n2LinMat I i k * δ k) + ∑ k, n2QuadJac I t₀ i k * δ k
    simp only [add_mul, Finset.sum_add_distrib]
  unfold n2RealPoly n2QuadMap
  rw [map_add, n2QuadBilin_add_left, n2QuadBilin_add_right, n2QuadBilin_add_right, hlin]
  rw [← hcross]
  abel

/-- Shifted quadratic expansion in `tensorMap` form, ready for `BoundedAt` in Wave 3. -/
theorem n2RealPoly_shift_tensor (I : N2ActiveIntegralsR) (t₀ δ : E 51) :
    n2RealPoly I (t₀ + δ) =
      n2RealPoly I t₀ + matCLM (n2LinMat I + n2QuadJac I t₀) δ +
        (2 : ℝ)⁻¹ • tensorMap (k := 2) (n2QuadTensor I) (fun _ => δ) := by
  rw [n2RealPoly_shift, n2QuadMap_eq_tensorMap]

/-- Smoothness (`C¹`) of `(R, t) ↦ n2RealPoly (I R) t` directly from `C¹` regularity of the
6 diagonal one-body energies and 45 symmetry-allowed D₂ₕ active ERIs. -/
theorem n2RealPoly_contDiffOn {s : Set ℝ} {I : ℝ → N2ActiveIntegralsR}
    (hH : ∀ m : Fin 6, ContDiffOn ℝ 1 (fun R => (I R).h m) s)
    (hG : ∀ k : Fin 45, ContDiffOn ℝ 1 (fun R => n2ERIVal (I R) k) s) :
    ContDiffOn ℝ 1 (fun x : ℝ × E 51 => n2RealPoly (I x.1) x.2) (s ×ˢ Set.univ) := by
  have hfst : ContDiffOn ℝ 1 (fun x : ℝ × E 51 => x.1) (s ×ˢ Set.univ) := contDiffOn_fst
  have hQ (r : Fin 15) :
      ContDiffOn ℝ 1 (fun x : ℝ × E 51 => n2QuadERIVal (I x.1) r) (s ×ˢ Set.univ) := by
    have hEq : (fun R => n2QuadERIVal (I R) r) = fun R => n2ERIVal (I R) (n2QuadERIIndex r) :=
      funext fun R => n2QuadERIVal_eq_n2ERIVal (I R) r
    rw [show (fun x : ℝ × E 51 => n2QuadERIVal (I x.1) r) =
      (fun R => n2ERIVal (I R) (n2QuadERIIndex r)) ∘ Prod.fst by funext x; exact congrFun hEq x.1]
    exact (hG (n2QuadERIIndex r)).comp hfst (fun _ hx => hx.1)
  have ht (j : N2Ix) : ContDiffOn ℝ 1 (fun x : ℝ × E 51 => x.2 j) (s ×ˢ Set.univ) :=
    (contDiffOn_piLp 2).mp contDiffOn_snd j
  have hconst : ContDiffOn ℝ 1 (fun x : ℝ × E 51 => n2ConstVec (I x.1)) (s ×ˢ Set.univ) := by
    refine (contDiffOn_piLp 2).mpr fun i => ?_
    simp only [n2ConstVec, WithLp.ofLp_toLp]
    exact ContDiffOn.sum fun r _ => (hQ r).mul contDiffOn_const
  have hlin : ContDiffOn ℝ 1 (fun x : ℝ × E 51 => matCLM (n2LinMat (I x.1)) x.2)
      (s ×ˢ Set.univ) := by
    refine (contDiffOn_piLp 2).mpr fun i => ?_
    change ContDiffOn ℝ 1 (fun x : ℝ × E 51 => ∑ j : N2Ix, n2LinMat (I x.1) i j * x.2 j) _
    refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ (ht j)
    unfold n2LinMat
    refine ContDiffOn.add (ContDiffOn.sum fun m _ => ?_) (ContDiffOn.sum fun k _ => ?_)
    · exact ((hH m).comp hfst (fun _ hx => hx.1)).mul contDiffOn_const
    · exact ((hG k).comp hfst (fun _ hx => hx.1)).mul contDiffOn_const
  have hquad : ContDiffOn ℝ 1 (fun x : ℝ × E 51 => n2QuadMap (I x.1) x.2) (s ×ˢ Set.univ) := by
    refine (contDiffOn_piLp 2).mpr fun i => ?_
    simp only [n2QuadMap, n2QuadBilin, WithLp.ofLp_toLp]
    refine contDiffOn_const.mul (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ?_)
    refine ContDiffOn.mul ?_ ((ht j).mul (ht k))
    unfold n2QuadCoeff
    exact ContDiffOn.sum fun r _ => (hQ r).mul contDiffOn_const
  exact (hconst.add hlin).add hquad

end
end N2

end W4_CoupledCluster.CCRealSlaterCondonBridge
