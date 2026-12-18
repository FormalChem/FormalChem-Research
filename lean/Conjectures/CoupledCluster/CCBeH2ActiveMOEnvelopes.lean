import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesG1
import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesG2
import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesG3
import Conjectures.CoupledCluster.CCBeH2ActiveMOEnvelopesH
import Conjectures.CoupledCluster.CCBeH2RHFBranch
import Conjectures.CoupledCluster.CCBeH2ActiveBridge

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 30000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm
open Matrix Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace Energy
private theorem box_mem {z y r : ℝ} {p : PolyEnv} {e : ℤ}
    (h : |y - p.eval z| ≤ r) (hr : r * D ≤ e) :
    (box p e).Mem (coord z) y := by
  intro _
  refine ⟨_,TM.rep_row _ p.coeff,?_⟩
  have hd : (0:ℝ) < D := by norm_num [D]
  have ht := (mul_le_mul_of_nonneg_right h hd.le).trans hr
  rw [← abs_of_pos hd, ← abs_mul, sub_mul, PolyEnv.eval, div_mul_cancel₀ _ hd.ne'] at ht
  exact ht

theorem total_mem {x : ℝ} {f : AO → TM} {g : AO → ℝ} (h : ∀ i, (f i).Mem x (g i)) :
    (total f).Mem x (∑ i, g i) := by
  rw [Fin.sum_univ_seven]
  exact TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add
    (TM.mem_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)

def pt (i j : AO) : TM :=
  let v := fun a => (ct i (occupied a)).mul (ct j (occupied a))
  Series.memo ((TM.rat 2).mul (((v 0).add (v 1)).add (v 2))) id

def ft (i j : AO) : TM :=
  Series.memo ((ht i j).add (total fun k => total fun l => (pt k l).mul
    ((gt i j k l).sub ((gt i k l j).mul (TM.rat (1/2)))))) id

def level (a : AO) : TM :=
  total fun j => (total fun i => (ct i a).mul (ft i j)) |>.mul (ct j a)

variable (hMixed : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood)
include hz

attribute [local irreducible] cEnv beh2RHFOrbitals in
theorem ct_mem (i j : AO) :
    (ct i j).Mem (coord z) (beh2RHFOrbitals hMixed z i j) :=
  by
    have h := (frob_entry (beh2RHFOrbitals hMixed z - Cpoly z) i j).trans
      (beh2RHFOrbitals_tube hMixed hz)
    rw [Matrix.sub_apply, Cpoly] at h
    exact box_mem (p := cEnv i j) h (by norm_num [D])

theorem ht_mem (i j : AO) : (ht i j).Mem (coord z) (beh2SAOCoreH z i j) :=
  box_mem (Bank.core_sound hz i j).2 (by norm_num [D])

include hMixed in
theorem gt_mem (i j k l : AO) : (gt i j k l).Mem (coord z) (beh2SAOERI z i j k l) :=
  box_mem (Bank.eri_sound hMixed hz i j k l).2 (by norm_num [D])

theorem pt_mem (i j : AO) :
    (pt i j).Mem (coord z) (density (beh2RHFOrbitals hMixed z) i j) := by
  have v (a : Fin 3) := TM.mem_mul (coord_bound hz) (ct_mem hMixed hz i (occupied a))
    (ct_mem hMixed hz j (occupied a))
  rw [pt,Series.memo_eq,id,density,Fin.sum_univ_three]
  have t := TM.mem_rat 2 (coord z)
  norm_num at t
  exact TM.mem_mul (coord_bound hz) t (TM.mem_add (TM.mem_add (v 0) (v 1)) (v 2))

theorem ft_mem (i j : AO) :
    (ft i j).Mem (coord z) (fockSAO z (beh2RHFOrbitals hMixed z) i j) := by
  rw [ft,Series.memo_eq,id,fockSAO]
  apply TM.mem_add (ht_mem hz i j)
  apply total_mem
  intro k
  apply total_mem
  intro l
  apply TM.mem_mul (coord_bound hz) (pt_mem hMixed hz k l)
  apply TM.mem_sub (gt_mem hMixed hz i j k l)
  have t := TM.mem_mul (coord_bound hz) (gt_mem hMixed hz i k l j) (TM.mem_rat (1/2) _)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at t
  simpa only [div_eq_mul_inv,one_mul] using t

theorem level_mem (a : AO) :
    (level a).Mem (coord z) (fockMO z (beh2RHFOrbitals hMixed z) a a) := by
  simp only [fockMO, Matrix.mul_apply,Matrix.transpose_apply]
  exact total_mem fun j => TM.mem_mul (coord_bound hz)
    (total_mem fun i => TM.mem_mul (coord_bound hz) (ct_mem hMixed hz i a) (ft_mem hMixed hz i j))
    (ct_mem hMixed hz j a)

def index : Fin 5 → AO := ![0,1,4,2,6]
def midpoint : Fin 5 → ℚ := ![-451/100,-46/100,-16/100,9/100,24/100]

def deviation (i : Fin 5) := (level (index i)).sub (TM.rat (midpoint i))

omit hz in
set_option maxHeartbeats 30000000 in
private theorem checks : ∀ i, (deviation i).tighten.ok = true ∧ (deviation i).rad * 16 ≤ D :=
  by decide +kernel

theorem level_bound (i : Fin 5) :
    |fockMO z (beh2RHFOrbitals hMixed z) (index i) (index i) - (midpoint i : ℝ)| ≤ 1/16 := by
  have ht := TM.rad_bound (coord_bound hz)
    (TM.mem_sub (level_mem hMixed hz (index i)) (TM.mem_rat (midpoint i) _)) (checks i).1
  have hr : ((deviation i).rad:ℝ) * 16 ≤ D := by exact_mod_cast (checks i).2
  unfold deviation at hr
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [abs_mul,abs_of_pos hd] at ht
  apply le_of_mul_le_mul_right _ hd
  exact ht.trans (by linarith only [hr])

end Energy

def orbitalEnergy (hMixed : Bank.MixedChecks) (z : ℝ) (i : AO) :=
  fockMO z (beh2RHFOrbitals hMixed z) i i

attribute [local irreducible] fockMO beh2RHFOrbitals in
theorem beh2RHFOrbitals_ordered (hMixed : Bank.MixedChecks) {z : ℝ} (hz : z ∈ neighborhood) :
    orbitalEnergy hMixed z 0 < orbitalEnergy hMixed z 1 ∧
    orbitalEnergy hMixed z 1 < orbitalEnergy hMixed z 4 ∧
    orbitalEnergy hMixed z 4 < orbitalEnergy hMixed z 2 ∧
    orbitalEnergy hMixed z 2 < orbitalEnergy hMixed z 6 := by
  have bound (i : Fin 5) := abs_le.mp (Energy.level_bound hMixed hz i)
  have step (i j : Fin 5) (h : Energy.midpoint i + 1/8 < Energy.midpoint j) :
      orbitalEnergy hMixed z (Energy.index i) < orbitalEnergy hMixed z (Energy.index j) := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr h
    rw [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at ht
    unfold orbitalEnergy
    have gap {x y a b : ℝ} (hx : x - a ≤ 1/16) (hy : -(1/16) ≤ y - b)
        (hab : a + 1/8 < b) : x < y := by linarith only [hx, hy, hab]
    exact gap (bound i).2 (bound j).1 ht
  exact ⟨step 0 1 (by decide +kernel), step 1 2 (by decide +kernel), step 2 3 (by decide +kernel),
    step 3 4 (by decide +kernel)⟩

/-- Chemists' ordering, contracting one index at a time. -/
def eriMO (z : ℝ) (M : Mat) (p q r s : AO) : ℝ :=
  ∑ i, M i p * ∑ j, M j q * ∑ k, M k r * ∑ l, M l s * beh2SAOERI z i j k l

def frozenCore (z : ℝ) (M : Mat) (p q : AO) : ℝ :=
  (Mᵀ * beh2SAOCoreH z * M) p q + 2 * eriMO z M p q 0 0 - eriMO z M p 0 0 q

def beh2ActiveFockCore (hMixed : Bank.MixedChecks) (z : ℝ) (p q : Orb) : ℝ :=
  frozenCore z (beh2RHFOrbitals hMixed z) (active p) (active q)

def beh2ActiveERI (hMixed : Bank.MixedChecks) (z : ℝ) (p q r s : Orb) : ℝ :=
  eriMO z (beh2RHFOrbitals hMixed z) (active p) (active q) (active r) (active s)

private theorem orbital_entry (hMixed : Bank.MixedChecks) (i j : AO) :
    ContDiffOn ℝ 1 (fun z => beh2RHFOrbitals hMixed z i j) neighborhood :=
  contDiffOn_pi.mp (contDiffOn_pi.mp (beh2RHFOrbitals_smoothOn hMixed) i) j

private theorem transform_smooth (hMixed : Bank.MixedChecks) (p q r s : AO) :
    ContDiffOn ℝ 1 (fun z => eriMO z (beh2RHFOrbitals hMixed z) p q r s) neighborhood := by
  have g (i j k l : AO) : ContDiff ℝ 1 (fun z => beh2SAOERI z i j k l) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp beh2SAOERI_smooth i) j) k) l
  unfold eriMO
  exact ContDiffOn.sum fun i _ => (orbital_entry hMixed i p).mul
    (ContDiffOn.sum fun j _ => (orbital_entry hMixed j q).mul
      (ContDiffOn.sum fun k _ => (orbital_entry hMixed k r).mul
        (ContDiffOn.sum fun l _ => (orbital_entry hMixed l s).mul (g i j k l).contDiffOn)))

theorem beh2ActiveERI_smooth (hMixed : Bank.MixedChecks) :
    ContDiffOn ℝ 1 (beh2ActiveERI hMixed) neighborhood :=
  contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q => contDiffOn_pi.mpr fun r =>
    contDiffOn_pi.mpr fun s => transform_smooth hMixed (active p) (active q) (active r) (active s)

theorem beh2ActiveFockCore_smooth (hMixed : Bank.MixedChecks) :
    ContDiffOn ℝ 1 (beh2ActiveFockCore hMixed) neighborhood := by
  apply contDiffOn_pi.mpr
  intro p
  apply contDiffOn_pi.mpr
  intro q
  have g (i j : AO) : ContDiff ℝ 1 (fun z => beh2SAOCoreH z i j) :=
    contDiff_pi.mp (contDiff_pi.mp beh2SAOCoreH_smooth i) j
  simp only [beh2ActiveFockCore, frozenCore, Matrix.mul_apply, transpose_apply]
  exact ((ContDiffOn.sum fun j _ => (ContDiffOn.sum fun i _ =>
    (orbital_entry hMixed i (active p)).mul (g i j).contDiffOn).mul
      (orbital_entry hMixed j (active q))).add
    (contDiffOn_const.mul (transform_smooth hMixed (active p) (active q) 0 0))).sub
      (transform_smooth hMixed (active p) 0 0 (active q))

open CCBeH2Integrals.Sym

private theorem sao_selection (z : ℝ) (i j k l : AO)
    (h : irrep i ^^^ irrep j ≠ irrep k ^^^ irrep l) : beh2SAOERI z i j k l = 0 := by
  have hh : ∀ a b c d : AO, irrep a ^^^ irrep b ≠ irrep c ^^^ irrep d →
      Bank.allowedQ (sort4 a b c d) = false := by decide +kernel
  have he := hh i j k l h
  unfold Bank.allowedQ at he
  rw [beh2SAOERI,quartet,ite_eq_right (by rw [he]; decide)]
  simp [F.rat,F.const,K.rat]

private theorem mo_selection {z : ℝ} {M : Mat} (hb : Block M)
    {p q r s : AO} (h : irrep p ^^^ irrep q ≠ irrep r ^^^ irrep s) :
    eriMO z M p q r s = 0 := by
  unfold eriMO
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : irrep i = irrep p
  · apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : irrep j = irrep q
    · apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : irrep k = irrep r
      · apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : irrep l = irrep s
        · rw [sao_selection z i j k l (by rw [hi,hj,hk,hl]; exact h), mul_zero]
        · rw [hb l s hl,zero_mul]
      · rw [hb k r hk,zero_mul]
    · rw [hb j q hj,zero_mul]
  · rw [hb i p hi,zero_mul]

open CCBeH2ActiveBridge (character) in
theorem beh2ActiveERI_selection (hMixed : Bank.MixedChecks) (z : ℝ) (p q r s : Orb)
    (h : character p ^^^ character q ≠ character r ^^^ character s) :
    beh2ActiveERI hMixed z p q r s = 0 := by
  have hh : ∀ a b c d, character a ^^^ character b ≠ character c ^^^ character d →
      irrep (active a) ^^^ irrep (active b) ≠ irrep (active c) ^^^ irrep (active d) :=
    by decide +kernel
  exact mo_selection (C_block z (beh2RHFCoordinates z)) (hh p q r s h)

open CCBeH2ActiveBridge (character) in
theorem beh2ActiveFockCore_selection (hMixed : Bank.MixedChecks) (z : ℝ) (p q : Orb)
    (h : character p ≠ character q) : beh2ActiveFockCore hMixed z p q = 0 := by
  have hh : ∀ a b, character a ≠ character b →
      irrep (active a) ≠ irrep (active b) ∧
      irrep (active a) ^^^ irrep (active b) ≠ irrep 0 ^^^ irrep 0 ∧
      irrep (active a) ^^^ irrep 0 ≠ irrep 0 ^^^ irrep (active b) := by decide +kernel
  obtain ⟨hp,hj,he⟩ := hh p q h
  have hb : Block (beh2RHFOrbitals hMixed z) := C_block z _
  rw [beh2ActiveFockCore, frozenCore, mo_selection hb hj, mo_selection hb he, mul_zero,
    add_zero, sub_zero, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hq : irrep j = irrep (active q)
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : irrep i = irrep (active p)
    · have hne : irrep i ≠ irrep j := by rw [hi,hq]; exact hp
      rw [beh2SAOCoreH,core,ite_eq_right hne]
      simp [F.rat,F.const,K.rat]
    · rw [transpose_apply,hb i (active p) hi,zero_mul]
  · rw [hb j (active q) hq,mul_zero]

namespace MO

open Energy

set_option maxHeartbeats 20000000 in
private theorem basisCheck : ∀ i j, irrep i = irrep j →
    (bCheck i j).ok = true ∧ (bCheck i j).m + (bCheck i j).e ≤ (D:ℤ)/1000000000 := by
  decide +kernel

abbrev Real4 := AO → AO → AO → AO → ℝ
def applyCol (M : Mat) (p : AO) (f : AO → ℝ) := ∑ i, M i p * f i

private theorem swap (A B : Mat) (p q : AO) (f : AO → AO → ℝ) :
    applyCol A p (fun i => applyCol B q (f i)) =
    applyCol B q (fun j => applyCol A p (fun i => f i j)) := by
  simp only [applyCol, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..

private theorem product (A B : Mat) (p : AO) (f : AO → ℝ) :
    applyCol (A*B) p f = applyCol B p (fun i => applyCol A i f) := by
  simp only [applyCol, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

def tr2 (A M : Mat) : Mat := fun p q => applyCol A p fun i => applyCol A q (M i)
def tr4 (A : Mat) (U : Real4) : Real4 := fun p q r s => applyCol A p fun i =>
  applyCol A q fun j => applyCol A r fun k => applyCol A s (U i j k)

private theorem tr2_eq (A M : Mat) : tr2 A M = Aᵀ * M * A := by
  ext p q
  rw [tr2,swap A A p q (fun i => M i), Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, Matrix.mul_apply]
  rfl

private theorem tr2_mul (A B M : Mat) : tr2 (A*B) M = tr2 B (tr2 A M) := by
  simp only [tr2_eq, transpose_mul, Matrix.mul_assoc]

private theorem tr4_mul (A B : Mat) (U : Real4) : tr4 (A*B) U = tr4 B (tr4 A U) := by
  funext p q r s
  simp only [tr4,product]
  refine congrArg (applyCol B p) ?_
  funext a
  rw [swap A B]
  refine congrArg (applyCol B q) ?_
  funext b
  simp_rw [swap A B]
  rfl

def Represents (x : ℝ) (L : T2) (M : Mat) : Prop := Block M ∧
  ∀ i j, irrep i = irrep j → (L i j).Mem x (M i j)

private theorem contract_mem {x : ℝ} (hx : |x| ≤ 1) {L : T2} {M : Mat}
    (hMixed : Represents x L M) (p : AO) {f : AO → TM} {g : AO → ℝ}
    (hf : ∀ i, (f i).Mem x (g i)) : (contract L p f).Mem x (applyCol M p g) := by
  apply total_mem
  intro i
  by_cases he : irrep i = irrep p
  · rw [ite_eq_left he]
    exact TM.mem_mul hx (hMixed.2 i p he) (hf i)
  · rw [ite_eq_right he,hMixed.1 i p he,zero_mul]
    simpa only [Int.cast_zero,zero_div] using TM.mem_exact x 0

private theorem two_mem {x : ℝ} (hx : |x| ≤ 1) {L : T2} {M : Mat}
    (hMixed : Represents x L M) {f : T2} {g : Mat} (hf : ∀ i j, (f i j).Mem x (g i j))
    (p q : AO) : (two L f p q).Mem x (tr2 M g p q) :=
  contract_mem hx hMixed p fun i => contract_mem hx hMixed q (hf i)

private theorem four_mem {x : ℝ} (hx : |x| ≤ 1) {L : T2} {M : Mat}
    (hMixed : Represents x L M) {f : T4} {g : Real4}
    (hf : ∀ i j k l, (f i j k l).Mem x (g i j k l)) (p q r s : AO) :
    (four L f p q r s).Mem x (tr4 M g p q r s) :=
  contract_mem hx hMixed p fun i => contract_mem hx hMixed q fun j =>
    contract_mem hx hMixed r fun k => contract_mem hx hMixed s (hf i j k)

variable {z : ℝ} (hz : z ∈ neighborhood)
include hz

private theorem basis_mem :
    Represents (coord z) basis (beh2CholeskyInvT z * Qpoly z) := by
  refine ⟨(chol_block z).mul (Qpoly_block z),?_⟩
  intro i j hij
  have hx (k : AO) : (Bank.orthogonalizer i k).Mem (coord z) (beh2CholeskyInvT z i k) := by
    rw [beh2CholeskyInvT,mul_diagonal]
    exact TM.mem_mul (coord_bound hz) ((Chol.unit i k).valid hz)
      (TM.invRoot_sound (l := Bank.rootHints k) (coord_bound hz) ((Chol.pivot k).valid hz)
        (Chol.pivot_lower hz k))
  have hb : (basisRaw i j).Mem (coord z) ((beh2CholeskyInvT z * Qpoly z) i j) := by
    rw [Matrix.mul_apply]
    exact total_mem fun k => TM.mem_mul (coord_bound hz) (hx k) (TM.mem_row _ (qEnv k j).coeff)
  have ht := TM.bound (coord_bound hz) (TM.mem_tighten (TM.mem_sub hb
    (TM.mem_row _ (basisRows i j)))) (basisCheck i j hij).1
  rw [sub_mul,div_mul_cancel₀ _ (by norm_num [D])] at ht
  intro _
  exact ⟨_, TM.rep_row _ _, ht.trans (by
    change ((bCheck i j).m:ℝ)+(bCheck i j).e ≤ (((D:ℤ)/1000000000:ℤ):ℝ)
    exact_mod_cast (basisCheck i j hij).2)⟩

private theorem rot_mem {κ : V} (hk : κ ∈ closedBall 0 innerRadius) :
    Represents (coord z) rot (correction z κ) := by
  refine ⟨correction_block hz κ,?_⟩
  intro i j _
  have h := correction_bound hz hk i j
  intro _
  have hMixed := TM.mem_exact (coord z) (if i = j then D else 0) rfl
  obtain ⟨u,hu,he⟩ := hMixed
  refine ⟨u,hu,?_⟩
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [div_mul_cancel₀ _ hd.ne'] at he
  change |((if i = j then (D:ℤ) else 0 : ℤ):ℝ)-u| ≤ ((0:ℤ):ℝ) at he
  rw [Int.cast_zero, abs_nonpos_iff,sub_eq_zero] at he
  rw [← he]
  change _ ≤ ((err i j * D / 1000000000 + 1 : ℤ):ℝ)
  by_cases heq : i = j
  · subst i
    norm_num [err,D,abs_le] at h ⊢
    constructor <;> linarith
  · norm_num [err,heq,D] at h ⊢
    linarith

private theorem two_result (κ : V) (hk : κ ∈ closedBall 0 innerRadius) (i j : AO) :
    (two rot B2 i j).Mem (coord z) (((C z κ)ᵀ * beh2SAOCoreH z * C z κ) i j) := by
  rw [← tr2_eq,C_factor hz,tr2_mul]
  exact two_mem (coord_bound hz) (rot_mem hz hk)
    (fun a b => TM.mem_tighten (two_mem (coord_bound hz) (basis_mem hz)
      (ht_mem hz) a b)) i j

private theorem four_result (hMixed : Bank.MixedChecks) (κ : V) (hk : κ ∈ closedBall 0 innerRadius)
    (p q r s : AO) : (G p q r s).Mem (coord z) (eriMO z (C z κ) p q r s) := by
  change (G p q r s).Mem (coord z) (tr4 (C z κ) (beh2SAOERI z) p q r s)
  rw [C_factor hz,tr4_mul]
  exact four_mem (f := B4) (coord_bound hz) (rot_mem hz hk)
    (fun a b c d => by
      rw [B4,Series.memo_eq,id]
      exact Precise.compact_mem (four_mem (coord_bound hz) (basis_mem hz)
        (gt_mem hMixed hz) a b c d)) p q r s

private theorem frozen_result (hMixed : Bank.MixedChecks) (κ : V) (hk : κ ∈ closedBall 0 innerRadius)
    (p q : AO) : (H p q).Mem (coord z) (frozenCore z (C z κ) p q) := by
  have h := TM.mem_rat 2 (coord z)
  norm_num at h
  exact TM.mem_sub (TM.mem_add (two_result hz κ hk p q)
    (TM.mem_mul (coord_bound hz) h (four_result hz hMixed κ hk p q 0 0)))
      (four_result hz hMixed κ hk p 0 0 q)

private theorem sound {p : PolyEnv} {u : TM} {y : ℝ}
    (hu : u.Mem (coord z) y) (hc : ok p u = true) :
    p.coeff.length ≤ 8 ∧ |y-p.eval z| ≤ 5/1000000 := by
  simp only [ok,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  refine ⟨hc.2.1,?_⟩
  have hx := coord_bound hz
  have h := TM.rad_bound hx (TM.mem_sub (TM.mem_sub hu (TM.mem_row _ p.coeff))
    (TM.mem_mul hx (TM.mem_row _ p.quotient) (TM.mem_row _ PolyEnv.t8))) hc.1
  have hg := (TM.rep_row (coord z) p.quotient).bound hx
  have hh := (mul_le_of_le_one_right (abs_nonneg _) (PolyEnv.t8_le hx)).trans hg
  rw [← abs_mul] at hh
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [sub_mul,mul_right_comm (_ / (D:ℝ)), div_mul_cancel₀ _ hd.ne'] at h
  let q := TM.value (coord z) p.quotient * (TM.value (coord z) PolyEnv.t8 / (D:ℝ))
  have he := (abs_add_le ((y-p.eval z)*D-q) q).trans (add_le_add h hh)
  rw [sub_add_cancel, abs_mul,abs_of_pos hd] at he
  apply le_of_mul_le_mul_right _ hd
  refine he.trans ?_
  have ht : (((p.residual u).rad:ℝ)+TM.mass p.quotient)*1000000 ≤ 5*D := by
    exact_mod_cast hc.2.2
  unfold PolyEnv.residual at ht
  linarith only [ht]

omit hz in
theorem verifiedG : GChecks := by
  have h : ∀ i ∈ indices1 ++ indices2 ++ indices3, gCheck i = true := by
    simp only [List.forall_mem_append]
    exact ⟨⟨verifiedG1,verifiedG2⟩,verifiedG3⟩
  have cov : ∀ i : Fin 22, i ∈ indices1 ++ indices2 ++ indices3 := by decide +kernel
  exact fun i => h i (cov i)

theorem beh2ActiveFockCore_envelope (hMixed : Bank.MixedChecks) (i : Fin 5) :
    (hData i).coeff.length ≤ 8 ∧
    |beh2ActiveFockCore hMixed z (hKeys i).1 (hKeys i).2 - (hData i).eval z| ≤ 5/1000000 :=
  sound hz (frozen_result hz hMixed _ (coordinates_mem hz) (active (hKeys i).1)
    (active (hKeys i).2)) (verifiedH i)

theorem beh2ActiveERI_envelope (hMixed : Bank.MixedChecks) (i : Fin 22) :
    let k := gKeys i
    (gData i).coeff.length ≤ 8 ∧
    |beh2ActiveERI hMixed z k.1 k.2.1 k.2.2.1 k.2.2.2 - (gData i).eval z| ≤ 5/1000000 :=
  sound hz (four_result hz hMixed _ (coordinates_mem hz) (active (gKeys i).1)
    (active (gKeys i).2.1) (active (gKeys i).2.2.1) (active (gKeys i).2.2.2)) (verifiedG i)
end MO

export MO (hData hKeys gData gKeys beh2ActiveFockCore_envelope beh2ActiveERI_envelope)

end
end W4_CoupledCluster.CCBeH2RHFBranch
