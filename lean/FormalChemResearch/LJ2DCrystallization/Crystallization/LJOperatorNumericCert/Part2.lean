module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJOperatorNumericCert.Part1

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

open LJMod36Spectral LJMod36AtomicCert LJKernelIV LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos theta
open scoped Matrix

namespace LJOperatorNumericCert
noncomputable section

open LJBochnerKernel

theorem coords : ∀ j : Fin 20,
    a1Box j.succ = ((pBox j).add (mBox j)).divNat 2 ∧
    a2Box j.succ = ((pBox j).sub (mBox j)).divNat 2 := by decide +kernel

lemma half_mem {a : RI} {x : ℝ} (ha : a.Mem x) : (a.divNat 2).Mem (x/2) := by
  simpa using RI.mem_divNat ha (by decide : 0 < 2)

theorem a1Box_mem (i : Fin 21) : (a1Box i).Mem (a1_fin i) := by
  cases i using Fin.cases with
  | zero => rw [show a1Box 0 = C0Box by decide +kernel]; exact C0Box_mem
  | succ j => rw [(coords j).1]; exact half_mem (RI.mem_add (p_mem j) (m_mem j))
theorem a2Box_mem (i : Fin 21) : (a2Box i).Mem (a2_fin i) := by
  cases i using Fin.cases with
  | zero => rw [show a2Box 0 = C0Box by decide +kernel]; exact C0Box_mem
  | succ j => rw [(coords j).2]; exact half_mem (RI.mem_sub (p_mem j) (m_mem j))

theorem coordinate_widths : ∀ i,
    (a1Box i).hi - (a1Box i).lo < scale / 10^35 ∧
    (a2Box i).hi - (a2Box i).lo < scale / 10^35 := by decide +kernel

def vectorB (a : Fin 21 → RI) := RI.sum fun i => (a i).abs
lemma vector_mem {a : Fin 21 → RI} {x : FiniteSpace} (h : ∀ j, (a j).Mem (x j)) :
    (vectorB a).Mem ‖x‖ := by
  rw [finiteSpace_norm]
  exact RI.mem_sum fun j => RI.mem_abs (h j)

theorem sum_norm_a12_le : ‖a1_fin‖ + ‖a2_fin‖ ≤ 92 := by
  have h := atMost (RI.mem_add (vector_mem (x := a1_fin) a1Box_mem)
    (vector_mem (x := a2_fin) a2Box_mem)) 92 1 (by decide) (by decide +kernel)
  simpa using h

theorem max_norm_a12_add_delta_le : max ‖a1_fin‖ ‖a2_fin‖ + delta_af_bound ≤ 51 := by
  have h := atMost (RI.mem_max (vector_mem (x := a1_fin) a1Box_mem)
    (vector_mem (x := a2_fin) a2Box_mem)) 501 10 (by decide) (by decide +kernel)
  have hmax : max ‖a1_fin‖ ‖a2_fin‖ ≤ 501 / 10 := by simpa only [Nat.cast_ofNat] using h
  linarith only [hmax, lj_mod36_tail_and_finite_error_certified.2.1]

/- Common envelopes for the two signs of each frequency. -/
open LJMod36Operators hiding R0 residue residue_mem cScale cScale_pos vs scaledExpInt shift

def resIdx (a : Fin 15) : Residue := ⟨residue a, LJEwaldConstants.residue_mem a⟩

def resEquiv : Fin 15 ≃ Residue := Equiv.ofBijective resIdx (by
  constructor
  · have h : ∀ i j, residue i = residue j → i = j := by decide +kernel
    exact fun i j he => h i j (congrArg Subtype.val he)
  · intro r
    obtain ⟨i, hi⟩ := (show r.val ∈ Set.range residue by rw [residue_range]; exact r.property)
    exact ⟨i, Subtype.ext hi⟩)

def tailFirst (a : Fin 15) := (first (resIdx a)).toNat
theorem first_eq : ∀ a, (tailFirst a : ℤ) = first (resIdx a) := by decide +kernel
theorem radius_fin (i : Fin 10) : radius (fNode i) = (finiteNodes i:ℝ) := by
  simp [radius,fNode]

theorem mod_fin : ∀ i, (fNode i).val % 36 = residue (finRes i) := by decide +kernel

def magLam (f : Fin 3) (j : Fin 16) := box Data.lamNorm f j
def magRate (f : Fin 3) (j : Fin 16) := box Data.rateNorm f j
def decB (f : Fin 3) (j : Fin 16) := expBox (wavesBox f j).rate.re 12

theorem wave_checks : ∀ f j,
    NormCheck (wavesBox f j).lam (magLam f j) ∧
    NormCheck (wavesBox f j).rate (magRate f j) ∧
    (wavesBox f j).rate.re.abs.hi ≤ scale*512 ∧
    0 < ((RI.point 1).sub ((decB f j).pow 36)).lo := by decide +kernel

lemma lam_mem (f : Fin 3) (j : Fin 16) :
    (magLam f j).Mem ‖lambda (kVal f) (sample j)‖ :=
  normMem (wavesBox_mem f j).2.1 (wave_checks f j).1
lemma rate_mem (f : Fin 3) (j : Fin 16) :
    (magRate f j).Mem ‖rateZ (kVal f) (vVal f) (sample j)‖ :=
  normMem (wavesBox_mem f j).2.2.2.1 (wave_checks f j).2.1

theorem rate_re (k v t : ℝ) :
    (rateZ k v t).re = -rate k v (Xwave k t) := by
  simp [rateZ, zeta, rate]

lemma dec_mem (f : Fin 3) (j : Fin 16) (n : ℕ) :
    ((decB f j).pow n).Mem
      (Real.exp (-rate (kVal f) (vVal f) (Xwave (kVal f) (sample j)) * n)) := by
  rw [← rate_re, mul_comm, Real.exp_nat_mul]
  exact RI.mem_pow (smallExp (wavesBox_mem f j).2.2.2.1.1 (wave_checks f j).2.2.1) n

def nodeTerm (k v t : ℝ) (a : Fin 15) (n : ℕ) :=
  (1 + |D (residue a)| + ‖rateZ k v t‖) * Real.exp (-rate k v (Xwave k t) * n) / Q (residue a)
def nodeTermB (f : Fin 3) (j : Fin 16) (a : Fin 15) (n : ℕ) :=
  (((((RI.point 1).add (DBox a).abs).add (magRate f j)).mul
    ((decB f j).pow n))).mul (QBox a).invPos

lemma term_mem (f : Fin 3) (j : Fin 16) (a : Fin 15) (n : ℕ) :
    (nodeTermB f j a n).Mem (nodeTerm (kVal f) (vVal f) (sample j) a n) :=
  mulDiv (RI.mem_mul (RI.mem_add (RI.mem_add oneMem (RI.mem_abs (DBox_mem _)))
    (rate_mem _ _)) (dec_mem _ _ _)) (QBox_mem _) (QBox_pos _)

lemma pair_eq {k : ℝ} (hk : 0 < k) (v t : ℝ) (a : Fin 15) (n : ℕ) :
    envelope k v (residue a) n 0 t + envelope k v (residue a) n 1 t =
      ‖lambda k t‖ * nodeTerm k v t a n := by
  simp only [envelope, psi, nodeTerm, rateZ, zeta_norm hk, lambda_norm hk,
    ite_true, one_ne_zero, ite_false]
  ring

lemma tail_eq {k : ℝ} (hk : 0 < k) (t : ℝ) :
    tailEnvelope k t =
    (‖lambda k t‖ * ∑ a, nodeTerm k hDamp t a (tailFirst a)) /
      (1 - Real.exp (-rate k hDamp (Xwave k t) * 36)) := by
  unfold tailEnvelope seriesCap
  rw [← Equiv.sum_comp resEquiv, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← pair_eq hk]
  simp only [show resEquiv a = resIdx a from rfl, ← first_eq, Int.cast_natCast]
  rfl

lemma finite_eq (t : ℝ) :
    finiteEnvelope t = ‖lambda hDamp t‖ * ∑ i, nodeTerm hDamp HDamp t (finRes i) (finiteNodes i) := by
  unfold finiteEnvelope
  rw [Fin.sum_univ_succ]
  simp only [ite_true, zero_add, Fin.succ_ne_zero, ite_false]
  let e : Fin 10 × Fin 2 ≃ Fin 20 := finProdFinEquiv
  have hd : ∀ i d, fSlot (e (i,d)).succ = i ∧ fKind (e (i,d)).succ = d := by
    unfold e
    decide +kernel
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two, (hd i 0).1, (hd i 0).2, (hd i 1).1, (hd i 1).2,
    radius_fin, mod_fin]
  exact pair_eq hDamp_pos _ _ _ _

def psiBox (f : Fin 3) (j : Fin 16) := box Data.psiData f j
def rawPsi (f : Fin 3) (j : Fin 16) :=
  if f = 2 then (magLam f j).mul (RI.sum fun i => nodeTermB f j (finRes i) (finiteNodes i))
  else ((magLam f j).mul (RI.sum fun a => nodeTermB f j a (tailFirst a))).mul
    ((RI.point 1).sub ((decB f j).pow 36)).invPos
theorem psi_checked (f : Fin 3) : ∀ j, psiBox f j = rawPsi f j := by
  fin_cases f <;> decide +kernel

theorem psiBox_finite (j : Fin 16) : (psiBox 2 j).Mem (finiteEnvelope (sample j)) := by
  rw [finite_eq, psi_checked, rawPsi, ite_eq_left rfl]
  exact RI.mem_mul (lam_mem 2 j) (RI.mem_sum fun i => term_mem 2 j (finRes i) (finiteNodes i))

lemma psi_tail (f : Fin 3) (h : f ≠ 2) (j : Fin 16) :
    (psiBox f j).Mem (tailEnvelope (kVal f) (sample j)) := by
  have hk : 0 < kVal f := by unfold kVal; split <;> first | exact hDamp_pos | exact HDamp_pos
  have hv : vVal f = hDamp := ite_eq_right h
  rw [tail_eq hk, psi_checked, rawPsi, ite_eq_right h, ← hv]
  refine mulDiv (RI.mem_mul (lam_mem f j) (RI.mem_sum fun a => term_mem f j a (tailFirst a)))
    (RI.mem_sub oneMem ?_) (wave_checks f j).2.2.2
  simpa only [Nat.cast_ofNat] using dec_mem f j 36

theorem psiBox_high (j : Fin 16) : (psiBox 0 j).Mem (tailEnvelope HDamp (sample j)) :=
  psi_tail 0 (by decide) j
theorem psiBox_low (j : Fin 16) : (psiBox 1 j).Mem (tailEnvelope hDamp (sample j)) :=
  psi_tail 1 (by decide) j

def magnitudeIndex (l : Fin 31) : Fin 16 := ⟨(l.val-15) + (15-l.val), by omega⟩
lemma sample_abs (l : Fin 31) : sample (magnitudeIndex l) = |freq l| := by
  unfold sample magnitudeIndex freq
  simp only [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 18), Nat.cast_add]
  by_cases h : l.val ≤ 15
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    norm_num
  · have hh : 15 ≤ l.val := by omega
    rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, add_zero, Nat.cast_sub hh,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hh))]
    norm_num

def fIdx (i : Fin 21) : Fin 23 := if i = 0 then 0 else ⟨i.val+1, by omega⟩

theorem column_finite (i : Fin 21) : column (fIdx i) = fWaves i := by
  have h : ∀ j, fIdx j ≠ 22 ∧
      ((fIdx j).val % 2 = 0 ↔ fKind j = 0) ∧
      (localNodes ⟨(fIdx j).val/2 % 11, by omega⟩ : ℤ) = LJMod36Operators.residue j := by
    decide +kernel
  funext l
  simp only [column, ite_eq_right (h i).1, (h i).2.1, (h i).2.2, fWaves]
  split <;> rfl

def dotB (i : Fin 23) (v : Fin 16 → RI) :=
  RI.sum fun l => (columnMagBox i l).mul (v (magnitudeIndex l))
lemma dot_mem (i : Fin 23) {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (dotB i v).Mem (atomCap (column i) M) := by
  apply RI.mem_sum
  intro l
  apply RI.mem_mul (columnMagBox_mem i l)
  rw [← sample_abs]
  exact h _

def finiteB (v : Fin 16 → RI) : RI :=
  ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => (dotB (fIdx i) v).lo),
   Finset.univ.sup' Finset.univ_nonempty (fun i => (dotB (fIdx i) v).hi)⟩

lemma finite_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (finiteB v).Mem (finiteCap M) := by
  have hf (i) : (dotB (fIdx i) v).Mem (atomCap (fWaves i) M) := by
    rw [← column_finite]
    exact dot_mem _ h
  constructor
  · obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => (dotB (fIdx i) v).lo)
    unfold finiteB
    dsimp only
    rw [e]
    exact (hf i).1.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => atomCap (fWaves j) M) hi) scale_pos.le)
  · obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => atomCap (fWaves i) M)
    rw [finiteCap,e]
    exact (hf i).2.trans (Int.cast_le.mpr (Finset.le_sup' (fun i => (dotB (fIdx i) v).hi) hi))

/- For the continuous tail columns we also check the mass of each band in
   the signed 31-frequency representation used by the analytic operators. -/
def cutB (l : Fin 31) (j : ℕ) := (freqB l).abs.imin (RI.rat j 18)
def massB (l : Fin 31) (d : Fin 2) (j : ℕ) :=
  if d = 0 then ((piBox.pow 2).mul
    ((((freqB l).abs.sub (cutB l j)).pow 2).sub
      (((freqB l).abs.sub (cutB l (j+1))).pow 2))).divNat 2
  else piBox.mul ((cutB l (j+1)).sub (cutB l j))

lemma mass_mem (l : Fin 31) (d : Fin 2) (j : ℕ) :
    (massB l d j).Mem (mass l d j) := by
  have ht := RI.mem_abs (freq_mem l)
  have hc (i : ℕ) : (cutB l i).Mem (cut l i) :=
    RI.mem_min ht (by simpa [band] using RI.mem_rat i 18 (by decide))
  unfold massB mass
  split
  · exact half_mem (RI.mem_mul (RI.mem_pow mem_piBox 2)
      (RI.mem_sub (RI.mem_pow (RI.mem_sub ht (hc _)) _) (RI.mem_pow (RI.mem_sub ht (hc _)) _)))
  · exact RI.mem_mul mem_piBox (RI.mem_sub (hc _) (hc _))

def bandWeightB (d : Fin 2) (j : Fin 15) :=
  RI.sum fun l => (columnMagBox 22 l).mul (massB l d j.val)
def bandB (d : Fin 2) (v : Fin 16 → RI) :=
  RI.sum fun j => (bandWeightB d j).mul (v j.succ)
def tailB (v : Fin 16 → RI) := (bandB 0 v).imax (bandB 1 v)

lemma band_mem (d : Fin 2) {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (bandB d v).Mem (bandCap d M) := by
  unfold bandCap
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply RI.mem_sum
  intro j
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  exact RI.mem_mul (RI.mem_sum fun l => RI.mem_mul (columnMagBox_mem 22 l) (mass_mem l d _)) (h j.succ)

lemma tail_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (tailB v).Mem (tailCap M) :=
  RI.mem_max (band_mem _ h) (band_mem _ h)

def weightMax (z : Fin 16 → ℝ) :=
  max (∑ j, wc j * z j) (∑ j, wd j * z j)
def weightMaxB (v : Fin 16 → RI) :=
  (RI.sum fun j => (wcBox j).mul (v j)).imax (RI.sum fun j => (wdBox j).mul (v j))
lemma weight_mem {z : Fin 16 → ℝ} {v : Fin 16 → RI} (h : ∀ j, (v j).Mem (z j)) :
    (weightMaxB v).Mem (weightMax z) :=
  RI.mem_max (RI.mem_sum fun j => RI.mem_mul (wcBox_mem _) (h j))
    (RI.mem_sum fun j => RI.mem_mul (wdBox_mem _) (h j))

def normB_disc := weightMax (fun j => finiteEnvelope (sample j))
/-- The diagnostic matrix includes the derivative at the origin even though
    that column is absent from the 21-dimensional unknown. -/
def allFinite (M : ℝ → ℝ) := max (finiteCap M) (atomCap (column 1) M)
def allFiniteB (v : Fin 16 → RI) := (finiteB v).imax (dotB 1 v)
lemma allFinite_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (allFiniteB v).Mem (allFinite M) :=
  RI.mem_max (finite_mem h) (dot_mem 1 h)
def normC_disc := allFinite (tailEnvelope HDamp)
def normA_disc := repCap
def normD_disc := weightMax (fun j => tailEnvelope hDamp (sample j))
def normKTV_disc := atomCap fourierCoeff (tailEnvelope hDamp)
def normW_disc := weightMax (fun _ => 1)

theorem normB_disc_le : normB_disc ≤ 335 := by
  simpa only [normB_disc, Nat.cast_ofNat, Nat.cast_one, div_one] using
    atMost (weight_mem psiBox_finite) 335 1 (by decide) (by decide +kernel)
theorem normD_disc_le : normD_disc ≤ 23 / 10^9 := by
  simpa only [normD_disc,Nat.cast_ofNat] using
    atPow (weight_mem psiBox_low) 23 9 (by decide +kernel)
theorem normW_disc_le : normW_disc ≤ 119 := by
  have hm : (weightMaxB (fun _ => RI.point 1)).Mem normW_disc :=
    weight_mem (fun _ => oneMem)
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
    atMost hm 119 1 (by decide) (by decide +kernel)
theorem normA_disc_le : normA_disc ≤ 244473 / 10^15 := by
  have he := RI.mem_mul mem_piBox (RI.mem_sub HBox_mem hBox_mem)
  have hx := smallExp (RI.mem_mul (show (RI.point 36).Mem 36 by simpa using RI.mem_point 36)
    he) (by decide +kernel)
  have hm := mulDiv (RI.mem_add oneMem he) (RI.mem_sub hx oneMem) (by decide +kernel)
  simpa only [normA_disc,repCap,eta,Nat.cast_ofNat] using
    atPow hm 244473 15 (by decide +kernel)
theorem normKTV_disc_le : normKTV_disc ≤ 127 / 10^9 := by
  have h : (dotB 22 (psiBox 1)).Mem normKTV_disc := dot_mem 22 psiBox_low
  simpa only [Nat.cast_ofNat] using
    atPow h 127 9 (by decide +kernel)
theorem normC_disc_le : normC_disc ≤ 7 / 10^15 := by
  have h : (allFiniteB (psiBox 0)).Mem normC_disc := allFinite_mem psiBox_high
  simpa only [Nat.cast_ofNat] using
    atPow h 7 15 (by decide +kernel)

theorem band_checks : (tailB (psiBox 2)).hi ≤ scale * 335 ∧
    (tailB (psiBox 1)).hi * 10^9 ≤ scale * 23 := by decide +kernel

theorem B_cap_le : B_cap ≤ bB := by
  have h : (tailB (psiBox 2)).Mem B_cap := tail_mem psiBox_finite
  simpa [bB] using atMost h 335 1 (by decide) (by simpa using band_checks.1)
theorem D_cap_le : D_cap ≤ delta := by
  have h : (tailB (psiBox 1)).Mem D_cap := tail_mem psiBox_low
  simpa only [delta,Nat.cast_ofNat] using
    atPow h 23 9 band_checks.2

/- Half second derivatives at the six endpoints. -/
def levelNum (i : Fin 6) : ℕ := ![0,2,4,24,29,46] i
def level (i : Fin 6) : ℝ := levelNum i / 2
def levelB (i : Fin 6) := RI.rat (levelNum i) 2
lemma level_mem (i : Fin 6) : (levelB i).Mem (level i) := by
  simpa only [levelB,level,Nat.cast_ofNat,Int.cast_natCast] using RI.mem_rat (levelNum i) 2 (by decide)

def directMag (j : Fin 16) := box Data.directNorm 0 j
def directCurveB (i : Fin 6) (j : Fin 16) := box Data.da i j
def dualCurveB (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  box (if f = 0 then Data.db else Data.hat) i j
def dualArg (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  (wavesBox f j).rate.re.mul (levelB i)
def directArg (i : Fin 6) (j : Fin 16) := (wavesHighBox j).direct.re.mul (levelB i)
abbrev DualCheck (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  (dualArg f i j).abs.hi ≤ scale*512 ∧
    dualCurveB f i j = (((magRate f j).pow 2).mul (magLam f j)).mul (expBox (dualArg f i j) 12)
theorem curves_checked (i : Fin 6) : ∀ j, DualCheck 0 i j ∧ DualCheck 1 i j ∧
    NormCheck (wavesHighBox j).direct (directMag j) ∧
    (directArg i j).abs.hi ≤ scale*512 ∧
    directCurveB i j = ((directMag j).pow 2).mul (expBox (directArg i j) 12) := by
  fin_cases i <;> decide +kernel

lemma direct_curve (i : Fin 6) (j : Fin 16) :
    (directCurveB i j).Mem (phaseHat HDamp (level i) (sample j)) := by
  obtain ⟨_,_,hn,hb,he⟩ := curves_checked i j
  rw [he]
  have h := (wavesHighBox_mem j).2.2.2.2
  have hm := RI.mem_mul (RI.mem_pow (normMem h hn) 2)
    (smallExp (RI.mem_mul h.1 (level_mem i)) hb)
  rw [Complex.sq_norm, Complex.normSq_apply] at hm
  simpa only [directArg,directZ,phaseHat,weight,sq] using hm

lemma dual_curve (f : Fin 3) (hf : f = 0 ∨ f = 1) (i : Fin 6) (j : Fin 16) :
    (dualCurveB f i j).Mem (dualHat (kVal f) (level i) (sample j)) := by
  have hk : 0 < kVal f := by unfold kVal; split <;> first | exact hDamp_pos | exact HDamp_pos
  have hv : vVal f = hDamp := by rcases hf with rfl|rfl <;> rfl
  have hc : 0 ≤ 4/3 - 2*kVal f*hDamp := by
    rcases hf with rfl|rfl <;> norm_num [kVal,hDamp,HDamp]
  have hp : 0 ≤ LJMod36Operators.shift (kVal f) hDamp (Xwave (kVal f) (sample j)) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc (Xwave_pos hk _).le)
  have h : DualCheck f i j := by
    rcases hf with rfl | rfl
    · exact (curves_checked i j).1
    · exact (curves_checked i j).2.1
  rw [h.2]
  have hm := RI.mem_mul (RI.mem_mul (RI.mem_pow (rate_mem f j) 2) (lam_mem f j))
    (smallExp (RI.mem_mul (wavesBox_mem f j).2.2.2.1.1 (level_mem i)) h.1)
  rw [hv,rate_re,rateZ,zeta_norm hk,lambda_norm hk,speed,mul_pow,Real.sq_sqrt hp] at hm
  exact hm

def L_disc (s : ℝ) := (allFinite (phaseHat HDamp s) + allFinite (dualHat HDamp s)) / 2
theorem L_le_disc (s : ℝ) : L s ≤ L_disc s :=
  div_le_div_of_nonneg_right (add_le_add (le_max_left _ _) (le_max_left _ _)) (by norm_num)
def T_disc := T
def Vhat_disc := Vhat
def lB (i : Fin 6) := ((allFiniteB (directCurveB i)).add (allFiniteB (dualCurveB 0 i))).divNat 2
def vhatB (i : Fin 6) := (dotB 22 (dualCurveB 1 i)).divNat 2

lemma l_mem (i : Fin 6) : (lB i).Mem (L_disc (level i)) :=
  half_mem (RI.mem_add (allFinite_mem (M := phaseHat HDamp (level i)) (direct_curve i))
    (allFinite_mem (M := dualHat HDamp (level i)) (dual_curve 0 (.inl rfl) i)))

lemma vhat_mem (i : Fin 6) : (vhatB i).Mem (Vhat_disc (level i)) :=
  half_mem (dot_mem 22 (M := dualHat hDamp (level i)) (dual_curve 1 (.inr rfl) i))

lemma constant_band (d : Fin 2) (x : ℝ) :
    bandCap d (fun _ => x) = bandCap d (fun _ => 1) * x := by
  unfold bandCap
  simp_rw [mul_one, ← Finset.sum_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

def totalB := RI.rat 118906513 (10^6)
theorem signed_weight_check : ∀ d : Fin 2,
    0 ≤ (bandB d (fun _ => RI.point 1)).lo ∧
    (bandB d (fun _ => RI.point 1)).hi ≤ totalB.hi := by decide +kernel
def totalWeight : RI := ⟨0,totalB.hi⟩
lemma constant_tail {a : RI} {x : ℝ} (h : a.Mem x) :
    (totalWeight.mul a).Mem (tailCap (fun _ => x)) := by
  have h' (d) : totalWeight.Mem (bandCap d (fun _ => 1)) :=
    RI.mem_of_subset (band_mem (M := fun _ => 1) (v := fun _ => RI.point 1) d (fun _ => oneMem))
      (signed_weight_check d).1 (signed_weight_check d).2
  unfold tailCap
  rw [constant_band,constant_band 1]
  have hm := RI.mem_max (RI.mem_mul (h' 0) h) (RI.mem_mul (h' 1) h)
  simpa only [RI.imax,max_self] using hm

def peakIdx (i : Fin 6) : Fin 16 := if i = 0 then 0 else 15
def tB (i : Fin 6) :=
  ((totalWeight.mul ((piBox.mul (RI.rat 5 6)).pow 2)).add
    (totalWeight.mul (dualCurveB 1 i (peakIdx i)))).divNat 2

lemma t_mem (i : Fin 6) : (tB i).Mem (T_disc (level i)) := by
  have h : sample (peakIdx i) = (if level i = 0 then 0 else 5/6) := by
    fin_cases i <;> norm_num [sample,peakIdx,level,levelNum]
  have hd : (dualCurveB 1 i (peakIdx i)).Mem (peak (level i)) := by
    rw [peak, ← h]
    exact dual_curve 1 (.inr rfl) i _
  exact half_mem (RI.mem_add
    (constant_tail (RI.mem_pow (RI.mem_mul mem_piBox (by simpa using RI.mem_rat 5 6 (by decide))) 2))
    (constant_tail hd))

def lNum : Fin 6 → ℕ := ![1498,4502,1373,22,46,22]
def lDen : Fin 6 → ℕ := ![1,100,100,1000,10000,1000000]
def tNum : Fin 6 → ℕ := ![25971,1137,773,408,408,408]
theorem level_checks (i : Fin 6) : 0 < lDen i ∧
    (lB i).hi * lDen i ≤ scale * lNum i ∧ (tB i).hi ≤ scale * tNum i := by
  fin_cases i <;> decide +kernel

lemma level_bounds (i : Fin 6) :
    L_disc (level i) ≤ finiteColumn (level i) ∧ T_disc (level i) ≤ LJMod36AtomicCert.tailColumn (level i) := by
  obtain ⟨hp,hl,ht⟩ := level_checks i
  have he : ((lNum i : ℝ)/lDen i = finiteColumn (level i)) ∧
      (tNum i : ℝ)/1 = LJMod36AtomicCert.tailColumn (level i) := by
    fin_cases i <;> norm_num [lNum,lDen,tNum,level,levelNum,finiteColumn,LJMod36AtomicCert.tailColumn]
  rw [← he.1, ← he.2]
  exact ⟨atMost (l_mem i) _ _ hp hl,
    by simpa only [Nat.cast_one] using atMost (t_mem i) (tNum i) 1 (by decide) (by simpa using ht)⟩

theorem curvature_envelopes (s : ℝ) (hs : s ∈ levels) :
    L_disc s ≤ finiteColumn s ∧ T_disc s ≤ LJMod36AtomicCert.tailColumn s := by
  have h : ∃ i, s = level i := by
    simp only [levels, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num [level, levelNum]⟩
    · exact ⟨1, by norm_num [level, levelNum]⟩
    · exact ⟨2, by norm_num [level, levelNum]⟩
    · exact ⟨3, by norm_num [level, levelNum]⟩
    · exact ⟨4, by norm_num [level, levelNum]⟩
    · exact ⟨5, by norm_num [level, levelNum]⟩
  obtain ⟨i,rfl⟩ := h
  exact level_bounds i

theorem L_disc_le (s : ℝ) (hs : s ∈ levels) : L_disc s ≤ finiteColumn s :=
  (curvature_envelopes s hs).1
theorem T_disc_le (s : ℝ) (hs : s ∈ levels) : T_disc s ≤ LJMod36AtomicCert.tailColumn s :=
  (curvature_envelopes s hs).2

theorem Vhat_disc_initial : Vhat_disc 0 ≤ 13523 ∧ Vhat_disc 1 ≤ 151 ∧
    Vhat_disc 2 ≤ 31 ∧ Vhat_disc 12 ≤ 73/10000 := by
  have h0 := atMost (vhat_mem 0) 13523 1 (by decide) (by decide +kernel)
  have h1 := atMost (vhat_mem 1) 151 1 (by decide) (by decide +kernel)
  have h2 := atMost (vhat_mem 2) 31 1 (by decide) (by decide +kernel)
  have h3 := atMost (vhat_mem 3) 73 10000 (by decide) (by decide +kernel)
  norm_num [level, levelNum] at h0 h1 h2 h3 ⊢
  exact ⟨h0,h1,h2,h3⟩

theorem Vhat_disc_first : Vhat_disc (29/2) ≤ 13/10000 := by
  have he : level 4 = 29/2 := by norm_num [level,levelNum]
  rw [← he]
  simpa only [Nat.cast_ofNat] using atMost (vhat_mem 4) 13 10000 (by decide) (by decide +kernel)
theorem Vhat_disc_last : Vhat_disc 23 ≤ 4/10^6 := by
  have he : level 5 = 23 := by norm_num [level,levelNum]
  rw [← he]
  simpa only [Nat.cast_ofNat] using atPow (vhat_mem 5) 4 6 (by decide +kernel)

/- Positive first periods include all fifteen residues. The common majorant
   uses the seventh positive moment for every lower power on [1,∞). -/
lemma scale_eq : LJMod36Operators.cScale = cScale := by
  unfold LJMod36Operators.cScale cScale tStar bGeom
  rw [div_div_eq_mul_div, mul_div_assoc]

lemma pos_moment (n : ℕ) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    weightedMoment v n s =
      Real.exp ((Real.pi*v-cScale)*s) * vs n (cScale*s) := by
  rw [weightedMoment,scale_eq,moment_nat n (mul_pos cScale_pos hs),weight,
    ← mul_assoc,← Real.exp_add,sub_mul,sub_eq_add_neg]

lemma neg_moment (n : ℕ) (v s : ℝ) :
    weightedMoment v (-(n:ℤ)) s =
      Real.exp ((Real.pi*v-cScale)*s) * scaledExpInt n (cScale*s) := by
  rw [weightedMoment,scale_eq,moment_neg,weight,← mul_assoc,← Real.exp_add,sub_mul,sub_eq_add_neg]
  rfl

def decayB := cScaleBox.sub (piBox.mul hBox)
lemma decay_mem : decayB.Mem decay := by
  rw [decay,scale_eq]
  exact RI.mem_sub cScaleBox_mem (RI.mem_mul mem_piBox hBox_mem)

def physB (s : RI) :=
  (CposBox.abs.add CnegBox.abs).mul
    ((expBox (decayB.neg.mul s) 12).mul (vsBox 7 (cScaleBox.mul s)))
abbrev PhysCheck (s : RI) :=
  0 < (cScaleBox.mul s).lo ∧ (decayB.neg.mul s).abs.hi ≤ scale*512

lemma phys_mem {a : RI} {s : ℝ} (ha : a.Mem s) (hs : 0 < s) (hc : PhysCheck a) :
    (physB a).Mem (physicalCap CposVal CnegVal s) := by
  have hw := smallExp (RI.mem_mul (RI.mem_neg decay_mem) ha) hc.2
  rw [decay,scale_eq,neg_sub] at hw
  have h7 := pos_moment 7 hDamp hs
  norm_num only [Nat.cast_ofNat] at h7
  rw [physicalCap, h7]
  exact RI.mem_mul (RI.mem_add (RI.mem_abs CposBox_mem) (RI.mem_abs CnegBox_mem))
    (RI.mem_mul hw (vsBox_mem 7 (RI.mem_mul cScaleBox_mem ha) hc.1))

def VW_curv_majorant := physCurvature CposVal CnegVal
def VW_curv_box (s : RI) :=
  ((((piBox.mul hBox).add cScaleBox).pow 2).mul (physB s)).divNat 2
lemma vw_mem {a : RI} {s : ℝ} (ha : a.Mem s) (hs : 0 < s) (hc : PhysCheck a) :
    (VW_curv_box a).Mem (VW_curv_majorant s) := by
  rw [VW_curv_majorant,physCurvature,scale_eq]
  exact half_mem (RI.mem_mul (RI.mem_pow (RI.mem_add (RI.mem_mul mem_piBox hBox_mem)
    cScaleBox_mem) 2) (phys_mem ha hs hc))

theorem VW_curv_majorant_first : VW_curv_majorant (29/2) ≤ 1/10^14 := by
  have h : (RI.rat 29 2).Mem (29/2) := by simpa using RI.mem_rat 29 2 (by decide)
  simpa only [Nat.cast_one] using atPow (vw_mem h (by norm_num) (by decide +kernel))
    1 14 (by decide +kernel)
theorem VW_curv_majorant_last : VW_curv_majorant 23 ≤ 1/10^20 := by
  have h : (RI.point 23).Mem 23 := by simpa using RI.mem_point 23
  simpa only [Nat.cast_one] using atPow (vw_mem h (by norm_num) (by decide +kernel))
    1 20 (by decide +kernel)

def periodB := (RI.point 1).sub (expBox (decayB.neg.mul (RI.point 36)) 12)
lemma period_mem : periodB.Mem (1 - Real.exp (-decay*36)) :=
  RI.mem_sub oneMem (smallExp (RI.mem_mul (RI.mem_neg decay_mem)
    (by simpa using RI.mem_point 36)) (by decide +kernel))

def rowCapB (a : Fin 15) :=
  (((RI.point 1).add (((piBox.mul hBox).add cScaleBox).add (DBox a).abs)).mul
    (QBox a).invPos).mul (physB (RI.point (tailFirst a)))

theorem phys_checks : ∀ a, 0 < tailFirst a ∧ PhysCheck (RI.point (tailFirst a)) := by
  decide +kernel

lemma capRow (a : Fin 15) :
    (rowCapB a).Mem (physRowCap CposVal CnegVal (resIdx a) 0 +
      physRowCap CposVal CnegVal (resIdx a) 1) := by
  simp only [physRowCap,ite_true,one_ne_zero,ite_false,← add_mul,← add_div,scale_eq,
    ← first_eq, Int.cast_natCast]
  exact RI.mem_mul (mulDiv (RI.mem_add oneMem
    (RI.mem_add (RI.mem_add (RI.mem_mul mem_piBox hBox_mem) cScaleBox_mem)
      (RI.mem_abs (DBox_mem a)))) (QBox_mem a) (QBox_pos a))
    (phys_mem (natMem _) (by exact_mod_cast (phys_checks a).1) (phys_checks a).2)

def YcapBox := (RI.point 2).mul ((RI.sum rowCapB).mul periodB.invPos)
theorem YcapBox_mem : YcapBox.Mem (2 * Y_cap CposVal CnegVal) := by
  unfold Y_cap seriesCap
  rw [← Equiv.sum_comp resEquiv]
  exact RI.mem_mul twoMem (mulDiv (RI.mem_sum capRow) period_mem (by decide +kernel))

theorem Y_cap_le : 2 * Y_cap CposVal CnegVal ≤ YT_sum := by
  simpa only [YT_sum,Nat.cast_one] using atPow YcapBox_mem 1 25 (by decide +kernel)

/- Separate positive moments, starting at the very first tail period. -/
def tailSteps (a : Fin 15) := if tailFirst a < 28 then 1 else 0
def tx (a : Fin 15) := cScaleBox.mul (RI.point (tailFirst a))
def te (a : Fin 15) (n : ℕ) := scaledExpIntBox n (tailSteps a) (tx a)
theorem tail_ready : ∀ a, 100*scale ≤ 2^tailSteps a * (tx a).lo ∧
    (tailSteps a = 0 ∨ 2^tailSteps a * (tx a).hi ≤ 200*scale) := by decide +kernel
lemma te_mem (a : Fin 15) {n : ℕ} (hn : 0 < n) :
    (te a n).Mem (scaledExpInt n (cScale*tailFirst a)) := by
  have ha : (tx a).Mem (cScale * tailFirst a) := RI.mem_mul cScaleBox_mem (natMem _)
  have hl : 100 * (scale:ℝ) ≤ (2:ℝ)^tailSteps a * (tx a).lo := by
    exact_mod_cast (tail_ready a).1
  apply mem_scaledExpIntBox hn _ ha (RI.pos_of_lo_pos ha (phys_checks a).2.1)
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith only [hl,mul_le_mul_of_nonneg_left ha.1 (by positivity : (0:ℝ) ≤ 2^tailSteps a)]
  · rcases (tail_ready a).2 with h|h
    · exact .inl h
    right
    have hu : (2:ℝ)^tailSteps a * (tx a).hi ≤ 200 * (scale:ℝ) := by exact_mod_cast h
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith only [hu,mul_le_mul_of_nonneg_left ha.2 (by positivity : (0:ℝ) ≤ 2^tailSteps a)]

def positiveMoment (x y : ℝ) := CposVal*x + CnegVal*y
def posB (a b : RI) := (CposBox.mul a).add (CnegBox.mul b)
lemma pos_mem {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (posB a b).Mem (positiveMoment x y) :=
  RI.mem_add (RI.mem_mul CposBox_mem ha) (RI.mem_mul CnegBox_mem hb)

def absJet (a : Fin 15) (p q : ℝ) :=
  Real.exp (-decay * tailFirst a) * ((1+|D (residue a)| + Real.pi*hDamp)*p + cScale*q) /
    Q (residue a)
def absJetB (a : Fin 15) (p q : RI) :=
  ((expBox (decayB.neg.mul (RI.point (tailFirst a))) 12).mul
    (((((RI.point 1).add (DBox a).abs).add (piBox.mul hBox)).mul p).add
      (cScaleBox.mul q))).mul (QBox a).invPos

lemma abs_mem (a : Fin 15) {p q : RI} {x y : ℝ} (hp : p.Mem x) (hq : q.Mem y) :
    (absJetB a p q).Mem (absJet a x y) :=
  mulDiv (RI.mem_mul (smallExp (RI.mem_mul (RI.mem_neg decay_mem) (natMem _))
    (phys_checks a).2.2) (RI.mem_add (RI.mem_mul
      (RI.mem_add (RI.mem_add oneMem (RI.mem_abs (DBox_mem _)))
        (RI.mem_mul mem_piBox hBox_mem)) hp) (RI.mem_mul cScaleBox_mem hq)))
    (QBox_mem _) (QBox_pos _)

def firstTarget (a : Fin 15) :=
  let x := cScale*tailFirst a
  absJet a (positiveMoment (vs 5 x) (vs 2 x)) (positiveMoment (vs 6 x) (vs 3 x)) +
    absJet a (positiveMoment (scaledExpInt 6 x) (scaledExpInt 3 x))
      (positiveMoment (scaledExpInt 5 x) (scaledExpInt 2 x))
def firstTargetB (a : Fin 15) :=
  let v := fun n => vsBox n (tx a)
  (absJetB a (posB (v 5) (v 2)) (posB (v 6) (v 3))).add
    (absJetB a (posB (te a 6) (te a 3)) (posB (te a 5) (te a 2)))

def YT_majorant := (∑ a, firstTarget a) / (1 - Real.exp (-decay*36))
def YTBox := (RI.sum firstTargetB).mul periodB.invPos
theorem YTBox_mem : YTBox.Mem YT_majorant := by
  apply mulDiv _ period_mem (by decide +kernel)
  apply RI.mem_sum
  intro a
  have hv := fun n => vsBox_mem n (RI.mem_mul cScaleBox_mem (natMem (tailFirst a)))
    (phys_checks a).2.1
  exact RI.mem_add (abs_mem a (pos_mem (hv 5) (hv 2)) (pos_mem (hv 6) (hv 3)))
    (abs_mem a (pos_mem (te_mem a (by decide : 0 < 6)) (te_mem a (by decide : 0 < 3)))
      (pos_mem (te_mem a (by decide : 0 < 5)) (te_mem a (by decide : 0 < 2))))

theorem YTBox_val : YTBox = ⟨179036850841746989817,179036850841746990015⟩ := by
  decide +kernel
theorem YT_majorant_le : YT_majorant ≤ 1 / 10^25 :=
  (atPow YTBox_mem 122502 33 (by rw [YTBox_val]; decide +kernel)).trans (by norm_num)

/- Identify the numerical matrix with the analytic finite map. -/
theorem slot_eq : ∀ i : Fin 20, fSlot i.succ = slot i ∧
    (fKind i.succ = 0 ↔ isValue i) ∧ fIdx i.succ = finiteIndex i := by decide +kernel

theorem project_eq (b : Fin 2) (hb : 0 < source b) (i : Fin 20) (j : Fin 23) :
    finiteMap (source b) hb (atomSpectral (column j)) i.succ = project b i j := by
  change -(atomSpectral (column j) (fRows (source b) hb i.succ)).re = _
  simp only [project, fRows, Fin.succ_ne_zero, ite_false, (slot_eq i).1,
    rowWave, (slot_eq i).2.1, radius_fin, theta, drift, mod_fin, map_smul, smul_eq_mul,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul, ← mul_neg]
  congr 1
  rw [atomSpectral_apply,Complex.re_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [rowWeight]
  split <;> simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, transformedFunction_apply, Complex.ofReal_natCast, ← Complex.neg_re]
  · congr 1
    ring
  · change (-(column j l * (transformedWave (source b) HDamp (freq l) (finiteNodes (slot i)) *
      rateZ (source b) HDamp (freq l) - _))).re = _
    congr 1
    ring

theorem f_apply (u : FiniteSpace) (i : Fin 20) :
    finiteMap HDamp HDamp_pos (fSpec u) i.succ =
      ∑ j : Fin 21, u j * project 0 i (fIdx j) := by
  change -(fSpec u (fRows HDamp HDamp_pos i.succ)).re = _
  rw [fSpec_apply, sum_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← project_eq 0 HDamp_pos, column_finite]
  change -(((u j:ℂ) • fColumn j) (fRows HDamp HDamp_pos i.succ)).re =
    u j * -(fColumn j (fRows HDamp HDamp_pos i.succ)).re
  rw [smul_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_neg]

theorem R_op_row (u : FiniteSpace) (i : Fin 20) :
    R_op u i.succ = (R20 *ᵥ fun j : Fin 20 => u j.succ) i := by
  change finiteMap HDamp HDamp_pos (fSpec (removeOrigin u)) i.succ = _
  rw [f_apply, Fin.sum_univ_succ, removeOrigin_apply]
  have h0 : (u - origin (u 0)) 0 = 0 := by simp [origin]
  rw [h0,zero_mul,zero_add,Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (u - origin (u 0)) j.succ = u j.succ := by simp [origin]
  rw [h,(slot_eq j).2.2]
  exact mul_comm _ _

theorem R_op_eq : R_op = l1Op R21 := by
  ext u j
  change R_op u j = (R21 *ᵥ WithLp.ofLp u) j
  cases j using Fin.cases with
  | zero => simp [R_op_zero,R21,block,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  | succ i => rw [R_op_row]; simp [R21,block,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem R0_row (c : ℝ) (i : Fin 20) :
    LJMod36Operators.R0 c i.succ = C0Val * R0 i 0 + c * R0 i 2 := by
  change finiteMap HDamp HDamp_pos (fSpec (origin C0Val)) i.succ +
    c * finiteMap hDamp hDamp_pos spectralPCLM i.succ = _
  have he : finiteMap hDamp hDamp_pos spectralPCLM i.succ = R0 i 2 := by
    rw [spectralP_eq_atom]
    exact project_eq 1 hDamp_pos i 22
  rw [f_apply, he, Fin.sum_univ_succ]
  simp [origin]
  exact Or.inl rfl

lemma target_finite (i : Fin 20) (p q : ℤ) (x y : ℝ)
    (hx : target CposVal CnegVal p q HDamp (finiteNodes (slot i)) =
      Real.exp ((Real.pi*HDamp-cScale)*finiteNodes (slot i)) * x)
    (hy : target CposVal CnegVal (p+1) (q+1) HDamp (finiteNodes (slot i)) =
      Real.exp ((Real.pi*HDamp-cScale)*finiteNodes (slot i)) * y) :
    finiteTarget (target CposVal CnegVal p q HDamp) i.succ = jetCoord i x y := by
  have h := (target_hasDerivAt CposVal CnegVal p q HDamp (radius_pos (fNode (slot i)))).deriv
  rw [radius_fin, hx, hy, scale_eq] at h
  simp only [finiteTarget,WithLp.ofLp_toLp,Fin.succ_ne_zero,ite_false,(slot_eq i).1,
    jet,hermite, (slot_eq i).2.1, drift, theta, mod_fin, radius_fin, hx, h, jetCoord]
  split <;> ring

theorem y1_eq (i : Fin 20) :
    finiteTarget (target CposVal CnegVal 5 2 HDamp) i.succ = y1_fin i := by
  have hs : 0 < (finiteNodes (slot i) : ℝ) := by rw [← radius_fin]; exact radius_pos _
  apply target_finite
  · unfold target signedMoment xNode
    have ha := pos_moment 5 HDamp hs
    have hb := pos_moment 2 HDamp hs
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring
  · unfold target signedMoment xNode
    have ha := pos_moment 6 HDamp hs
    have hb := pos_moment 3 HDamp hs
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring

end
end LJOperatorNumericCert
