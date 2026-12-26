module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common.Part1

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open Filter Set MeasureTheory LJKernelIV LJMod36AtomicCert LJMod36Spectral LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos
open scoped Topology ComplexConjugate

namespace LJBoxCerts

/-! The real part permits pairing opposite frequencies *after* taking the
finite linear combination. No symmetry of the interval endpoints is needed. -/


theorem evalVShortJetBox_mem {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalVShortJetBox r) vMix s := by
  apply shortJet_mem hs hb
  intro i _
  have h := vsBox_mem (RI.mem_mul cScaleBox_mem hs) hx
  exact mix_mem (h (5+i)) (h (2+i))

theorem evalWShortJetBox_mem (steps : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 < (cScaleBox.mul r).lo) :
    ShortJetMem (evalWShortJetBox steps r) wMix s := by
  apply shortJet_mem hs hb
  intro i hi
  have h (n : ℕ) (hn : 0 < n) := scaledRange_mem hn steps
    (RI.mem_mul cScaleBox_mem hs) hx.le (fun _ => by omega)
  exact mix_mem (h (6-i) (by omega)) (h (3-i) (by omega))

theorem evalWShortDerivBox_mem (steps : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : |s| ≤ 16) (hx : 0 ≤ (cScaleBox.mul r).lo) :
    (evalWShortDerivBox steps r).Mem (shortD wMix 0 s) := by
  have h (n : ℕ) (hn : 2 ≤ n) := scaledRange_mem (n := n) (by omega) steps
    (RI.mem_mul cScaleBox_mem hs) hx (fun _ => hn)
  have hm (i : ℕ) (hi : i ≤ 1) :
      (shortBox r (wMixBox steps r) i).Mem (short wMix i s) := by
    apply shortBox_mem hs hb
    exact mix_mem (h (6-i) (by omega)) (h (3-i) (by omega))
  exact RI.mem_sub (RI.mem_mul ph_mem (hm 0 (by decide)))
    (RI.mem_mul cScaleBox_mem (hm 1 (by decide)))



/-! Damped waves on the real axis. Reducing the angle uses only integer
arithmetic. A failed reduction gives the unit square as a safe enclosure. -/
noncomputable def dampK (high : Bool) : ℝ := if high then HDamp else hDamp
def dampBox (high : Bool) := if high then bigHBox else hBox
def tBox (j : Fin 16) := RI.rat j.val 18
def denBox (high : Bool) (j : Fin 16) := ((dampBox high).pow 2).add ((tBox j).pow 2)
def xBox (high : Bool) (j : Fin 16) := (RI.rat 4 3).mul (denBox high j).invPos

def rateBox (high out : Bool) (j : Fin 16) : CI :=
  let k := dampBox high
  let t := tBox j
  let ip := CI.imag.mul (.ofReal piBox)
  if out then
    let x := xBox high j
    ip.mul (((CI.ofReal t).neg.mul (.ofReal x)).add
      (CI.imag.mul (.ofReal ((k.mul x).sub hBox))))
  else (CI.ofReal (piBox.mul (hBox.sub k))).add (ip.mul (.ofReal t))

def factorBox (high out : Bool) (j : Fin 16) : CI :=
  if out then
    ((CI.ofReal (dampBox high)).add (CI.imag.mul (.ofReal (tBox j)))).mul
      (.ofReal (bGeomBox.mul (denBox high j)).invPos)
  else CI.point 1

theorem k_mem (high : Bool) : (dampBox high).Mem (dampK high) := by
  cases high
  · exact h_mem
  · exact bigH_mem

theorem t_mem (j : Fin 16) : (tBox j).Mem (tFreq j) := by
  simpa [tBox, tFreq] using RI.mem_rat (j.val:ℤ) 18 (by decide)

theorem den_mem (high : Bool) (j : Fin 16) :
    (denBox high j).Mem (waveDen (dampK high) (tFreq j)) :=
  RI.mem_add (RI.mem_pow (k_mem high) 2) (RI.mem_pow (t_mem j) 2)

theorem den_pos : ∀ high j, 0 < (denBox high j).lo ∧
    0 < (bGeomBox.mul (denBox high j)).lo := by decide +kernel

theorem rateBox_mem (high out : Bool) (j : Fin 16) :
    (rateBox high out j).Mem (rate (dampK high) out (tFreq j)) := by
  have hx : (xBox high j).Mem (Xwave (dampK high) (tFreq j)) := by
    rw [Xwave, div_eq_mul_inv (4/3:ℝ)]
    exact RI.mem_mul (by simpa using RI.mem_rat 4 3 (by decide))
      (RI.mem_invPos (den_mem _ _) (den_pos high j).1)
  have hip := CI.mem_mul CI.mem_imag (CI.mem_ofReal mem_piBox)
  cases out
  · exact CI.mem_add (CI.mem_ofReal (RI.mem_mul mem_piBox (RI.mem_sub h_mem (k_mem high))))
      (CI.mem_mul hip (CI.mem_ofReal (t_mem j)))
  · exact CI.mem_mul hip (CI.mem_add
      (CI.mem_mul (CI.mem_neg (CI.mem_ofReal (t_mem j))) (CI.mem_ofReal hx))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (RI.mem_sub (RI.mem_mul (k_mem high) hx) h_mem))))

theorem factorBox_mem (high out : Bool) (j : Fin 16) :
    (factorBox high out j).Mem (factor (dampK high) out (tFreq j)) := by
  cases out
  · simpa [factorBox, factor] using CI.mem_point 1
  · simp only [factor, ite_true, lambda, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact CI.mem_mul (CI.mem_add (CI.mem_ofReal (k_mem high))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (t_mem j))))
      (CI.mem_ofReal (RI.mem_invPos (RI.mem_mul bGeomBox_mem (den_mem high j))
        (den_pos high j).2))

def cisReduced (x : RI) : CI :=
  let q := (x.lo + x.hi + 2*piBox.lo) / (4*piBox.lo)
  if (reduced x q).abs.hi ≤ 4 * scale then cisBox x q
  else ⟨⟨-scale, scale⟩, ⟨-scale, scale⟩⟩

theorem cisReduced_mem {x : RI} {t : ℝ} (ht : x.Mem t) :
    (cisReduced x).Mem (Complex.exp (Complex.I * t)) := by
  unfold cisReduced
  dsimp only
  split
  · rename_i h
    apply mem_cisBox ht
    have hh (q : ℤ) : (reduced x q).Mem (t - 2*q*Real.pi) := by
      simpa [reduced] using RI.mem_sub ht (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
    exact_mod_cast abs_limit (n := 4) (hh _) h
  · have hu {z : ℝ} (hz : |z| ≤ 1) : (RI.mk (-scale) scale).Mem z := by
      have ha := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 scale_pos.le
      have hb := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 scale_pos.le
      simpa [RI.Mem] using And.intro ha hb
    rw [mul_comm Complex.I]
    exact ⟨hu (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.abs_cos_le_one _),
      hu (by rw [Complex.exp_ofReal_mul_I_im]; exact Real.abs_sin_le_one _)⟩

theorem rate_limit : ∀ high out j, (rateBox high out j).re.abs.hi ≤ 16 * scale := by
  decide +kernel

def carrierBox (high out : Bool) (r : RI) (j : Fin 16) : CI :=
  let z := rateBox high out j
  (factorBox high out j).mul
    ((CI.ofReal (expBox (z.re.mul r) 11)).mul (cisReduced (z.im.mul r)))

theorem carrierBox_mem (high out : Bool) (j : Fin 16) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (carrierBox high out r j).Mem (carrier (dampK high) out s (tFreq j)) := by
  let z := rate (dampK high) out (tFreq j)
  have hz := rateBox_mem high out j
  have hr : |z.re| ≤ (16:ℕ) := abs_limit hz.1 (rate_limit high out j)
  have he : Complex.exp (z*s) =
      (Real.exp (z.re*s) : ℂ) * Complex.exp (Complex.I * ((z.im*s:ℝ):ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    ring_nf
  unfold carrier
  rw [he]
  refine CI.mem_mul (factorBox_mem _ _ _) (CI.mem_mul
    (CI.mem_ofReal (mem_expBox (RI.mem_mul hz.1 hs) 11 ?_)) (cisReduced_mem (RI.mem_mul hz.2 hs)))
  rw [abs_mul]
  exact (mul_le_mul hr hb (abs_nonneg _) (by positivity)).trans (by norm_num)

/-- Cache the four carrier families separately from the coefficients and
derivative orders. The same tables serve both the primal and the dual. -/
abbrev WaveTable := Bool → Bool → Fin 16 → CI

def table16 (f : Fin 16 → CI) : Fin 16 → CI :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15]

theorem table16_eq (f : Fin 16 → CI) : table16 f = f := by
  funext j
  fin_cases j <;> rfl

def carriers (r : RI) : WaveTable :=
  let a := table16 (carrierBox true false r)
  let b := table16 (carrierBox true true r)
  let c := table16 (carrierBox false false r)
  let d := table16 (carrierBox false true r)
  fun high out => if high then (if out then b else a) else (if out then d else c)

theorem carriers_eq (r : RI) (high out : Bool) :
    carriers r high out = carrierBox high out r := by
  cases high <;> cases out <;> exact table16_eq _

def ratePowers : ℕ → WaveTable
  | 0 => fun _ _ _ => CI.point 1
  | n+1 =>
    let prev := ratePowers n
    fun high out j => (prev high out j).mul (rateBox high out j)

theorem ratePowers_eq (n : ℕ) (high out : Bool) (j : Fin 16) :
    ratePowers n high out j = (rateBox high out j).pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratePowers, CI.pow, ih]

def modeFrom (v : Fin 16 → CI) (high out : Bool) (p w : WaveTable) : RI :=
  RI.sum fun j => (((v j).mul (p high out j)).mul (w high out j)).re

def modeBox (v : Fin 16 → CI) (high out : Bool) (n : ℕ) (r : RI) : RI :=
  modeFrom v high out (ratePowers n) (carriers r)

theorem modeBox_mem {v : Fin 16 → CI} {w : Fin 16 → ℂ}
    (hv : ∀ j, (v j).Mem (w j)) (high out : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (modeBox v high out n r).Mem (modeJet w (dampK high) out n s) := by
  simp only [modeBox, modeFrom, ratePowers_eq, carriers_eq]
  exact RI.mem_sum fun j => (CI.mem_mul
    (CI.mem_mul (hv j) (CI.mem_pow (rateBox_mem high out j) n))
    (carrierBox_mem high out j hs hb)).1

def atomicFrom (B : CollapsedCoeffsBox) (dual : Bool) (p w : WaveTable) :=
  let a := if dual then B.c2Box else B.c1Box
  let b := if dual then B.c1Box else B.c2Box
  let c := if dual then B.d2Box else B.d1Box
  let d := if dual then B.d1Box else B.d2Box
  ((modeFrom a true false p w).add (modeFrom b true true p w)).add
    ((modeFrom c false false p w).add (modeFrom d false true p w))

def atomicBox (B : CollapsedCoeffsBox) (dual : Bool) (n : ℕ) (r : RI) :=
  atomicFrom B dual (ratePowers n) (carriers r)

noncomputable def atomic (a b : FiniteSpace) (dual : Bool) :=
  if dual then atomicH a b else atomicR a b

theorem atomicBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (dual : Bool) (n : ℕ) {r : RI} {s : ℝ}
    (hs : r.Mem s) (hb : |s| ≤ 16) :
    (atomicBox B dual n r).Mem (atomic a b dual n s) := by
  cases dual
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c1 true false n hs hb)
      (modeBox_mem h.c2 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d1 false false n hs hb) (modeBox_mem h.d2 false true n hs hb))
  · exact RI.mem_add (RI.mem_add (modeBox_mem h.c2 true false n hs hb)
      (modeBox_mem h.c1 true true n hs hb))
      (RI.mem_add (modeBox_mem h.d2 false false n hs hb) (modeBox_mem h.d1 false true n hs hb))



/-! A Taylor enclosure of the summed waves. Only the remainder needs a
whole-box wave evaluation. The lower derivatives use the common midpoint. -/
def midpointInt (r : RI) := (r.lo + r.hi) / 2
def midpointBox (r : RI) := RI.singleton (midpointInt r)
noncomputable def mid (r : RI) : ℝ := (midpointInt r : ℝ) / scale

theorem mid_mem (r : RI) : (midpointBox r).Mem (mid r) := RI.mem_singleton _

theorem mid_in {r : RI} {s : ℝ} (hs : r.Mem s) : r.Mem (mid r) := by
  have hle : r.lo ≤ r.hi := by exact_mod_cast hs.1.trans hs.2
  apply RI.mem_of_subset (mid_mem r)
  · change r.lo ≤ (r.lo+r.hi)/2
    omega
  · change (r.lo+r.hi)/2 ≤ r.hi
    omega

theorem mem_segment {r : RI} {a b t : ℝ} (ha : r.Mem a) (hb : r.Mem b)
    (ht : t ∈ uIcc a b) : r.Mem t := by
  have h := uIcc_subset_Icc
    (show a ∈ Icc ((r.lo:ℝ)/scale) ((r.hi:ℝ)/scale) from ⟨RI.lower_le ha, RI.le_upper ha⟩)
    (show b ∈ Icc _ _ from ⟨RI.lower_le hb, RI.le_upper hb⟩) ht
  constructor
  · simpa [mul_comm] using (div_le_iff₀ scale_pos).mp h.1
  · simpa [mul_comm] using (le_div_iff₀ scale_pos).mp h.2

theorem atomic_deriv (a b : FiniteSpace) (dual : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (atomic a b dual n) (atomic a b dual (n+1) s) s := by
  cases dual
  · exact atomicJet_hasDerivAt a b (-C_abs) C_abs n s
  · exact atomicJet_hasDerivAt b a C_abs (-C_abs) n s

theorem atomic_iter (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    iteratedDeriv k (atomic a b dual n) = atomic a b dual (n+k) := by
  induction k with
  | zero => rw [iteratedDeriv_zero, Nat.add_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, ← Nat.add_assoc]
    exact funext fun s => (atomic_deriv a b dual (n+k) s).deriv

theorem atomic_smooth (a b : FiniteSpace) (dual : Bool) (n k : ℕ) :
    ContDiff ℝ k (atomic a b dual n) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (atomic_deriv a b dual n s).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (atomic_deriv a b dual n s).differentiableAt, by simp, ?_⟩
    rw [show deriv (atomic a b dual n) = atomic a b dual (n+1) from
      funext fun s => (atomic_deriv a b dual n s).deriv]
    exact ih _

def taylorFrom (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ)
    (delta : RI) (center whole : WaveTable) : RI :=
  let term := fun i w =>
    ((atomicFrom B dual (ratePowers (n+i)) w).mul (delta.pow i)).divNat i.factorial
  (RI.rangeSum (fun i => term i center) (degree+1)).add (term (degree+1) whole)

def taylorBox (B : CollapsedCoeffsBox) (dual : Bool) (n degree : ℕ) (r : RI) : RI :=
  let m := midpointBox r
  taylorFrom B dual n degree (r.sub m) (carriers m) (carriers r)

theorem taylor_identity (a b : FiniteSpace) (dual : Bool) (n degree : ℕ)
    (s c : ℝ) : ∃ t ∈ uIcc c s, atomic a b dual n s =
      (∑ i ∈ Finset.range (degree+1), atomic a b dual (n+i) c * (s-c)^i / i.factorial) +
        atomic a b dual (n+(degree+1)) t * (s-c)^(degree+1) / (degree+1).factorial := by
  by_cases h : c = s
  · subst s
    refine ⟨c, left_mem_uIcc, ?_⟩
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  have hc : ContDiffOn ℝ ((degree : WithTop ℕ∞)+1) (atomic a b dual n) (uIcc c s) := by
    simpa only [Nat.cast_succ] using (atomic_smooth a b dual n (degree+1)).contDiffOn
      (s := uIcc c s)
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h hc
  rw [atomic_iter, taylor_within_apply] at he
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [sub_eq_iff_eq_add.mp he, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
    (atomic_smooth a b dual n i).contDiffAt left_mem_uIcc, atomic_iter, smul_eq_mul]
  ring

theorem taylorBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    (dual : Bool) (n degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hb : r.abs.hi ≤ 16*scale) :
    (taylorBox B dual n degree r).Mem (atomic a b dual n s) := by
  obtain ⟨t,ht,he⟩ := taylor_identity a b dual n degree s (mid r)
  have hlim (y : ℝ) (hy : r.Mem y) : |y| ≤ 16 := by
    exact_mod_cast abs_limit (n := 16) hy hb
  have hm := mid_in hs
  have hδ := RI.mem_sub hs (mid_mem r)
  have ht' := mem_segment hm hs ht
  rw [he]
  exact RI.mem_add (RI.mem_rangeSum (fun i => RI.mem_divNat
      (RI.mem_mul (atomicBox_mem h dual (n+i) (mid_mem r) (hlim _ hm))
        (RI.mem_pow hδ i)) (Nat.factorial_pos i)) (degree+1))
    (RI.mem_divNat (RI.mem_mul (atomicBox_mem h dual (n+(degree+1)) ht' (hlim _ ht'))
      (RI.mem_pow hδ (degree+1))) (Nat.factorial_pos _))

def evalAtomicJetBox (B : CollapsedCoeffsBox) (r : RI) (degree : ℕ := 6) : JetBox × JetBox :=
  let m := midpointBox r
  let center := carriers m
  let whole := carriers r
  let t := fun dual n => taylorFrom B dual n degree (r.sub m) center whole
  let jet := fun dual => (t dual 0, t dual 1, t dual 2)
  (jet false, jet true)

def AtomicJetMem (jet : JetBox) (f : ℕ → ℝ → ℝ) (s : ℝ) :=
  jet.1.Mem (f 0 s) ∧ jet.2.1.Mem (f 1 s) ∧ jet.2.2.Mem (f 2 s)

theorem evalAtomicJetBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace} (h : B.Valid a b)
    {r : RI} {s : ℝ} (hs : r.Mem s) (hb : r.abs.hi ≤ 16*scale) (degree : ℕ := 6) :
    AtomicJetMem (evalAtomicJetBox B r degree).1 (atomicR a b) s ∧
    AtomicJetMem (evalAtomicJetBox B r degree).2 (atomicH a b) s :=
  ⟨⟨taylorBox_mem h false 0 degree hs hb, taylorBox_mem h false 1 degree hs hb,
      taylorBox_mem h false 2 degree hs hb⟩,
    ⟨taylorBox_mem h true 0 degree hs hb, taylorBox_mem h true 1 degree hs hb,
      taylorBox_mem h true 2 degree hs hb⟩⟩



/-! Rational partitions are converted outwards. In particular, adjacent
non-dyadic endpoints never leave a gap. -/
def ratBox (q : ℚ) := RI.rat q.num q.den
def intervalBox (l u : ℚ) : RI := ⟨(ratBox l).lo, (ratBox u).hi⟩

theorem ratBox_mem (q : ℚ) : (ratBox q).Mem (q : ℝ) := by
  rw [Rat.cast_def]
  exact RI.mem_rat _ _ q.den_pos

theorem intervalBox_mem {l u : ℚ} {s : ℝ} (h : s ∈ Icc (l:ℝ) (u:ℝ)) :
    (intervalBox l u).Mem s :=
  ⟨(ratBox_mem l).1.trans (mul_le_mul_of_nonneg_left h.1 scale_pos.le),
    (mul_le_mul_of_nonneg_left h.2 scale_pos.le).trans (ratBox_mem u).2⟩

theorem le_of_lo {x y : ℝ} {r t : RI} (hx : r.Mem x) (hy : t.Mem y)
    (h : r.hi ≤ t.lo) : x ≤ y :=
  (RI.le_upper hx).trans ((div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le).trans
    (RI.lower_le hy))

def checkOriginDualSlopeBox (B : CollapsedCoeffsBox) (steps : ℕ) (r : RI)
    (degree : ℕ := 3) : Bool :=
  decide (0 ≤ (cScaleBox.mul r).lo ∧ r.abs.hi ≤ 16*scale ∧
    44*scale ≤ ((evalWShortDerivBox steps r).add (taylorBox B true 1 degree r)).lo)

theorem checkOriginDualSlopeBox_sound {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps degree : ℕ} {r : RI}
    (hc : checkOriginDualSlopeBox B steps r degree = true)
    {s : ℝ} (hs : r.Mem s) (hpos : 0 < s) :
    44 ≤ deriv (JH_ref a b) s := by
  obtain ⟨hx,hb,hd⟩ := of_decide_eq_true hc
  have hl : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  rw [JH_ref_deriv a b hpos]
  exact le_of_lo (by simpa using RI.mem_point 44 : (RI.point 44).Mem 44)
    (RI.mem_add (evalWShortDerivBox_mem steps hs hl hx) (taylorBox_mem h true 1 degree hs hb))
    (by simpa [RI.point, mul_comm] using hd)

theorem origin_dual_slope {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) {steps degree : ℕ} {l u : ℚ}
    (hc : checkOriginDualSlopeBox B steps (intervalBox l u) degree = true) :
    ∀ s ∈ Icc (l:ℝ) (u:ℝ) ∩ Ioo 0 (1/25),
      HasDerivAt (JH_ref a b) (deriv (JH_ref a b) s) s ∧ 44 ≤ deriv (JH_ref a b) s :=
  fun _ hs => ⟨(JH_ref_hasDerivAt a b hs.2.1).differentiableAt.hasDerivAt,
    checkOriginDualSlopeBox_sound h hc (intervalBox_mem hs.1) hs.2.1⟩

theorem vs_pos (n : ℕ) {x : ℝ} (h : 0 < x) : 0 < vs n x := by
  induction n with
  | zero => exact inv_pos.mpr h
  | succ n ih => rw [vs]; positivity

theorem vs_growth (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ((n+1:ℕ):ℝ) * vs n x ≤ vs (n+1) x := by
  rw [vs, le_div_iff₀ hx]
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (vs_pos n hx).le) hx').trans
    (le_add_of_nonneg_left zero_le_one)

theorem vMix_pos (i : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < vMix i x := by
  have hp := RI.pos_of_lo_pos CposBox_mem (by decide +kernel)
  have hm : CnegVal < 3 * CposVal := RI.lt_of_hi_lt_lo CnegBox_mem
    (RI.mem_mul (by simpa using RI.mem_point 3 : (RI.point 3).Mem 3) CposBox_mem)
    (by decide +kernel)
  have step (n : ℕ) (hn : 2 ≤ n) : 3 * vs n x ≤ vs (n+1) x :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ n+1 by omega))
      (vs_pos n hx).le).trans (vs_growth n hx hx')
  have mono (n : ℕ) (hn : 2 ≤ n) : vs n x ≤ vs (n+1) x :=
    (by linarith [vs_pos n hx] : vs n x ≤ 3 * vs n x).trans (step n hn)
  have h : 3 * vs (2+i) x ≤ vs (5+i) x := by
    rw [show 5+i = (2+i)+1+1+1 by omega]
    exact (step _ (by omega)).trans ((mono _ (by omega)).trans (mono _ (by omega)))
  apply sub_pos.mpr
  calc
    _ < 3 * CposVal * vs (2+i) x := mul_lt_mul_of_pos_right hm (vs_pos _ hx)
    _ = CposVal * (3 * vs (2+i) x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

theorem origin_scaled {s : ℝ} (hs : s ∈ Ioc 0 (1/25)) :
    0 < cScale*s ∧ cScale*s ≤ 1/2 := by
  have h : cScale < 4 := RI.lt_of_hi_lt_lo cScaleBox_mem
    (by simpa using RI.mem_point 4 : (RI.point 4).Mem 4) (by decide +kernel)
  exact ⟨mul_pos cScale_pos hs.1, by nlinarith [hs.1, hs.2]⟩

theorem V_short_ref_strictAntiOn : StrictAntiOn V_short_ref (Ioc 0 (1/25)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact continuousOn_of_forall_continuousAt fun _ hs =>
      (rawShort_hasDerivAt (vStep 0) hs.1).continuousAt
  intro s hs
  have ht := interior_subset hs
  obtain ⟨hx,hx'⟩ := origin_scaled ht
  rw [V_short_ref, (rawShort_hasDerivAt (vStep 0) ht.1).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos cScale_pos)
    (mul_pos (Real.exp_pos _) (vMix_pos 1 hx (by linarith)))

def originEnd := RI.rat 1 25
def originBox : RI := ⟨0, originEnd.hi⟩
def originLower := (vMixBox originEnd 0).divNat 2

theorem originLower_mem :
    originLower.Mem (vMix 0 (cScale*(1/25)) / 2) := by
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have h := vsBox_mem (RI.mem_mul cScaleBox_mem he) (by decide +kernel)
  simpa only [Nat.cast_ofNat, originLower, vMixBox, vMix, Nat.add_zero] using
    RI.mem_divNat (mix_mem (h 5) (h 2)) (by decide : 0 < 2)

theorem originV_lower {s : ℝ} (hs : s ∈ Ioc 0 (1/25)) :
    vMix 0 (cScale*(1/25)) / 2 ≤ shellWeight s * V_short_ref s := by
  have he : (1/25:ℝ) ∈ Ioc 0 (1/25) := ⟨by norm_num, le_rfl⟩
  obtain ⟨hx,hx'⟩ := origin_scaled he
  have hm := vMix_pos 0 hx (by linarith)
  have hV : vMix 0 (cScale*(1/25)) / 2 ≤ V_short_ref (1/25) := by
    rw [V_short_ref, rawShort, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hm.le
    linarith [Real.add_one_le_exp (-(cScale*(1/25)))]
  have hw : 1 ≤ shellWeight s :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_pos Real.pi_pos hDamp_pos).le hs.1.le)
  have h := hV.trans (V_short_ref_strictAntiOn.antitoneOn hs he hs.2)
  exact h.trans (le_mul_of_one_le_left ((half_pos hm).le.trans h) hw)

def checkOriginPrimalPosBox (B : CollapsedCoeffsBox) : Bool :=
  decide (scale ≤ (originLower.sub (atomicBox B false 0 originBox)).lo)

theorem origin_primal_all_pos {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (hc : checkOriginPrimalPosBox B = true) :
    ∀ s ∈ Ioc 0 (1/25), tail_curv_err 0 < JR_ref a b s := by
  intro s hs
  have he : originEnd.Mem (1/25) := by simpa [originEnd] using RI.mem_rat 1 25 (by decide)
  have ho : originBox.Mem s :=
    ⟨by simpa [originBox] using (mul_pos scale_pos hs.1).le,
      (mul_le_mul_of_nonneg_left hs.2 scale_pos.le).trans he.2⟩
  have hb : |s| ≤ 16 := by rw [abs_of_pos hs.1]; linarith [hs.2]
  have hl : 1 ≤ vMix 0 (cScale*(1/25)) / 2 - atomicR a b 0 s :=
    le_of_lo one_mem (RI.mem_sub originLower_mem (atomicBox_mem h false 0 ho hb))
      (by simpa [RI.point] using of_decide_eq_true hc)
  rw [JR_ref, mul_sub, F1_ref_compressed]
  exact (lj_mod36_curvature_envelopes_certified.1.trans (by norm_num : (145:ℝ)/1000 < 1)).trans_le
    (hl.trans (sub_le_sub (originV_lower hs) le_rfl))



/-! Conversion to the operator's reference solution. The positive-radius
identity is local so it transfers the derivative at every finite node. -/
abbrev OperatorData := LJMod36Operators.OperatorCertHypotheses CposVal CnegVal

theorem cScale_eq : LJMod36Operators.cScale = cScale := by
  unfold LJMod36Operators.cScale bGeom cScale tStar
  ring

theorem vs_eq (n : ℕ) (x : ℝ) : LJMod36Operators.vs n x = vs n x := by
  induction n with
  | zero => simp [vs, LJMod36Operators.vs]
  | succ n ih => rw [LJMod36Operators.vs, vs, ih]

theorem V_short_ref_eq {s : ℝ} (hs : 0 < s) :
    LJMod36Operators.V_short_profile CposVal CnegVal s = V_short_ref s := by
  rw [LJMod36Operators.V_short_moments _ _ hs, LJMod36Operators.physical, cScale_eq]
  have hx := mul_pos cScale_pos hs
  change CposVal * LJMod36Operators.moment (↑(5:ℕ)) _ -
    CnegVal * LJMod36Operators.moment (↑(2:ℕ)) _ = _
  rw [LJMod36Operators.moment_nat 5 hx, LJMod36Operators.moment_nat 2 hx, vs_eq, vs_eq]
  simp only [V_short_ref, rawShort, vMix, Nat.add_zero]
  ring

theorem W_short_ref_eq {s : ℝ} (hs : 0 ≤ s) :
    LJMod36Operators.W_short_profile CposVal CnegVal s = W_short_ref s := by
  rw [LJMod36Operators.W_short_moments _ _ hs, LJMod36Operators.physical, cScale_eq]
  change CposVal * LJMod36Operators.moment (-↑(6:ℕ)) _ -
    CnegVal * LJMod36Operators.moment (-↑(3:ℕ)) _ = _
  rw [LJMod36Operators.moment_neg 6, LJMod36Operators.moment_neg 3]
  simp only [W_short_ref, rawShort, wMix, Nat.sub_zero, LJMod36Operators.scaledExpInt,
    scaledExpInt]
  ring

theorem F_ref_eq (a b : FiniteSpace) (c d s : ℝ) :
    LJMod36Operators.rawPairProfile (a,0) (b,0) c d s = F_ref a b c d s := by
  open ContinuousLinearMap in
    simp only [LJMod36Operators.rawPairProfile, LJMod36Operators.atomProfile, F_ref,
      rawPairProfile, rawSpec, map_zero, zero_add, smul_apply, smul_eq_mul, Complex.add_re,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  ring

theorem JR_fin_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    LJMod36Operators.JR_fin H s = JR_ref H.a1_fin H.a2_fin s := by
  rw [LJMod36Operators.JR_fin, LJMod36Operators.JR_exact_profile _ _ _ hs, V_short_ref_eq hs]
  change shellWeight s * (V_short_ref s - LJMod36Operators.rawPairProfile
    (H.a1_fin,0) (H.a2_fin,0) (-C_abs) C_abs s) = _
  rw [F_ref_eq]
  rfl

theorem JH_fin_eq (H : OperatorData) {s : ℝ} (hs : 0 ≤ s) :
    LJMod36Operators.JH_fin H s = JH_ref H.a1_fin H.a2_fin s := by
  rw [LJMod36Operators.JH_fin, LJMod36Operators.JH_exact_profile _ _ _ hs, W_short_ref_eq hs]
  change shellWeight s * (W_short_ref s + LJMod36Operators.rawPairProfile
    (H.a2_fin,0) (H.a1_fin,0) C_abs (-C_abs) s) = _
  rw [F_ref_eq]
  rfl

theorem JR_fin_deriv_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    deriv (LJMod36Operators.JR_fin H) s = deriv (JR_ref H.a1_fin H.a2_fin) s :=
  Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hs).mono fun _ ht => JR_fin_eq H ht)

theorem JH_fin_deriv_eq (H : OperatorData) {s : ℝ} (hs : 0 < s) :
    deriv (LJMod36Operators.JH_fin H) s = deriv (JH_ref H.a1_fin H.a2_fin) s :=
  Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hs).mono fun _ ht => JH_fin_eq H (le_of_lt ht))

theorem origin_primal_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) (hc : checkOriginPrimalPosBox B = true) :
    ∀ s ∈ Ioc 0 (1/25), tail_curv_err 0 * (1-s)^2 < LJMod36Operators.JR_fin H s := by
  intro s hs
  rw [JR_fin_eq H hs.1]
  have he : 0 ≤ tail_curv_err 0 := by
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn, a_tail_bound,
      delta_af_bound, finiteError, plusTail, minusTail, rhoPlus, rhoMinus, delta, bB, beta,
      betaResidual, Nplus, Nminus, sumNormA, YT_sum, C_abs, KTV]
  exact lt_of_le_of_lt (mul_le_of_le_one_right he (by nlinarith [hs.1, hs.2]))
    (origin_primal_all_pos h hc s hs)

theorem origin_dual_fin (H : OperatorData) {B : CollapsedCoeffsBox}
    (h : B.Valid H.a1_fin H.a2_fin) {steps degree : ℕ} {r : RI}
    (hc : checkOriginDualSlopeBox B steps r degree = true) {s : ℝ} (hs : r.Mem s)
    (hp : 0 < s) : HasDerivAt (LJMod36Operators.JH_fin H)
      (deriv (LJMod36Operators.JH_fin H) s) s ∧ 44 ≤ deriv (LJMod36Operators.JH_fin H) s := by
  rw [JH_fin_deriv_eq H hp]
  exact ⟨((JH_ref_hasDerivAt _ _ hp).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    ((lt_mem_nhds hp).mono fun _ ht => JH_fin_eq H (le_of_lt ht)),
    checkOriginDualSlopeBox_sound h hc hs hp⟩



/-! Two-sided mean value formulas. In the near case the auxiliary
function has two equal endpoint values and a zero derivative at the node. -/
theorem secant {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) :
    ∃ t ∈ uIoo x y, f y - f x = g t * (y-x) := by
  rcases hne.lt_or_gt with h | h
  · rw [uIcc_of_le h.le] at hd
    rw [uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  · rw [uIcc_of_ge h.le] at hd
    rw [uIoo_comm, uIoo_of_le h.le]
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz))
    refine ⟨t, ht, ?_⟩
    linear_combination (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he

theorem rolle {f g : ℝ → ℝ} {x y : ℝ} (hne : x ≠ y)
    (hd : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t) (he : f y = f x) :
    ∃ t ∈ uIcc x y, x ≠ t ∧ g t = 0 := by
  obtain ⟨t,ht,hh⟩ := secant hne hd
  refine ⟨t, Ioo_subset_Icc_self ht, ?_, ?_⟩
  · rintro rfl
    rcases hne.lt_or_gt with h | h
    · rw [uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.1
    · rw [uIoo_comm, uIoo_of_le h.le] at ht
      exact lt_irrefl _ ht.2
  · rw [he, sub_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (sub_ne_zero.mpr hne.symm)

theorem double_zero_taylor {f : ℝ → ℝ} {m s : ℝ} (hne : s ≠ m)
    (h0 : f m = 0) (h1 : deriv f m = 0)
    (hd : ∀ t ∈ uIcc m s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t) :
    ∃ t ∈ uIcc m s, f s = deriv (deriv f) t * (s-m)^2 / 2 := by
  let g := fun x => (s-m)^2 * f x - f s * (x-m)^2
  let g' := fun x => (s-m)^2 * deriv f x - f s * (2*(x-m))
  let g'' := fun x => (s-m)^2 * deriv (deriv f) x - f s * 2
  have hg (t) (ht : t ∈ uIcc m s) : HasDerivAt g (g' t) t := by
    convert (((hd t ht).1.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).pow 2).const_mul (f s))) using 1
    simp [g']
  have hg' (t) (ht : t ∈ uIcc m s) : HasDerivAt g' (g'' t) t := by
    convert (((hd t ht).2.hasDerivAt.const_mul ((s-m)^2)).sub
      ((((hasDerivAt_id' t).sub_const m).const_mul 2).const_mul (f s))) using 1
    simp [g'']
  obtain ⟨x,hx,hne',hz⟩ := rolle hne.symm hg (by simp [g, h0, mul_comm])
  obtain ⟨t,ht,_,he⟩ := rolle hne' (fun t ht => hg' t (uIcc_subset_uIcc_left hx ht))
    (by rw [hz]; simp [g', h1])
  refine ⟨t, uIcc_subset_uIcc_left hx ht, ?_⟩
  unfold g'' at he
  linarith only [he]

abbrev ZeroJet (f : ℝ → ℝ) (m : ℝ) := f m = 0 ∧ deriv f m = 0

def JetMem (v : JetBox) (f : ℝ → ℝ) (s : ℝ) :=
  v.1.Mem (f s) ∧ v.2.1.Mem (deriv f s) ∧ v.2.2.Mem (deriv (deriv f) s)

def slackFrom (B : CollapsedCoeffsBox) (degree : ℕ) (r : RI) (w : JetBox) :
    JetBox × JetBox :=
  let z := evalAtomicJetBox B r degree
  let v := evalVShortJetBox r
  ((v.1.sub z.1.1, v.2.1.sub z.1.2.1, v.2.2.sub z.1.2.2),
    (w.1.add z.2.1, w.2.1.add z.2.2.1, w.2.2.add z.2.2.2))

theorem slackFrom_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale)
    {w : JetBox} (hw : ShortJetMem w wMix s) :
    JetMem (slackFrom B degree r w).1 (JR_ref a b) s ∧
    JetMem (slackFrom B degree r w).2 (JH_ref a b) s := by
  have ht : |s| ≤ 16 := by exact_mod_cast abs_limit (n := 16) hs hb
  have hs' := pos_of_mul_pos_right (RI.pos_of_lo_pos (RI.mem_mul cScaleBox_mem hs) hp)
    cScale_pos.le
  obtain ⟨v0,v1,v2⟩ := evalVShortJetBox_mem hs ht hp
  obtain ⟨w0,w1,w2⟩ := hw
  obtain ⟨⟨r0,r1,r2⟩,⟨d0,d1,d2⟩⟩ := evalAtomicJetBox_mem h hs hb degree
  unfold JetMem
  rw [JR_ref_deriv2 a b hs', JH_ref_deriv2 a b hs', JR_ref_deriv a b hs',
    JH_ref_deriv a b hs', JR_ref_eq, JH_ref_eq]
  exact ⟨⟨RI.mem_sub v0 r0, RI.mem_sub v1 r1, RI.mem_sub v2 r2⟩,
    ⟨RI.mem_add w0 d0, RI.mem_add w1 d1, RI.mem_add w2 d2⟩⟩


def evalSlackJetBox (B : CollapsedCoeffsBox) (steps degree : ℕ) (r : RI) : JetBox × JetBox :=
  slackFrom B degree r (evalWShortJetBox steps r)

theorem evalSlackJetBox_mem {B : CollapsedCoeffsBox} {a b : FiniteSpace}
    (h : B.Valid a b) (steps degree : ℕ) {r : RI} {s : ℝ} (hs : r.Mem s)
    (hp : 0 < (cScaleBox.mul r).lo) (hb : r.abs.hi ≤ 16*scale) :
    JetMem (evalSlackJetBox B steps degree r).1 (JR_ref a b) s ∧
    JetMem (evalSlackJetBox B steps degree r).2 (JH_ref a b) s :=
  slackFrom_mem h degree hs hp hb (evalWShortJetBox_mem steps hs
    (by exact_mod_cast abs_limit (n := 16) hs hb) hp)

def nodeInside (m : ℕ) (r : RI) :=
  decide (r.lo ≤ scale * m ∧ scale * m ≤ r.hi)

theorem node_mem {m : ℕ} {r : RI} (h : nodeInside m r = true) : r.Mem m := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true h
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

def farBox (r : RI) (v : JetBox) (center : RI) :=
  v.1.imax (center.add (v.2.1.mul (r.sub (midpointBox r))))

theorem farBox_mem {r : RI} {v : JetBox} {center : RI} {s : ℝ} {f : ℝ → ℝ}
    (hs : r.Mem s) (hc : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t) (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t) :
    (farBox r v center).Mem (f s) := by
  have hm := mid_in hs
  have hex : ∃ t, r.Mem t ∧ f s = f (mid r) + deriv f t * (s-mid r) := by
    by_cases he : mid r = s
    · exact ⟨s, hs, by simp [he]⟩
    obtain ⟨t,ht,hh⟩ := secant he (fun t ht => (hd t (mem_segment hm hs ht)).hasDerivAt)
    exact ⟨t, mem_segment hm hs (Ioo_subset_Icc_self ht), by linarith only [hh]⟩
  obtain ⟨t,ht,he⟩ := hex
  have h := RI.mem_add hc (RI.mem_mul (hv t ht).2.1 (RI.mem_sub hs (mid_mem r)))
  rw [← he] at h
  simpa only [farBox, max_self] using RI.mem_max (hv s hs).1 h

def checkSide (m : ℕ) (err : ℚ) (r : RI) (v : JetBox) (center : RI) : Bool :=
  if nodeInside m r then
    decide ((ratBox err).hi + (ratBox err).hi < v.2.2.lo)
  else
    decide (((ratBox err).mul ((r.sub (RI.point m)).pow 2)).hi < (farBox r v center).lo)

theorem checkSide_sound {m : ℕ} {err : ℚ} {r : RI} {v : JetBox} {center : RI}
    {f : ℝ → ℝ} (hc : checkSide m err r v center = true)
    (h0 : ZeroJet f m) (hm : center.Mem (f (mid r)))
    (hv : ∀ t, r.Mem t → JetMem v f t)
    (hd : ∀ t, r.Mem t → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t)
    {s : ℝ} (hs : r.Mem s) (hne : s ≠ m) :
    (err:ℝ) * (s-m)^2 < f s := by
  unfold checkSide at hc
  split at hc
  · rename_i hi
    have seg := fun t (ht : t ∈ uIcc (m:ℝ) s) => mem_segment (node_mem hi) hs ht
    obtain ⟨t,ht,he⟩ := double_zero_taylor hne h0.1 h0.2 (fun x hx => hd x (seg x hx))
    have hlt := RI.lt_of_hi_lt_lo (RI.mem_add (ratBox_mem err) (ratBox_mem err))
      (hv _ (seg t ht)).2.2 (of_decide_eq_true hc)
    rw [he]
    linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · have hn : (RI.point m).Mem (m:ℝ) := by simpa using RI.mem_point (m:ℤ)
    exact RI.lt_of_hi_lt_lo (RI.mem_mul (ratBox_mem err) (RI.mem_pow (RI.mem_sub hs hn) 2))
      (farBox_mem hs hm hv (fun t ht => (hd t ht).1)) (of_decide_eq_true hc)

def admissible (r : RI) := decide (0 < (cScaleBox.mul r).lo ∧ r.abs.hi ≤ 16*scale)

def checkHalfCellOnce (B : CollapsedCoeffsBox) (steps m : ℕ) (errRat : ℚ) (r : RI)
    (degree : ℕ := 6) : Bool :=
  let v := evalSlackJetBox B steps degree r
  let c := evalSlackJetBox B steps 0 (midpointBox r)
  admissible r && admissible (midpointBox r) &&
    checkSide m errRat r v.1 c.1.1 && checkSide m errRat r v.2 c.2.1

end LJBoxCerts
