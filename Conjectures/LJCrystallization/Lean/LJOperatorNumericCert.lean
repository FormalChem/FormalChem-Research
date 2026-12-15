import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness
import Conjectures.LJCrystallization.Lean.LJA2ThetaPoisson
import Conjectures.LJCrystallization.Lean.LJMod36Spectral
import Conjectures.LJCrystallization.Lean.LJKernelIV
import Conjectures.LJCrystallization.Lean.LJEwaldSpectral
import Conjectures.LJCrystallization.Lean.LJMod36Operators
import Conjectures.LJCrystallization.Lean.LJOperatorWitnessData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

open LJMod36Spectral LJMod36AtomicCert LJKernelIV LJEwaldConstants
open LJA2ThetaPoisson hiding bGeom bGeom_pos
open scoped Matrix

namespace LJOperatorNumericCert
noncomputable section

private def box (d : List (List RI)) (i j : ℕ) := (d.getD i []).getD j (RI.point 0)
private def cbox (d : List (List CI)) (i j : ℕ) := (d.getD i []).getD j (CI.point 0)
private def integer (d : List (List ℤ)) (i j : ℕ) := (d.getD i []).getD j 0

private lemma natMem (n : ℕ) : (RI.point n).Mem (n : ℝ) := by
  simpa only [Int.cast_natCast] using RI.mem_point n

private lemma oneMem : (RI.point 1).Mem 1 := by simpa using RI.mem_point 1
private lemma twoMem : (RI.point 2).Mem 2 := by simpa using RI.mem_point 2
private lemma mulDiv {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y)
    (h : 0 < b.lo) : (a.mul b.invPos).Mem (x/y) := by
  rw [div_eq_mul_inv]
  exact RI.mem_mul ha (RI.mem_invPos hb h)

private lemma atMost {a : RI} {x : ℝ} (ha : a.Mem x) (n d : ℕ)
    (hd : 0 < d) (h : a.hi * d ≤ scale * n) : x ≤ (n:ℝ)/d := by
  apply (RI.le_upper ha).trans
  rw [div_le_div_iff₀ scale_pos (by positivity), mul_comm (n:ℝ)]
  exact_mod_cast h

private lemma atPow {a : RI} {x : ℝ} (ha : a.Mem x) (n d : ℕ)
    (h : a.hi * 10^d ≤ scale * n) : x ≤ (n:ℝ)/10^d := by
  have hh := atMost ha n (10^d) (by positivity) (by push_cast; exact h)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hh
  exact hh

private lemma smallExp {a : RI} {x : ℝ} (ha : a.Mem x) (h : a.abs.hi ≤ scale * 512) :
    (expBox a 12).Mem (Real.exp x) := by
  apply mem_expBox ha
  have hh := atMost (RI.mem_abs ha) 512 1 (by decide) (by simpa using h)
  norm_num at hh ⊢
  exact hh

private abbrev NormCheck (a : CI) (r : RI) :=
  0 ≤ r.lo ∧ r.lo*r.lo ≤ scale * max 0 a.normSq.lo ∧
  scale * a.normSq.hi ≤ r.hi*r.hi ∧ 0 ≤ r.hi

private lemma normMem {a : CI} {r : RI} {z : ℂ} (h : a.Mem z)
    (hr : NormCheck a r) : r.Mem ‖z‖ :=
  CI.mem_norm h hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

def hBox := RI.rat 17 50
def HBox := RI.rat 27 50

theorem hBox_mem : hBox.Mem hDamp := by
  simpa only [hBox, hDamp, Int.cast_ofNat, Nat.cast_ofNat] using RI.mem_rat 17 50 (by decide)
theorem HBox_mem : HBox.Mem HDamp := by
  simpa only [HBox, HDamp, Int.cast_ofNat, Nat.cast_ofNat] using RI.mem_rat 27 50 (by decide)

def sample (j : Fin 16) : ℝ := j.val / 18
def sampleBox (j : Fin 16) := RI.rat j.val 18
private lemma sample_mem (j : Fin 16) : (sampleBox j).Mem (sample j) := by
  simpa only [sampleBox, sample, Int.cast_natCast, Nat.cast_ofNat] using RI.mem_rat j.val 18 (by decide)

def rateZ (k v t : ℝ) : ℂ := Complex.I * Real.pi * zeta k v t
def directZ (k v t : ℝ) : ℂ := ⟨Real.pi*(v-k), Real.pi*t⟩

private def denB (k t : RI) := (k.pow 2).add (t.pow 2)
private def xB (k t : RI) := (RI.rat 4 3).mul (denB k t).invPos
private def lamB (k t : RI) :=
  ((CI.ofReal k).add (CI.imag.mul (.ofReal t))).mul (.ofReal (bGeomBox.mul (denB k t)).invPos)
private def zetaB (k v t : RI) :=
  ((CI.ofReal t).neg.mul (.ofReal (xB k t))).add
    (CI.imag.mul (.ofReal ((k.mul (xB k t)).sub v)))
private def rateB (k v t : RI) := (CI.imag.mul (.ofReal piBox)).mul (zetaB k v t)
private def directB (k v t : RI) : CI := ⟨piBox.mul (v.sub k), piBox.mul t⟩

private abbrev DenCheck (k t : RI) :=
  0 < (denB k t).lo ∧ 0 < (bGeomBox.mul (denB k t)).lo

private lemma wave_mem {K V T : RI} {k v t : ℝ} (hk : K.Mem k) (hv : V.Mem v)
    (ht : T.Mem t) (hd : DenCheck K T) :
    (xB K T).Mem (Xwave k t) ∧ (lamB K T).Mem (lambda k t) ∧
    (zetaB K V T).Mem (zeta k v t) ∧ (rateB K V T).Mem (rateZ k v t) ∧
    (directB K V T).Mem (directZ k v t) := by
  have hden : (denB K T).Mem (waveDen k t) := RI.mem_add (RI.mem_pow hk 2) (RI.mem_pow ht 2)
  have hx : (xB K T).Mem (Xwave k t) := mulDiv
    (by simpa using RI.mem_rat 4 3 (by decide)) hden hd.1
  have hz : (zetaB K V T).Mem (zeta k v t) :=
    CI.mem_add (CI.mem_mul (CI.mem_neg (CI.mem_ofReal ht)) (CI.mem_ofReal hx))
      (CI.mem_mul CI.mem_imag (CI.mem_ofReal (RI.mem_sub (RI.mem_mul hk hx) hv)))
  refine ⟨hx, ?_, hz, CI.mem_mul (CI.mem_mul CI.mem_imag (CI.mem_ofReal mem_piBox)) hz,
    RI.mem_mul mem_piBox (RI.mem_sub hv hk), RI.mem_mul mem_piBox ht⟩
  rw [LJMod36Spectral.lambda, div_eq_mul_inv, ← Complex.ofReal_inv]
  exact CI.mem_mul (CI.mem_add (CI.mem_ofReal hk) (CI.mem_mul CI.mem_imag (CI.mem_ofReal ht)))
    (CI.mem_ofReal (RI.mem_invPos (RI.mem_mul bGeomBox_mem hden) hd.2))

/-- Family 0 uses (H,h), family 1 uses (h,h), family 2 uses (h,H). -/
def kVal (f : Fin 3) := if f = 0 then HDamp else hDamp
def vVal (f : Fin 3) := if f = 2 then HDamp else hDamp
private def kBox (f : Fin 3) := if f = 0 then HBox else hBox
private def vBox (f : Fin 3) := if f = 2 then HBox else hBox

structure WaveBox where
  x : RI
  lam : CI
  z : CI
  rate : CI
  direct : CI

def WaveBox.Mem (w : WaveBox) (k v t : ℝ) : Prop :=
  w.x.Mem (Xwave k t) ∧ w.lam.Mem (lambda k t) ∧ w.z.Mem (zeta k v t) ∧
  w.rate.Mem (rateZ k v t) ∧ w.direct.Mem (directZ k v t)

def wavesBox (f : Fin 3) (j : Fin 16) : WaveBox :=
  ⟨box Data.xData f j, cbox Data.lamData f j, cbox Data.zetaData f j,
   cbox Data.rateData f j, cbox Data.directData f j⟩
def wavesHighBox := wavesBox 0
def wavesLowBox := wavesBox 1
def wavesCrossBox := wavesBox 2

private theorem waves_checked : ∀ f j,
    DenCheck (kBox f) (sampleBox j) ∧
    (wavesBox f j).x = xB (kBox f) (sampleBox j) ∧
    (wavesBox f j).lam = lamB (kBox f) (sampleBox j) ∧
    (wavesBox f j).z = zetaB (kBox f) (vBox f) (sampleBox j) ∧
    (wavesBox f j).rate = rateB (kBox f) (vBox f) (sampleBox j) ∧
    (wavesBox f j).direct = directB (kBox f) (vBox f) (sampleBox j) := by decide +kernel

theorem wavesBox_mem (f : Fin 3) (j : Fin 16) :
    (wavesBox f j).Mem (kVal f) (vVal f) (sample j) := by
  have hk : (kBox f).Mem (kVal f) := by unfold kBox kVal; split <;> first | exact HBox_mem | exact hBox_mem
  have hv : (vBox f).Mem (vVal f) := by unfold vBox vVal; split <;> first | exact HBox_mem | exact hBox_mem
  obtain ⟨hd,hx,hl,hz,hr,ha⟩ := waves_checked f j
  rw [WaveBox.Mem,hx,hl,hz,hr,ha]
  exact wave_mem hk hv (sample_mem j) hd

theorem wavesHighBox_mem (j : Fin 16) : (wavesHighBox j).Mem HDamp hDamp (sample j) :=
  wavesBox_mem 0 j
theorem wavesLowBox_mem (j : Fin 16) : (wavesLowBox j).Mem hDamp hDamp (sample j) :=
  wavesBox_mem 1 j
theorem wavesCrossBox_mem (j : Fin 16) : (wavesCrossBox j).Mem hDamp HDamp (sample j) :=
  wavesBox_mem 2 j

/- For sharp enclosures split the 15 quadratic factors into interleaved halves.
   Keeping the two subproducts separate until the final convolution limits
   cancellation errors in the central coefficients. -/
open LJBochnerKernel

private def roots (r : ℤ) := rootsBox ⟨r.toNat % 36, Nat.mod_lt _ (by decide)⟩
private lemma root_mem {r : ℤ} (hr : r ∈ mod36Residues) : (roots r).Mem (phase r) := by
  have h := rootsBox_mem ⟨r.toNat % 36, Nat.mod_lt _ (by decide)⟩
  have he : ((r.toNat % 36 : ℕ) : ℂ) = (r:ℂ) := by
    have hb : 0 ≤ r ∧ r < 36 := (by decide +kernel : ∀ t ∈ mod36Residues, 0 ≤ t ∧ t < 36) r hr
    rw [← Int.cast_natCast, show ((r.toNat % 36 : ℕ) : ℤ) = r by omega]
  simp only [he] at h
  rw [phase, show (Real.pi:ℂ) * Complex.I * r / 18 =
      2 * (kappa:ℂ) * r * Complex.I by unfold kappa; push_cast; ring]
  exact h

private lemma conj_mem {r : ℤ} (hr : r ∈ mod36Residues) :
    (roots r).conj.Mem (phase (-r)) := by
  have he : (starRingEnd ℂ) (phase r) = phase (-r) := by
    unfold phase
    rw [← Complex.exp_conj, map_div₀, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, map_ofNat]
    ring_nf
  rw [← he]
  exact CI.mem_conj (root_mem hr)

private def shift (p : ℕ → CI) (d n : ℕ) := if d ≤ n then p (n-d) else CI.point 0
private def step (r : ℤ) (p : ℕ → CI) (n : ℕ) :=
  (((roots r).neg.mul (p n)).add ((CI.point 2).mul (shift p 1 n))).sub
    ((roots r).conj.mul (shift p 2 n))
private def poly : List ℤ → ℕ → CI
  | [], n => if n = 0 then CI.point 1 else CI.point 0
  | r :: rs, 0 => step r (poly rs) 0
  | r :: rs, n+1 => step r (poly rs) (n+1)

private def halves : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | r :: rs => ((r :: (halves rs).2), (halves rs).1)
private def factors (r : ℤ) :=
  halves (([0,1,3,4,7,9,12,13,16,19,21,25,27,28,31] : List ℤ).erase r)

private def cRange (f : ℕ → CI) : ℕ → CI
  | 0 => CI.point 0
  | k+1 => (cRange f k).add (f k)
private lemma cRange_mem {f : ℕ → CI} {g : ℕ → ℂ} (h : ∀ i, (f i).Mem (g i)) (k : ℕ) :
    (cRange f k).Mem (∑ i ∈ Finset.range k, g i) := by
  induction k with
  | zero => simpa [cRange] using CI.mem_point 0
  | succ k ih => rw [Finset.sum_range_succ]; exact CI.mem_add ih (h k)

private def productB (r : ℤ) (n : ℕ) : CI :=
  cRange (fun i => (poly (factors r).1 i).mul (poly (factors r).2 (n-i))) (n+1)

section Polynomials
open Polynomial

private lemma shift_mem {p : Polynomial ℂ} {f : ℕ → CI}
    (hp : ∀ n, (f n).Mem (p.coeff n)) (d n : ℕ) :
    (shift f d n).Mem ((X ^ d * p).coeff n) := by
  rw [shift, coeff_X_pow_mul']
  split
  · exact hp _
  · simpa using CI.mem_point 0

private lemma poly_mem (rs : List ℤ) (h : ∀ r ∈ rs, r ∈ mod36Residues) :
    ∀ n, (poly rs n).Mem ((rs.map atomFactor).prod.coeff n) := by
  induction rs with
  | nil =>
    intro n
    cases n with
    | zero => simpa [poly] using CI.mem_point 1
    | succ n => simpa [poly, coeff_one] using CI.mem_point 0
  | cons r rs ih =>
    have hr := h r (by simp)
    have hp := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    intro n
    rw [List.map_cons, List.prod_cons]
    have eq : poly (r :: rs) n = step r (poly rs) n := by cases n <;> rw [poly]
    have hm (p : Polynomial ℂ) : atomFactor r * p =
        -(C (phase r) * p) + C 2 * (X ^ 1 * p) - C (phase (-r)) * (X ^ 2 * p) := by
      unfold atomFactor
      ring
    rw [eq, hm, coeff_sub, coeff_add, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_C_mul, ← neg_mul]
    exact CI.mem_sub (CI.mem_add (CI.mem_mul (CI.mem_neg (root_mem hr)) (hp n))
      (CI.mem_mul (by simpa using CI.mem_point 2) (shift_mem hp 1 n)))
      (CI.mem_mul (conj_mem hr) (shift_mem hp 2 n))

private abbrev GoodFactors (r : ℤ) :=
  ((factors r).1 ++ (factors r).2).Nodup ∧
    ((factors r).1 ++ (factors r).2).toFinset = mod36Residues.erase r

private lemma product_mem (r : ℤ) (h : GoodFactors r) (n : ℕ) :
    (productB r n).Mem ((restPolynomial r).coeff n) := by
  have hs : ∀ t ∈ (factors r).1 ++ (factors r).2, t ∈ mod36Residues := by
    intro t ht
    exact (Finset.mem_erase.mp (h.2 ▸ List.mem_toFinset.mpr ht :
      t ∈ mod36Residues.erase r)).2
  rw [restPolynomial, ← h.2, List.prod_toFinset _ h.1, List.map_append, List.prod_append,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact cRange_mem (fun i => CI.mem_mul
    (poly_mem _ (fun t ht => hs t (List.mem_append_left _ ht)) i)
    (poly_mem _ (fun t ht => hs t (List.mem_append_right _ ht)) (n-i))) _

private def rawC (r : ℤ) (l : Fin 31) :=
  (CI.ofReal ((RI.point 4).mul (kappaBox.pow 2))).mul (shift (productB r) 1 l.val)
private def rawD (r : ℤ) (l : Fin 31) :=
  (CI.imag.mul (.ofReal kappaBox)).mul
    (((roots r).mul (productB r l.val)).sub ((roots r).conj.mul (shift (productB r) 2 l.val)))

private lemma rawC_mem (r : ℤ) (h : GoodFactors r) (l : Fin 31) :
    (rawC r l).Mem (cCoefficient r l) := by
  have he : cShiftPolynomial r =
      C ((4 * kappa^2 : ℝ) : ℂ) * (X^1 * restPolynomial r) := by
    unfold cShiftPolynomial cAtomPolynomial restPolynomial
    push_cast
    ring
  rw [cCoefficient, he, coeff_C_mul]
  exact CI.mem_mul (CI.mem_ofReal (RI.mem_mul (by simpa using RI.mem_point 4)
    (RI.mem_pow kappaBox_mem 2))) (shift_mem (product_mem r h) 1 l.val)

private lemma rawD_mem (r : ℤ) (hr : r ∈ mod36Residues) (h : GoodFactors r) (l : Fin 31) :
    (rawD r l).Mem (dCoefficient r l) := by
  have he : dAtomPolynomial r =
      C (Complex.I * (kappa:ℂ)) * (C (phase r) * restPolynomial r -
        C (phase (-r)) * (X^2 * restPolynomial r)) := by
    unfold dAtomPolynomial restPolynomial
    ring
  rw [dCoefficient, he, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
  exact CI.mem_mul (CI.mem_mul CI.mem_imag (CI.mem_ofReal kappaBox_mem))
    (CI.mem_sub (CI.mem_mul (root_mem hr) (product_mem r h _))
      (CI.mem_mul (conj_mem hr) (shift_mem (product_mem r h) 2 l.val)))

end Polynomials

def slot (j : Fin 20) : Fin 10 := ⟨j.val/2, by omega⟩
def isValue (j : Fin 20) := j.val % 2 = 0
instance (j : Fin 20) : Decidable (isValue j) := inferInstanceAs (Decidable (j.val % 2 = 0))
def finRes (i : Fin 10) : Fin 15 := ⟨i.val + 1, by omega⟩
theorem finRes_eq : ∀ i, residue (finRes i) = (finiteNodes i : ℤ) := by decide +kernel

/-- Raw columns in value/derivative order, including both origin columns and P. -/
def column (i : Fin 23) (l : Fin 31) : ℂ :=
  if i = 22 then fourierCoeff l else
  if i.val % 2 = 0 then cCoefficient (localNodes ⟨i.val/2 % 11, by omega⟩) l
  else dCoefficient (localNodes ⟨i.val/2 % 11, by omega⟩) l

def columnBox (i : Fin 23) (l : Fin 31) := cbox Data.atoms i l
def columnMagBox (i : Fin 23) (l : Fin 31) := box Data.atomNorm i l

theorem raw_coefficient_identity (a : ℤ) (ha : a ∈ mod36Residues) (l : Fin 31) :
    cCoefficient a l = Q a * (finiteCWave a l + D a * finiteDWave a l) ∧
    dCoefficient a l = Q a * finiteDWave a l := by
  have hn : (Q a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Q_pos ha).ne'
  have h : 0 ≤ a ∧ a < 36 := (by decide +kernel : ∀ t ∈ mod36Residues, 0 ≤ t ∧ t < 36) a ha
  unfold finiteCWave finiteDWave
  rw [Int.emod_eq_of_lt h.1 h.2]
  constructor <;> field_simp
  ring

private def rawColumn (i : Fin 23) (l : Fin 31) : CI :=
  if i = 22 then productB (-1) l.val else
  if i.val % 2 = 0 then rawC (localNodes ⟨i.val/2 % 11, by omega⟩) l
  else rawD (localNodes ⟨i.val/2 % 11, by omega⟩) l

private lemma rawColumn_mem (i : Fin 23) (l : Fin 31) :
    (rawColumn i l).Mem (column i l) := by
  have h : ∀ a, GoodFactors (localNodes a) ∧ (localNodes a : ℤ) ∈ mod36Residues := by
    decide +kernel
  unfold rawColumn column
  split
  · have he : restPolynomial (-1) = atomPolynomial := by
      unfold restPolynomial atomPolynomial
      rw [Finset.erase_eq_of_notMem (by decide +kernel)]
    rw [LJMod36Spectral.fourierCoeff, ← he]
    exact product_mem _ (by decide +kernel) _
  · split
    · exact rawC_mem _ (h _).1 _
    · exact rawD_mem _ (h _).2 (h _).1 _

private theorem column_checked (i : Fin 23) : ∀ l,
    columnBox i l = rawColumn i l ∧ NormCheck (columnBox i l) (columnMagBox i l) := by
  fin_cases i <;> decide +kernel

theorem columnBox_mem (i : Fin 23) (l : Fin 31) : (columnBox i l).Mem (column i l) := by
  rw [(column_checked i l).1]
  exact rawColumn_mem i l

theorem columnMagBox_mem (i : Fin 23) (l : Fin 31) :
    (columnMagBox i l).Mem ‖column i l‖ :=
  normMem (columnBox_mem _ _) (column_checked i l).2

/- Each integer node power uses the same one-step complex exponential. -/
private def expCB (z : CI) (q : ℤ) :=
  (CI.ofReal (expBox z.re 12)).mul (cisBox z.im q)

private abbrev ExpCheck (z : CI) (q : ℤ) :=
  z.re.abs.hi ≤ scale*512 ∧ (reduced z.im q).abs.hi ≤ scale*4

private lemma expC_mem {a : CI} {z : ℂ} (ha : a.Mem z) (q : ℤ) (h : ExpCheck a q) :
    (expCB a q).Mem (Complex.exp z) := by
  have hi : (reduced a.im q).Mem (z.im - 2*q*Real.pi) := by
    simpa [reduced] using RI.mem_sub ha.2 (RI.mem_mul (RI.mem_point (2*q)) mem_piBox)
  have hb := atMost (RI.mem_abs hi) 4 1 (by decide) (by simpa using h.2)
  norm_num at hb
  have hc := CI.mem_mul (CI.mem_ofReal (smallExp ha.1 h.1)) (mem_cisBox ha.2 q hb)
  rw [Complex.ofReal_exp, ← Complex.exp_add, mul_comm Complex.I, Complex.re_add_im] at hc
  exact hc

def transformedWaveBox (w : WaveBox) (q : ℤ) (n : ℕ) := w.lam.mul ((expCB w.rate q).pow n)
theorem transformedWaveBox_mem {w : WaveBox} {k v t : ℝ} (hw : w.Mem k v t) (q : ℤ)
    (h : w.rate.re.abs.hi ≤ scale*512 ∧ (reduced w.rate.im q).abs.hi ≤ scale*4)
    (n : ℕ) : (transformedWaveBox w q n).Mem (transformedWave k v t n) := by
  rw [transformedWave, mul_comm _ (n:ℂ), Complex.exp_nat_mul]
  exact CI.mem_mul hw.2.1 (CI.mem_pow (expC_mem hw.2.2.2.1 q h) n)

private def freqB (l : Fin 31) := RI.rat ((l.val : ℤ)-15) 18
private lemma freq_mem (l : Fin 31) : (freqB l).Mem (freq l) := by
  simpa [freqB, freq] using RI.mem_rat ((l.val : ℤ)-15) 18 (by decide)

def source (b : Fin 2) := if b = 0 then HDamp else hDamp
private def srcB (b : Fin 2) := if b = 0 then HBox else hBox
private def signedBox (b : Fin 2) (l : Fin 31) : WaveBox :=
  let k := srcB b
  let t := freqB l
  ⟨xB k t, lamB k t, zetaB k HBox t, rateB k HBox t, directB k HBox t⟩
private def turn (b : Fin 2) (l : Fin 31) := integer Data.turns b l
private theorem signed_checks : ∀ b l, DenCheck (srcB b) (freqB l) ∧
    ExpCheck (signedBox b l).rate (turn b l) := by decide +kernel
private lemma signed_mem (b : Fin 2) (l : Fin 31) :
    (signedBox b l).Mem (source b) HDamp (freq l) := by
  have hk : (srcB b).Mem (source b) := by unfold srcB source; split <;> first | exact HBox_mem | exact hBox_mem
  exact wave_mem hk HBox_mem (freq_mem l) (signed_checks b l).1

def valueBox (b : Fin 2) (i : Fin 10) (l : Fin 31) := cbox Data.values (b.val*10+i.val) l
private theorem value_checked (b : Fin 2) : ∀ i l, valueBox b i l =
    transformedWaveBox (signedBox b l) (turn b l) (finiteNodes i) := by
  fin_cases b <;> decide +kernel

theorem valueBox_mem (b : Fin 2) (i : Fin 10) (l : Fin 31) :
    (valueBox b i l).Mem (transformedWave (source b) HDamp (freq l) (finiteNodes i)) := by
  rw [value_checked]
  exact transformedWaveBox_mem (signed_mem b l) _ (signed_checks b l).2 _

def rowWeight (b : Fin 2) (i : Fin 20) (l : Fin 31) : ℂ :=
  let f := transformedWave (source b) HDamp (freq l) (finiteNodes (slot i))
  if isValue i then -f else
    f * ((D (residue (finRes (slot i))) : ℂ) - rateZ (source b) HDamp (freq l))

private def rowB (b : Fin 2) (i : Fin 20) (l : Fin 31) :=
  let f := valueBox b (slot i) l
  if isValue i then f.neg else
    f.mul ((CI.ofReal (DBox (finRes (slot i)))).sub (signedBox b l).rate)

private lemma row_mem (b : Fin 2) (i : Fin 20) (l : Fin 31) :
    (rowB b i l).Mem (rowWeight b i l) := by
  simp only [rowB, rowWeight]
  split
  · exact CI.mem_neg (valueBox_mem _ _ _)
  · exact CI.mem_mul (valueBox_mem _ _ _)
      (CI.mem_sub (CI.mem_ofReal (DBox_mem _)) (signed_mem b l).2.2.2.1)

def project (b : Fin 2) (i : Fin 20) (j : Fin 23) :=
  (∑ l : Fin 31, (rowWeight b i l * column j l).re) / Q (residue (finRes (slot i)))
private def projB (b : Fin 2) (i : Fin 20) (j : Fin 23) :=
  (RI.sum (fun l => ((rowB b i l).mul (columnBox j l)).re)).mul (QBox (finRes (slot i))).invPos
private lemma proj_mem (b : Fin 2) (i : Fin 20) (j : Fin 23) :
    (projB b i j).Mem (project b i j) :=
  mulDiv (RI.mem_sum fun l => CI.mem_re (CI.mem_mul (row_mem b i l) (columnBox_mem j l)))
    (QBox_mem _) (QBox_pos _)

def finiteIndex (j : Fin 20) : Fin 23 := ⟨j.val+2, by omega⟩
def fixedIndex (j : Fin 3) : Fin 23 := if j = 2 then 22 else ⟨j.val, by omega⟩
def fixedSource (j : Fin 3) : Fin 2 := if j = 2 then 1 else 0

def R20 : Matrix (Fin 20) (Fin 20) ℝ := Matrix.of fun i j => project 0 i (finiteIndex j)
def R0 (i : Fin 20) (j : Fin 3) := project (fixedSource j) i (fixedIndex j)
def R20Box (i j : Fin 20) := box Data.matrix i j
def R0Box (i : Fin 20) (j : Fin 3) := box Data.fixed i j

private theorem project_checked (i : Fin 20) :
    (∀ j, R20Box i j = projB 0 i (finiteIndex j)) ∧
    (∀ j, R0Box i j = projB (fixedSource j) i (fixedIndex j)) := by
  fin_cases i <;> decide +kernel

theorem R20Box_mem (i j : Fin 20) : (R20Box i j).Mem (R20 i j) := by
  rw [(project_checked i).1]
  exact proj_mem _ _ _
theorem R0Box_mem (i : Fin 20) (j : Fin 3) : (R0Box i j).Mem (R0 i j) := by
  rw [(project_checked i).2]
  exact proj_mem _ _ _

/- Dyadic right inverses. Each bound is for the column-sum norm. -/
abbrev Mat20 := Matrix (Fin 20) (Fin 20) ℝ
abbrev Mat21 := Matrix (Fin 21) (Fin 21) ℝ
abbrev IntMat := Fin 20 → Fin 20 → ℤ
abbrev BoxMat := Fin 20 → Fin 20 → RI

def UPlus (i j : Fin 20) := integer Data.uPlus i j
def UMinus (i j : Fin 20) := integer Data.uMinus i j
def candidate (u : IntMat) : Mat20 := Matrix.of fun i j => (u i j : ℝ) / scale
private def candB (u : IntMat) (i j : Fin 20) := RI.singleton (u i j)
private def minusB (i j : Fin 20) := (matrixOne i j).sub (R20Box i j)
private def plusB (i j : Fin 20) := (matrixOne i j).add (R20Box i j)
private def residualB (a : BoxMat) (u : IntMat) (i j : Fin 20) :=
  (matrixOne i j).sub (matrixMul a (candB u) i j)

private lemma minus_mem (i j : Fin 20) : (minusB i j).Mem ((1-R20) i j) :=
  RI.mem_sub (matrixOne_mem _ _) (R20Box_mem _ _)
private lemma plus_mem (i j : Fin 20) : (plusB i j).Mem ((1+R20) i j) :=
  RI.mem_add (matrixOne_mem _ _) (R20Box_mem _ _)

private abbrev InverseCheck (a : BoxMat) (u : IntMat) (k e : ℤ) :=
  (∀ j, matrixColBound (candB u) j ≤ k) ∧ (∃ j, matrixColBound (candB u) j = k) ∧
  (∀ j, matrixColBound (residualB a u) j ≤ e) ∧ e < scale

private theorem checkPlus : InverseCheck minusB UPlus Data.normPlus Data.errorPlus := by
  decide +kernel
private theorem checkMinus : InverseCheck plusB UMinus Data.normMinus Data.errorMinus := by
  decide +kernel

private lemma certified {A : Mat20} {a : BoxMat} (ha : ∀ i j, (a i j).Mem (A i j))
    (u : IntMat) {k e : ℤ} (h : InverseCheck a u k e) :
    IsUnit A ∧ (k:ℝ)/scale / (1 + (e:ℝ)/scale) ≤ matNorm A⁻¹ ∧
    matNorm A⁻¹ ≤ (k:ℝ)/scale / (1 - (e:ℝ)/scale) := by
  have hu : ∀ i j, (candB u i j).Mem (candidate u i j) := fun _ _ => RI.mem_singleton _
  have hk := matrixNorm_bound hu h.1
  have he := matrixNorm_bound (A := 1-A*candidate u) (a := residualB a u)
    (fun i j => RI.mem_sub (matrixOne_mem i j) (matrixMul_mem ha hu i j)) h.2.2.1
  have he' : (e:ℝ)/scale < 1 := (div_lt_one scale_pos).mpr (by exact_mod_cast h.2.2.2)
  have hi := isUnit_of_right_residual A _ (he.trans_lt he')
  refine ⟨hi, ?_, inverse_bound_of_right_residual _ _ _ _ hk he he'⟩
  have hl : (k:ℝ)/scale ≤ matNorm (candidate u) := by
    obtain ⟨j,hj⟩ := h.2.1
    rw [← hj]
    apply le_trans _ (colNorm_le_matNorm _ j)
    unfold matrixColBound colNorm
    simp only [Int.cast_sum, Finset.sum_div, candidate, Matrix.of_apply, candB, RI.singleton,
      RI.abs, Int.cast_max, Int.cast_neg, abs_div, abs_of_pos scale_pos]
    simp only [abs_eq_max_neg, le_refl]
  have hpos := (matNorm_nonneg _).trans he
  apply (div_le_iff₀ (by positivity : 0 < 1 + (e:ℝ)/scale)).mpr
  have hid : candidate u = A⁻¹ + -(A⁻¹ * (1 - A*candidate u)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hi), Matrix.one_mul]
    abel
  have hneg (M : Mat20) : matNorm (-M) = matNorm M  := by
    have hn : colNorm (-M) = colNorm M := by funext j; simp [colNorm]
    rw [matNorm, matNorm, hn]
  apply hl.trans
  conv_lhs => rw [hid]
  refine (matNorm_add _ _).trans ?_
  rw [hneg, mul_add, mul_one]
  exact add_le_add le_rfl ((matNorm_mul _ _).trans (mul_le_mul_of_nonneg_left he (matNorm_nonneg _)))

theorem inverse_plus_interval : IsUnit (1 - R20) ∧
    (Data.normPlus:ℝ)/scale / (1 + (Data.errorPlus:ℝ)/scale) ≤ matNorm (1-R20)⁻¹ ∧
    matNorm (1-R20)⁻¹ ≤ (Data.normPlus:ℝ)/scale / (1 - (Data.errorPlus:ℝ)/scale) :=
  certified minus_mem UPlus checkPlus

theorem inverse_minus_interval : IsUnit (1 + R20) ∧
    (Data.normMinus:ℝ)/scale / (1 + (Data.errorMinus:ℝ)/scale) ≤ matNorm (1+R20)⁻¹ ∧
    matNorm (1+R20)⁻¹ ≤ (Data.normMinus:ℝ)/scale / (1 - (Data.errorMinus:ℝ)/scale) :=
  certified plus_mem UMinus checkMinus

theorem one_sub_R20_isUnit : IsUnit (1-R20) := inverse_plus_interval.1
theorem one_add_R20_isUnit : IsUnit (1+R20) := inverse_minus_interval.1
theorem inv_one_sub_R20_norm : matNorm (1-R20)⁻¹ ≤ 1616/100 :=
  inverse_plus_interval.2.2.trans (by norm_num [Data.normPlus, Data.errorPlus, scale])
theorem inv_one_add_R20_norm : matNorm (1+R20)⁻¹ ≤ 389/100 :=
  inverse_minus_interval.2.2.trans (by norm_num [Data.normMinus, Data.errorMinus, scale])

/- On the origin coordinate extend R by zero and the two inverses by one. -/
def block (c : ℝ) (A : Mat20) : Mat21 := Matrix.of <|
  Fin.cons (Fin.cons c (fun _ : Fin 20 => (0:ℝ)))
    (fun i : Fin 20 => Fin.cons 0 (fun j => A i j))
def R21 := block 0 R20

private lemma block_mul (A B : Mat20) : block 1 A * block 1 B = block 1 (A*B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ]
private lemma block_one : block 1 1 = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block, Matrix.one_apply, eq_comm]
theorem block_sub : 1 - R21 = block 1 (1-R20) := by
  rw [← block_one]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [R21, block]
theorem block_add : 1 + R21 = block 1 (1+R20) := by
  rw [← block_one]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [R21, block]

private lemma block_inverse {A : Mat20} (ha : IsUnit A) {b : ℝ} (hb : 1 ≤ b)
    (h : matNorm A⁻¹ ≤ b) : IsUnit (block 1 A) ∧ matNorm (block 1 A)⁻¹ ≤ b := by
  have he : block 1 A * block 1 A⁻¹ = 1 := by
    rw [block_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp ha), block_one]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse he), ?_⟩
  rw [Matrix.inv_eq_right_inv he]
  apply matNorm_le
  intro j
  cases j using Fin.cases with
  | zero => simpa [colNorm, Fin.sum_univ_succ, block] using hb
  | succ j =>
    have hc := (colNorm_le_matNorm _ j).trans h
    simpa [colNorm, Fin.sum_univ_succ, block] using hc

theorem one_sub_R21_isUnit : IsUnit (1-R21) := by
  rw [block_sub]
  exact (block_inverse one_sub_R20_isUnit (by norm_num) inv_one_sub_R20_norm).1
theorem one_add_R21_isUnit : IsUnit (1+R21) := by
  rw [block_add]
  exact (block_inverse one_add_R20_isUnit (by norm_num) inv_one_add_R20_norm).1
theorem inv_one_sub_R21_norm : matNorm (1-R21)⁻¹ ≤ Nplus := by
  rw [block_sub]
  exact (block_inverse one_sub_R20_isUnit (by norm_num) inv_one_sub_R20_norm).2
theorem inv_one_add_R21_norm : matNorm (1+R21)⁻¹ ≤ Nminus := by
  rw [block_add]
  exact (block_inverse one_add_R20_isUnit (by norm_num) inv_one_add_R20_norm).2

/- Finite targets. Positive and negative powers are evaluated after removing
   exp(-x), so the common weight is exp((πH-c)s) even at the last node. -/
abbrev vs := LJMod36Operators.vs
def vsBox : ℕ → RI → RI
  | 0, x => (RI.point 1).mul x.invPos
  | n+1, x => ((RI.point 1).add ((RI.point (n+1 : ℕ)).mul (vsBox n x))).mul x.invPos

theorem vsBox_mem (n : ℕ) {x : ℝ} {a : RI} (ha : a.Mem x) (h : 0 < a.lo) :
    (vsBox n a).Mem (vs n x) := by
  induction n with
  | zero => exact mulDiv oneMem ha h
  | succ n ih => exact mulDiv (RI.mem_add oneMem (RI.mem_mul (natMem (n+1)) ih)) ha h

def xNode (i : Fin 10) := cScale * finiteNodes i
def xNodeBox (i : Fin 10) := cScaleBox.mul (RI.point (finiteNodes i))
def steps (i : Fin 10) := Data.steps.getD i.val 0
private def weightB (i : Fin 10) :=
  ((piBox.mul HBox).sub cScaleBox).mul (RI.point (finiteNodes i))
private theorem node_checks : ∀ i, 0 < (xNodeBox i).lo ∧
    100 * scale ≤ 2^steps i * (xNodeBox i).lo ∧
    2^steps i * (xNodeBox i).hi ≤ 200 * scale ∧
    (weightB i).abs.hi ≤ scale*512 := by decide +kernel
private lemma x_mem (i : Fin 10) : (xNodeBox i).Mem (xNode i) :=
  RI.mem_mul cScaleBox_mem (natMem _)

def eNodeBox (i : Fin 10) (n : ℕ) := scaledExpIntBox n (steps i) (xNodeBox i)
theorem eNodeBox_mem (i : Fin 10) {n : ℕ} (hn : 0 < n) :
    (eNodeBox i n).Mem (scaledExpInt n (xNode i)) := by
  obtain ⟨hp,hl,hu,_⟩ := node_checks i
  have ha := x_mem i
  have hl' : 100 * (scale:ℝ) ≤ (2:ℝ)^steps i * (xNodeBox i).lo := by exact_mod_cast hl
  have hu' : (2:ℝ)^steps i * (xNodeBox i).hi ≤ 200 * (scale:ℝ) := by exact_mod_cast hu
  apply mem_scaledExpIntBox hn _ ha (RI.pos_of_lo_pos ha hp)
  · apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith only [hl', mul_le_mul_of_nonneg_left ha.1 (by positivity : (0:ℝ) ≤ 2^steps i)]
  · right
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    linarith only [hu', mul_le_mul_of_nonneg_left ha.2 (by positivity : (0:ℝ) ≤ 2^steps i)]

def jetCoord (j : Fin 20) (a b : ℝ) :=
  let i := slot j
  let w := Real.exp ((Real.pi * HDamp - cScale) * finiteNodes i)
  let y := w * a
  let dy := w * (Real.pi * HDamp * a - cScale * b)
  (if isValue j then y else dy - D (residue (finRes i)) * y) / Q (residue (finRes i))

private def jetB (j : Fin 20) (a b : RI) :=
  let i := slot j
  let w := expBox (weightB i) 12
  let y := w.mul a
  let dy := w.mul (((piBox.mul HBox).mul a).sub (cScaleBox.mul b))
  (if isValue j then y else dy.sub ((DBox (finRes i)).mul y)).mul (QBox (finRes i)).invPos

private lemma jet_mem (j : Fin 20) {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (jetB j a b).Mem (jetCoord j x y) := by
  have hw := smallExp (RI.mem_mul (RI.mem_sub (RI.mem_mul mem_piBox HBox_mem) cScaleBox_mem)
    (natMem (finiteNodes (slot j)))) (node_checks (slot j)).2.2.2
  have hy := RI.mem_mul hw ha
  have hd := RI.mem_mul hw (RI.mem_sub (RI.mem_mul (RI.mem_mul mem_piBox HBox_mem) ha)
    (RI.mem_mul cScaleBox_mem hb))
  simp only [jetCoord, jetB]
  apply mulDiv _ (QBox_mem _) (QBox_pos _)
  split
  · exact hy
  · exact RI.mem_sub hd (RI.mem_mul (DBox_mem _) hy)

def signedMoment (x y : ℝ) := CposVal*x - CnegVal*y
private def momB (a b : RI) := (CposBox.mul a).sub (CnegBox.mul b)
private lemma mom_mem {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (momB a b).Mem (signedMoment x y) :=
  RI.mem_sub (RI.mem_mul CposBox_mem ha) (RI.mem_mul CnegBox_mem hb)

def y1_fin (j : Fin 20) :=
  let x := xNode (slot j)
  jetCoord j (signedMoment (vs 5 x) (vs 2 x)) (signedMoment (vs 6 x) (vs 3 x))
def y2_fin (j : Fin 20) :=
  let x := xNode (slot j)
  (-jetCoord j (signedMoment (scaledExpInt 6 x) (scaledExpInt 3 x))
    (signedMoment (scaledExpInt 5 x) (scaledExpInt 2 x)))

def y1Box (j : Fin 20) := Data.y1.getD j.val (RI.point 0)
def y2Box (j : Fin 20) := Data.y2.getD j.val (RI.point 0)

private theorem targets_checked (i : Fin 10) : ∀ j : Fin 20, slot j = i →
    y1Box j = jetB j (momB (vsBox 5 (xNodeBox i)) (vsBox 2 (xNodeBox i)))
      (momB (vsBox 6 (xNodeBox i)) (vsBox 3 (xNodeBox i))) ∧
    y2Box j = (jetB j (momB (eNodeBox i 6) (eNodeBox i 3))
      (momB (eNodeBox i 5) (eNodeBox i 2))).neg := by
  fin_cases i <;> decide +kernel

theorem y1Box_mem (j : Fin 20) : (y1Box j).Mem (y1_fin j) := by
  rw [(targets_checked _ j rfl).1]
  have hv := fun n => vsBox_mem n (x_mem (slot j)) (node_checks _).1
  exact jet_mem _ (mom_mem (hv 5) (hv 2)) (mom_mem (hv 6) (hv 3))
theorem y2Box_mem (j : Fin 20) : (y2Box j).Mem (y2_fin j) := by
  rw [(targets_checked _ j rfl).2]
  exact RI.mem_neg (jet_mem _ (mom_mem (eNodeBox_mem _ (by decide : 0 < 6))
    (eNodeBox_mem _ (by decide : 0 < 3))) (mom_mem (eNodeBox_mem _ (by decide : 0 < 5))
    (eNodeBox_mem _ (by decide : 0 < 2))))

def plus_rhs (j : Fin 20) := 2*C0Val*R0 j 0 + y1_fin j + y2_fin j
def minus_rhs (j : Fin 20) := 2*C_abs*R0 j 2 + y1_fin j - y2_fin j
def p_sol := (1-R20)⁻¹ *ᵥ plus_rhs
def m_sol := (1+R20)⁻¹ *ᵥ minus_rhs
def a1_fin : FiniteSpace := WithLp.toLp 1 (Fin.cons C0Val (fun i => (p_sol i + m_sol i)/2))
def a2_fin : FiniteSpace := WithLp.toLp 1 (Fin.cons C0Val (fun i => (p_sol i - m_sol i)/2))
def C0Box := RI.rat 12471189 (10^6)
def CabsBox := RI.rat 116604 (10^6)
theorem C0Box_mem : C0Box.Mem C0Val := by
  have h := RI.mem_rat 12471189 (10^6) (by decide)
  norm_num [C0Box,C0Val] at h ⊢
  exact h
theorem CabsBox_mem : CabsBox.Mem C_abs := by
  have h := RI.mem_rat 116604 (10^6) (by decide)
  norm_num [CabsBox,C_abs] at h ⊢
  exact h
private def rhsP (j : Fin 20) :=
  ((((RI.point 2).mul C0Box).mul (R0Box j 0)).add (y1Box j)).add (y2Box j)
private def rhsM (j : Fin 20) :=
  ((((RI.point 2).mul CabsBox).mul (R0Box j 2)).add (y1Box j)).sub (y2Box j)

private def midP (j : Fin 20) := Data.midPlus.getD j.val 0
private def midM (j : Fin 20) := Data.midMinus.getD j.val 0
private def solveResidual (a : BoxMat) (b : Fin 20 → RI) (m : Fin 20 → ℤ) :=
  RI.sum fun i => ((b i).sub (RI.sum fun j => (a i j).mul (RI.singleton (m j)))).abs

private lemma solve_mem {A : Mat20} {a : BoxMat} (ha : ∀ i j, (a i j).Mem (A i j))
    {b : Fin 20 → RI} {y : Fin 20 → ℝ} (hb : ∀ i, (b i).Mem (y i))
    (m : Fin 20 → ℤ) (hu : IsUnit A) (k : ℕ) (hk : matNorm A⁻¹ ≤ k)
    (e : ℤ) (he : (solveResidual a b m).hi ≤ e) (i : Fin 20) :
    ((RI.singleton (m i)).widen (e*k)).Mem ((A⁻¹ *ᵥ y) i) := by
  let x : Fin 20 → ℝ := fun j => (m j : ℝ) / scale
  let r := y - A *ᵥ x
  have hr : (solveResidual a b m).Mem (∑ j, |r j|) := by
    unfold solveResidual
    refine RI.mem_sum fun j => ?_
    rw [show r j = y j - (A *ᵥ x) j from rfl, Matrix.mulVec_apply_eq_sum]
    exact RI.mem_abs (RI.mem_sub (hb j)
      (RI.mem_sum (x := fun l => A j l * x l) fun l => RI.mem_mul (ha j l) (RI.mem_singleton (m l))))
  have hnorm : ∑ j, |r j| ≤ (e:ℝ)/scale :=
    (RI.le_upper hr).trans (div_le_div_of_nonneg_right (by exact_mod_cast he) scale_pos.le)
  have hid : A⁻¹ *ᵥ r = A⁻¹ *ᵥ y - x := by
    unfold r
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hu), Matrix.one_mulVec]
  apply RI.mem_widen (RI.mem_singleton _)
  change |(A⁻¹ *ᵥ y - x) i| ≤ _
  rw [← hid]
  have hop := (l1Op A⁻¹).le_opNorm (WithLp.toLp 1 r)
  rw [← matNorm_eq_opNorm] at hop
  change ‖WithLp.toLp 1 (A⁻¹ *ᵥ r)‖ ≤ _ at hop
  simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs] at hop
  refine (Finset.single_le_sum (fun j _ => abs_nonneg ((A⁻¹ *ᵥ r) j))
    (Finset.mem_univ i)).trans (hop.trans ?_)
  refine (mul_le_mul hk hnorm (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

private theorem plusResidual : (solveResidual minusB rhsP midP).hi ≤ Data.residualPlus := by
  decide +kernel
private theorem minusResidual : (solveResidual plusB rhsM midM).hi ≤ Data.residualMinus := by
  decide +kernel

private def pBox (j : Fin 20) := (RI.singleton (midP j)).widen (Data.residualPlus*17)
private def mBox (j : Fin 20) := (RI.singleton (midM j)).widen (Data.residualMinus*4)

private lemma p_mem (j : Fin 20) : (pBox j).Mem (p_sol j) :=
  solve_mem (b := rhsP) (y := plus_rhs) minus_mem
    (fun i => RI.mem_add (RI.mem_add (RI.mem_mul (RI.mem_mul twoMem C0Box_mem) (R0Box_mem i 0))
      (y1Box_mem i)) (y2Box_mem i))
    midP one_sub_R20_isUnit 17 (inv_one_sub_R20_norm.trans (by norm_num)) _ plusResidual j

private lemma m_mem (j : Fin 20) : (mBox j).Mem (m_sol j) :=
  solve_mem (b := rhsM) (y := minus_rhs) plus_mem
    (fun i => RI.mem_sub (RI.mem_add (RI.mem_mul (RI.mem_mul twoMem CabsBox_mem) (R0Box_mem i 2))
      (y1Box_mem i)) (y2Box_mem i))
    midM one_add_R20_isUnit 4 (inv_one_add_R20_norm.trans (by norm_num)) _ minusResidual j

def a1Box (j : Fin 21) := Data.a1.getD j.val (RI.point 0)
def a2Box (j : Fin 21) := Data.a2.getD j.val (RI.point 0)

private theorem coords : ∀ j : Fin 20,
    a1Box j.succ = ((pBox j).add (mBox j)).divNat 2 ∧
    a2Box j.succ = ((pBox j).sub (mBox j)).divNat 2 := by decide +kernel

private lemma half_mem {a : RI} {x : ℝ} (ha : a.Mem x) : (a.divNat 2).Mem (x/2) := by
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

private def vectorB (a : Fin 21 → RI) := RI.sum fun i => (a i).abs
private lemma vector_mem {a : Fin 21 → RI} {x : FiniteSpace} (h : ∀ j, (a j).Mem (x j)) :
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

private def resEquiv : Fin 15 ≃ Residue := Equiv.ofBijective resIdx (by
  constructor
  · have h : ∀ i j, residue i = residue j → i = j := by decide +kernel
    exact fun i j he => h i j (congrArg Subtype.val he)
  · intro r
    obtain ⟨i, hi⟩ := (show r.val ∈ Set.range residue by rw [residue_range]; exact r.property)
    exact ⟨i, Subtype.ext hi⟩)

def tailFirst (a : Fin 15) := (first (resIdx a)).toNat
private theorem first_eq : ∀ a, (tailFirst a : ℤ) = first (resIdx a) := by decide +kernel
private theorem radius_fin (i : Fin 10) : radius (fNode i) = (finiteNodes i:ℝ) := by
  simp [radius,fNode]

private theorem mod_fin : ∀ i, (fNode i).val % 36 = residue (finRes i) := by decide +kernel

def magLam (f : Fin 3) (j : Fin 16) := box Data.lamNorm f j
def magRate (f : Fin 3) (j : Fin 16) := box Data.rateNorm f j
private def decB (f : Fin 3) (j : Fin 16) := expBox (wavesBox f j).rate.re 12

private theorem wave_checks : ∀ f j,
    NormCheck (wavesBox f j).lam (magLam f j) ∧
    NormCheck (wavesBox f j).rate (magRate f j) ∧
    (wavesBox f j).rate.re.abs.hi ≤ scale*512 ∧
    0 < ((RI.point 1).sub ((decB f j).pow 36)).lo := by decide +kernel

private lemma lam_mem (f : Fin 3) (j : Fin 16) :
    (magLam f j).Mem ‖lambda (kVal f) (sample j)‖ :=
  normMem (wavesBox_mem f j).2.1 (wave_checks f j).1
private lemma rate_mem (f : Fin 3) (j : Fin 16) :
    (magRate f j).Mem ‖rateZ (kVal f) (vVal f) (sample j)‖ :=
  normMem (wavesBox_mem f j).2.2.2.1 (wave_checks f j).2.1

private theorem rate_re (k v t : ℝ) :
    (rateZ k v t).re = -rate k v (Xwave k t) := by
  simp [rateZ, zeta, rate]

private lemma dec_mem (f : Fin 3) (j : Fin 16) (n : ℕ) :
    ((decB f j).pow n).Mem
      (Real.exp (-rate (kVal f) (vVal f) (Xwave (kVal f) (sample j)) * n)) := by
  rw [← rate_re, mul_comm, Real.exp_nat_mul]
  exact RI.mem_pow (smallExp (wavesBox_mem f j).2.2.2.1.1 (wave_checks f j).2.2.1) n

def nodeTerm (k v t : ℝ) (a : Fin 15) (n : ℕ) :=
  (1 + |D (residue a)| + ‖rateZ k v t‖) * Real.exp (-rate k v (Xwave k t) * n) / Q (residue a)
private def nodeTermB (f : Fin 3) (j : Fin 16) (a : Fin 15) (n : ℕ) :=
  (((((RI.point 1).add (DBox a).abs).add (magRate f j)).mul
    ((decB f j).pow n))).mul (QBox a).invPos

private lemma term_mem (f : Fin 3) (j : Fin 16) (a : Fin 15) (n : ℕ) :
    (nodeTermB f j a n).Mem (nodeTerm (kVal f) (vVal f) (sample j) a n) :=
  mulDiv (RI.mem_mul (RI.mem_add (RI.mem_add oneMem (RI.mem_abs (DBox_mem _)))
    (rate_mem _ _)) (dec_mem _ _ _)) (QBox_mem _) (QBox_pos _)

private lemma pair_eq {k : ℝ} (hk : 0 < k) (v t : ℝ) (a : Fin 15) (n : ℕ) :
    envelope k v (residue a) n 0 t + envelope k v (residue a) n 1 t =
      ‖lambda k t‖ * nodeTerm k v t a n := by
  simp only [envelope, psi, nodeTerm, rateZ, zeta_norm hk, lambda_norm hk,
    ite_true, one_ne_zero, ite_false]
  ring

private lemma tail_eq {k : ℝ} (hk : 0 < k) (t : ℝ) :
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

private lemma finite_eq (t : ℝ) :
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
private def rawPsi (f : Fin 3) (j : Fin 16) :=
  if f = 2 then (magLam f j).mul (RI.sum fun i => nodeTermB f j (finRes i) (finiteNodes i))
  else ((magLam f j).mul (RI.sum fun a => nodeTermB f j a (tailFirst a))).mul
    ((RI.point 1).sub ((decB f j).pow 36)).invPos
private theorem psi_checked (f : Fin 3) : ∀ j, psiBox f j = rawPsi f j := by
  fin_cases f <;> decide +kernel

theorem psiBox_finite (j : Fin 16) : (psiBox 2 j).Mem (finiteEnvelope (sample j)) := by
  rw [finite_eq, psi_checked, rawPsi, ite_eq_left rfl]
  exact RI.mem_mul (lam_mem 2 j) (RI.mem_sum fun i => term_mem 2 j (finRes i) (finiteNodes i))

private lemma psi_tail (f : Fin 3) (h : f ≠ 2) (j : Fin 16) :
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
private lemma sample_abs (l : Fin 31) : sample (magnitudeIndex l) = |freq l| := by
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

private def dotB (i : Fin 23) (v : Fin 16 → RI) :=
  RI.sum fun l => (columnMagBox i l).mul (v (magnitudeIndex l))
private lemma dot_mem (i : Fin 23) {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (dotB i v).Mem (atomCap (column i) M) := by
  apply RI.mem_sum
  intro l
  apply RI.mem_mul (columnMagBox_mem i l)
  rw [← sample_abs]
  exact h _

private def finiteB (v : Fin 16 → RI) : RI :=
  ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => (dotB (fIdx i) v).lo),
   Finset.univ.sup' Finset.univ_nonempty (fun i => (dotB (fIdx i) v).hi)⟩

private lemma finite_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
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
private def cutB (l : Fin 31) (j : ℕ) := (freqB l).abs.imin (RI.rat j 18)
private def massB (l : Fin 31) (d : Fin 2) (j : ℕ) :=
  if d = 0 then ((piBox.pow 2).mul
    ((((freqB l).abs.sub (cutB l j)).pow 2).sub
      (((freqB l).abs.sub (cutB l (j+1))).pow 2))).divNat 2
  else piBox.mul ((cutB l (j+1)).sub (cutB l j))

private lemma mass_mem (l : Fin 31) (d : Fin 2) (j : ℕ) :
    (massB l d j).Mem (mass l d j) := by
  have ht := RI.mem_abs (freq_mem l)
  have hc (i : ℕ) : (cutB l i).Mem (cut l i) :=
    RI.mem_min ht (by simpa [band] using RI.mem_rat i 18 (by decide))
  unfold massB mass
  split
  · exact half_mem (RI.mem_mul (RI.mem_pow mem_piBox 2)
      (RI.mem_sub (RI.mem_pow (RI.mem_sub ht (hc _)) _) (RI.mem_pow (RI.mem_sub ht (hc _)) _)))
  · exact RI.mem_mul mem_piBox (RI.mem_sub (hc _) (hc _))

private def bandWeightB (d : Fin 2) (j : Fin 15) :=
  RI.sum fun l => (columnMagBox 22 l).mul (massB l d j.val)
private def bandB (d : Fin 2) (v : Fin 16 → RI) :=
  RI.sum fun j => (bandWeightB d j).mul (v j.succ)
private def tailB (v : Fin 16 → RI) := (bandB 0 v).imax (bandB 1 v)

private lemma band_mem (d : Fin 2) {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (bandB d v).Mem (bandCap d M) := by
  unfold bandCap
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply RI.mem_sum
  intro j
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  exact RI.mem_mul (RI.mem_sum fun l => RI.mem_mul (columnMagBox_mem 22 l) (mass_mem l d _)) (h j.succ)

private lemma tail_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
    (h : ∀ j, (v j).Mem (M (sample j))) : (tailB v).Mem (tailCap M) :=
  RI.mem_max (band_mem _ h) (band_mem _ h)

def weightMax (z : Fin 16 → ℝ) :=
  max (∑ j, wc j * z j) (∑ j, wd j * z j)
private def weightMaxB (v : Fin 16 → RI) :=
  (RI.sum fun j => (wcBox j).mul (v j)).imax (RI.sum fun j => (wdBox j).mul (v j))
private lemma weight_mem {z : Fin 16 → ℝ} {v : Fin 16 → RI} (h : ∀ j, (v j).Mem (z j)) :
    (weightMaxB v).Mem (weightMax z) :=
  RI.mem_max (RI.mem_sum fun j => RI.mem_mul (wcBox_mem _) (h j))
    (RI.mem_sum fun j => RI.mem_mul (wdBox_mem _) (h j))

def normB_disc := weightMax (fun j => finiteEnvelope (sample j))
/-- The diagnostic matrix includes the derivative at the origin even though
    that column is absent from the 21-dimensional unknown. -/
def allFinite (M : ℝ → ℝ) := max (finiteCap M) (atomCap (column 1) M)
private def allFiniteB (v : Fin 16 → RI) := (finiteB v).imax (dotB 1 v)
private lemma allFinite_mem {v : Fin 16 → RI} {M : ℝ → ℝ}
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

private theorem band_checks : (tailB (psiBox 2)).hi ≤ scale * 335 ∧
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
private def levelB (i : Fin 6) := RI.rat (levelNum i) 2
private lemma level_mem (i : Fin 6) : (levelB i).Mem (level i) := by
  simpa only [levelB,level,Nat.cast_ofNat,Int.cast_natCast] using RI.mem_rat (levelNum i) 2 (by decide)

private def directMag (j : Fin 16) := box Data.directNorm 0 j
private def directCurveB (i : Fin 6) (j : Fin 16) := box Data.da i j
private def dualCurveB (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  box (if f = 0 then Data.db else Data.hat) i j
private def dualArg (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  (wavesBox f j).rate.re.mul (levelB i)
private def directArg (i : Fin 6) (j : Fin 16) := (wavesHighBox j).direct.re.mul (levelB i)
private abbrev DualCheck (f : Fin 3) (i : Fin 6) (j : Fin 16) :=
  (dualArg f i j).abs.hi ≤ scale*512 ∧
    dualCurveB f i j = (((magRate f j).pow 2).mul (magLam f j)).mul (expBox (dualArg f i j) 12)
private theorem curves_checked (i : Fin 6) : ∀ j, DualCheck 0 i j ∧ DualCheck 1 i j ∧
    NormCheck (wavesHighBox j).direct (directMag j) ∧
    (directArg i j).abs.hi ≤ scale*512 ∧
    directCurveB i j = ((directMag j).pow 2).mul (expBox (directArg i j) 12) := by
  fin_cases i <;> decide +kernel

private lemma direct_curve (i : Fin 6) (j : Fin 16) :
    (directCurveB i j).Mem (phaseHat HDamp (level i) (sample j)) := by
  obtain ⟨_,_,hn,hb,he⟩ := curves_checked i j
  rw [he]
  have h := (wavesHighBox_mem j).2.2.2.2
  have hm := RI.mem_mul (RI.mem_pow (normMem h hn) 2)
    (smallExp (RI.mem_mul h.1 (level_mem i)) hb)
  rw [Complex.sq_norm, Complex.normSq_apply] at hm
  simpa only [directArg,directZ,phaseHat,weight,sq] using hm

private lemma dual_curve (f : Fin 3) (hf : f = 0 ∨ f = 1) (i : Fin 6) (j : Fin 16) :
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
private def lB (i : Fin 6) := ((allFiniteB (directCurveB i)).add (allFiniteB (dualCurveB 0 i))).divNat 2
private def vhatB (i : Fin 6) := (dotB 22 (dualCurveB 1 i)).divNat 2

private lemma l_mem (i : Fin 6) : (lB i).Mem (L_disc (level i)) :=
  half_mem (RI.mem_add (allFinite_mem (M := phaseHat HDamp (level i)) (direct_curve i))
    (allFinite_mem (M := dualHat HDamp (level i)) (dual_curve 0 (.inl rfl) i)))

private lemma vhat_mem (i : Fin 6) : (vhatB i).Mem (Vhat_disc (level i)) :=
  half_mem (dot_mem 22 (M := dualHat hDamp (level i)) (dual_curve 1 (.inr rfl) i))

private lemma constant_band (d : Fin 2) (x : ℝ) :
    bandCap d (fun _ => x) = bandCap d (fun _ => 1) * x := by
  unfold bandCap
  simp_rw [mul_one, ← Finset.sum_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

private def totalB := RI.rat 118906513 (10^6)
private theorem signed_weight_check : ∀ d : Fin 2,
    0 ≤ (bandB d (fun _ => RI.point 1)).lo ∧
    (bandB d (fun _ => RI.point 1)).hi ≤ totalB.hi := by decide +kernel
private def totalWeight : RI := ⟨0,totalB.hi⟩
private lemma constant_tail {a : RI} {x : ℝ} (h : a.Mem x) :
    (totalWeight.mul a).Mem (tailCap (fun _ => x)) := by
  have h' (d) : totalWeight.Mem (bandCap d (fun _ => 1)) :=
    RI.mem_of_subset (band_mem (M := fun _ => 1) (v := fun _ => RI.point 1) d (fun _ => oneMem))
      (signed_weight_check d).1 (signed_weight_check d).2
  unfold tailCap
  rw [constant_band,constant_band 1]
  have hm := RI.mem_max (RI.mem_mul (h' 0) h) (RI.mem_mul (h' 1) h)
  simpa only [RI.imax,max_self] using hm

private def peakIdx (i : Fin 6) : Fin 16 := if i = 0 then 0 else 15
private def tB (i : Fin 6) :=
  ((totalWeight.mul ((piBox.mul (RI.rat 5 6)).pow 2)).add
    (totalWeight.mul (dualCurveB 1 i (peakIdx i)))).divNat 2

private lemma t_mem (i : Fin 6) : (tB i).Mem (T_disc (level i)) := by
  have h : sample (peakIdx i) = (if level i = 0 then 0 else 5/6) := by
    fin_cases i <;> norm_num [sample,peakIdx,level,levelNum]
  have hd : (dualCurveB 1 i (peakIdx i)).Mem (peak (level i)) := by
    rw [peak, ← h]
    exact dual_curve 1 (.inr rfl) i _
  exact half_mem (RI.mem_add
    (constant_tail (RI.mem_pow (RI.mem_mul mem_piBox (by simpa using RI.mem_rat 5 6 (by decide))) 2))
    (constant_tail hd))

private def lNum : Fin 6 → ℕ := ![1498,4502,1373,22,46,22]
private def lDen : Fin 6 → ℕ := ![1,100,100,1000,10000,1000000]
private def tNum : Fin 6 → ℕ := ![25971,1137,773,408,408,408]
private theorem level_checks (i : Fin 6) : 0 < lDen i ∧
    (lB i).hi * lDen i ≤ scale * lNum i ∧ (tB i).hi ≤ scale * tNum i := by
  fin_cases i <;> decide +kernel

private lemma level_bounds (i : Fin 6) :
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
private lemma scale_eq : LJMod36Operators.cScale = cScale := by
  unfold LJMod36Operators.cScale cScale tStar bGeom
  rw [div_div_eq_mul_div, mul_div_assoc]

private lemma pos_moment (n : ℕ) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    weightedMoment v n s =
      Real.exp ((Real.pi*v-cScale)*s) * vs n (cScale*s) := by
  rw [weightedMoment,scale_eq,moment_nat n (mul_pos cScale_pos hs),weight,
    ← mul_assoc,← Real.exp_add,sub_mul,sub_eq_add_neg]

private lemma neg_moment (n : ℕ) (v s : ℝ) :
    weightedMoment v (-(n:ℤ)) s =
      Real.exp ((Real.pi*v-cScale)*s) * scaledExpInt n (cScale*s) := by
  rw [weightedMoment,scale_eq,moment_neg,weight,← mul_assoc,← Real.exp_add,sub_mul,sub_eq_add_neg]
  rfl

private def decayB := cScaleBox.sub (piBox.mul hBox)
private lemma decay_mem : decayB.Mem decay := by
  rw [decay,scale_eq]
  exact RI.mem_sub cScaleBox_mem (RI.mem_mul mem_piBox hBox_mem)

private def physB (s : RI) :=
  (CposBox.abs.add CnegBox.abs).mul
    ((expBox (decayB.neg.mul s) 12).mul (vsBox 7 (cScaleBox.mul s)))
private abbrev PhysCheck (s : RI) :=
  0 < (cScaleBox.mul s).lo ∧ (decayB.neg.mul s).abs.hi ≤ scale*512

private lemma phys_mem {a : RI} {s : ℝ} (ha : a.Mem s) (hs : 0 < s) (hc : PhysCheck a) :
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
private lemma vw_mem {a : RI} {s : ℝ} (ha : a.Mem s) (hs : 0 < s) (hc : PhysCheck a) :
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

private def periodB := (RI.point 1).sub (expBox (decayB.neg.mul (RI.point 36)) 12)
private lemma period_mem : periodB.Mem (1 - Real.exp (-decay*36)) :=
  RI.mem_sub oneMem (smallExp (RI.mem_mul (RI.mem_neg decay_mem)
    (by simpa using RI.mem_point 36)) (by decide +kernel))

private def rowCapB (a : Fin 15) :=
  (((RI.point 1).add (((piBox.mul hBox).add cScaleBox).add (DBox a).abs)).mul
    (QBox a).invPos).mul (physB (RI.point (tailFirst a)))

private theorem phys_checks : ∀ a, 0 < tailFirst a ∧ PhysCheck (RI.point (tailFirst a)) := by
  decide +kernel

private lemma capRow (a : Fin 15) :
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
private def tailSteps (a : Fin 15) := if tailFirst a < 28 then 1 else 0
private def tx (a : Fin 15) := cScaleBox.mul (RI.point (tailFirst a))
private def te (a : Fin 15) (n : ℕ) := scaledExpIntBox n (tailSteps a) (tx a)
private theorem tail_ready : ∀ a, 100*scale ≤ 2^tailSteps a * (tx a).lo ∧
    (tailSteps a = 0 ∨ 2^tailSteps a * (tx a).hi ≤ 200*scale) := by decide +kernel
private lemma te_mem (a : Fin 15) {n : ℕ} (hn : 0 < n) :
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
private def posB (a b : RI) := (CposBox.mul a).add (CnegBox.mul b)
private lemma pos_mem {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (posB a b).Mem (positiveMoment x y) :=
  RI.mem_add (RI.mem_mul CposBox_mem ha) (RI.mem_mul CnegBox_mem hb)

def absJet (a : Fin 15) (p q : ℝ) :=
  Real.exp (-decay * tailFirst a) * ((1+|D (residue a)| + Real.pi*hDamp)*p + cScale*q) /
    Q (residue a)
private def absJetB (a : Fin 15) (p q : RI) :=
  ((expBox (decayB.neg.mul (RI.point (tailFirst a))) 12).mul
    (((((RI.point 1).add (DBox a).abs).add (piBox.mul hBox)).mul p).add
      (cScaleBox.mul q))).mul (QBox a).invPos

private lemma abs_mem (a : Fin 15) {p q : RI} {x y : ℝ} (hp : p.Mem x) (hq : q.Mem y) :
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
private def firstTargetB (a : Fin 15) :=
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
private theorem slot_eq : ∀ i : Fin 20, fSlot i.succ = slot i ∧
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

private theorem f_apply (u : FiniteSpace) (i : Fin 20) :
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

private lemma target_finite (i : Fin 20) (p q : ℤ) (x y : ℝ)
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

theorem y2_eq (i : Fin 20) :
    -finiteTarget (target CposVal CnegVal (-6) (-3) HDamp) i.succ = y2_fin i := by
  unfold y2_fin
  congr 1
  apply target_finite
  · unfold target signedMoment xNode
    have ha := neg_moment 6 HDamp (finiteNodes (slot i))
    have hb := neg_moment 3 HDamp (finiteNodes (slot i))
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring
  · unfold target signedMoment xNode
    have ha := neg_moment 5 HDamp (finiteNodes (slot i))
    have hb := neg_moment 2 HDamp (finiteNodes (slot i))
    norm_num only [Nat.cast_ofNat] at ha hb ⊢
    rw [ha, hb]
    ring

theorem p_sol_eq : p_sol - R20 *ᵥ p_sol = plus_rhs := by
  have h : (1-R20) *ᵥ p_sol = plus_rhs := by
    rw [p_sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R20_isUnit), Matrix.one_mulVec]
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using h

theorem m_sol_eq : m_sol + R20 *ᵥ m_sol = minus_rhs := by
  have h : (1+R20) *ᵥ m_sol = minus_rhs := by
    rw [m_sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R20_isUnit), Matrix.one_mulVec]
  simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using h

private theorem solve_equations (i : Fin 20) :
    a1_fin i.succ = R_op a2_fin i.succ + r1 CposVal CnegVal i.succ ∧
    a2_fin i.succ = R_op a1_fin i.succ + r2 CposVal CnegVal i.succ := by
  have hp := congrFun p_sol_eq i
  have hm := congrFun m_sol_eq i
  have hy := y2_eq i
  simp only [Pi.sub_apply,Pi.add_apply,plus_rhs,minus_rhs] at hp hm
  have ha : (fun j : Fin 20 => a1_fin j.succ) = (2:ℝ)⁻¹ • (p_sol+m_sol) := by
    funext j
    simp [a1_fin,div_eq_inv_mul]
  have hb : (fun j : Fin 20 => a2_fin j.succ) = (2:ℝ)⁻¹ • (p_sol-m_sol) := by
    funext j
    simp [a2_fin,div_eq_inv_mul]
  have hr1 : r1 CposVal CnegVal i.succ =
      LJMod36Operators.R0 C_abs i.succ + y1_fin i := by
    rw [← y1_eq]
    simp [r1,origin]
  have hr2 : r2 CposVal CnegVal i.succ =
      LJMod36Operators.R0 (-C_abs) i.succ + y2_fin i := by
    rw [← hy]
    simp [r2,origin,sub_eq_add_neg]
  rw [R_op_row, R_op_row, ha,hb,hr1,hr2,R0_row,R0_row]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, Pi.sub_apply, a1_fin, a2_fin, WithLp.ofLp_toLp, Fin.cons_succ]
  constructor <;> linarith only [hp,hm]

theorem finite_equation_one : a1_fin = R_op a2_fin + r1 CposVal CnegVal := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [a1_fin, r1, R_op_zero, LJMod36Operators.R0, finiteMap_zero, finiteTarget,origin]
  | succ i => exact (solve_equations i).1

theorem finite_equation_two : a2_fin = R_op a1_fin + r2 CposVal CnegVal := by
  ext j
  cases j using Fin.cases with
  | zero =>
    simp [a2_fin, r2, R_op_zero, LJMod36Operators.R0, finiteMap_zero, finiteTarget,origin]
  | succ i => exact (solve_equations i).2

private lemma l1_comp {A B : Mat21} (h : A * B = 1) :
    (l1Op A).comp (l1Op B) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  change WithLp.toLp 1 (A *ᵥ (B *ᵥ WithLp.ofLp u)) = u
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma op_minus : 1-R_op = l1Op (1-R21) := by
  rw [R_op_eq]
  apply ContinuousLinearMap.ext
  intro u
  change u - WithLp.toLp 1 (R21 *ᵥ WithLp.ofLp u) =
    WithLp.toLp 1 ((1-R21) *ᵥ WithLp.ofLp u)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl
private lemma op_plus : 1+R_op = l1Op (1+R21) := by
  rw [R_op_eq]
  apply ContinuousLinearMap.ext
  intro u
  change u + WithLp.toLp 1 (R21 *ᵥ WithLp.ofLp u) =
    WithLp.toLp 1 ((1+R21) *ᵥ WithLp.ofLp u)
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rfl

def operatorCertHypotheses : OperatorCertHypotheses CposVal CnegVal where
  Lplus := l1Op (1-R21)⁻¹
  Lminus := l1Op (1+R21)⁻¹
  plus_right := by
    rw [op_minus]
    exact l1_comp (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R21_isUnit))
  plus_left := by
    rw [op_minus]
    exact l1_comp (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp one_sub_R21_isUnit))
  minus_right := by
    rw [op_plus]
    exact l1_comp (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R21_isUnit))
  minus_left := by
    rw [op_plus]
    exact l1_comp (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp one_add_R21_isUnit))
  plus_bound := by rw [← matNorm_eq_opNorm]; exact inv_one_sub_R21_norm
  minus_bound := by rw [← matNorm_eq_opNorm]; exact inv_one_add_R21_norm
  a1_fin := a1_fin
  a2_fin := a2_fin
  eq1 := finite_equation_one
  eq2 := finite_equation_two
  finite_norm := sum_norm_a12_le
  finite_max := max_norm_a12_add_delta_le
  B_bound := B_cap_le
  C_bound := (le_max_left _ _).trans normC_disc_le
  D_bound := D_cap_le
  A_bound := normA_disc_le
  K_bound := normKTV_disc_le
  Y_bound := Y_cap_le
  finite_curvature := fun s hs => (L_le_disc s).trans (L_disc_le s hs)
  tail_curvature := T_disc_le
  first_barrier := Vhat_disc_first
  last_barrier := Vhat_disc_last
  first_target := VW_curv_majorant_first
  last_target := VW_curv_majorant_last

theorem operator_certificate : Nonempty (OperatorCertHypotheses CposVal CnegVal) :=
  ⟨operatorCertHypotheses⟩

end
end LJOperatorNumericCert
