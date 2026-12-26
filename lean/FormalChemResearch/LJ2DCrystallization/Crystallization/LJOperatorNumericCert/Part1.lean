module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJA2ThetaPoisson
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJKernelIV
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEwaldSpectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJOperatorWitnessData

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


def box (d : List (List RI)) (i j : ℕ) := (d.getD i []).getD j (RI.point 0)
def cbox (d : List (List CI)) (i j : ℕ) := (d.getD i []).getD j (CI.point 0)
def integer (d : List (List ℤ)) (i j : ℕ) := (d.getD i []).getD j 0

lemma natMem (n : ℕ) : (RI.point n).Mem (n : ℝ) := by
  simpa only [Int.cast_natCast] using RI.mem_point n

lemma oneMem : (RI.point 1).Mem 1 := by simpa using RI.mem_point 1
lemma twoMem : (RI.point 2).Mem 2 := by simpa using RI.mem_point 2
lemma mulDiv {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y)
    (h : 0 < b.lo) : (a.mul b.invPos).Mem (x/y) := by
  rw [div_eq_mul_inv]
  exact RI.mem_mul ha (RI.mem_invPos hb h)

lemma atMost {a : RI} {x : ℝ} (ha : a.Mem x) (n d : ℕ)
    (hd : 0 < d) (h : a.hi * d ≤ scale * n) : x ≤ (n:ℝ)/d := by
  apply (RI.le_upper ha).trans
  rw [div_le_div_iff₀ scale_pos (by positivity), mul_comm (n:ℝ)]
  exact_mod_cast h

lemma atPow {a : RI} {x : ℝ} (ha : a.Mem x) (n d : ℕ)
    (h : a.hi * 10^d ≤ scale * n) : x ≤ (n:ℝ)/10^d := by
  have hh := atMost ha n (10^d) (by positivity) (by push_cast; exact h)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hh
  exact hh

lemma smallExp {a : RI} {x : ℝ} (ha : a.Mem x) (h : a.abs.hi ≤ scale * 512) :
    (expBox a 12).Mem (Real.exp x) := by
  apply mem_expBox ha
  have hh := atMost (RI.mem_abs ha) 512 1 (by decide) (by simpa using h)
  norm_num at hh ⊢
  exact hh

abbrev NormCheck (a : CI) (r : RI) :=
  0 ≤ r.lo ∧ r.lo*r.lo ≤ scale * max 0 a.normSq.lo ∧
  scale * a.normSq.hi ≤ r.hi*r.hi ∧ 0 ≤ r.hi

lemma normMem {a : CI} {r : RI} {z : ℂ} (h : a.Mem z)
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
lemma sample_mem (j : Fin 16) : (sampleBox j).Mem (sample j) := by
  simpa only [sampleBox, sample, Int.cast_natCast, Nat.cast_ofNat] using RI.mem_rat j.val 18 (by decide)

def rateZ (k v t : ℝ) : ℂ := Complex.I * Real.pi * zeta k v t
def directZ (k v t : ℝ) : ℂ := ⟨Real.pi*(v-k), Real.pi*t⟩

def denB (k t : RI) := (k.pow 2).add (t.pow 2)
def xB (k t : RI) := (RI.rat 4 3).mul (denB k t).invPos
def lamB (k t : RI) :=
  ((CI.ofReal k).add (CI.imag.mul (.ofReal t))).mul (.ofReal (bGeomBox.mul (denB k t)).invPos)
def zetaB (k v t : RI) :=
  ((CI.ofReal t).neg.mul (.ofReal (xB k t))).add
    (CI.imag.mul (.ofReal ((k.mul (xB k t)).sub v)))
def rateB (k v t : RI) := (CI.imag.mul (.ofReal piBox)).mul (zetaB k v t)
def directB (k v t : RI) : CI := ⟨piBox.mul (v.sub k), piBox.mul t⟩

abbrev DenCheck (k t : RI) :=
  0 < (denB k t).lo ∧ 0 < (bGeomBox.mul (denB k t)).lo

lemma wave_mem {K V T : RI} {k v t : ℝ} (hk : K.Mem k) (hv : V.Mem v)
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
def kBox (f : Fin 3) := if f = 0 then HBox else hBox
def vBox (f : Fin 3) := if f = 2 then HBox else hBox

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

theorem waves_checked : ∀ f j,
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

def roots (r : ℤ) := rootsBox ⟨r.toNat % 36, Nat.mod_lt _ (by decide)⟩
lemma root_mem {r : ℤ} (hr : r ∈ mod36Residues) : (roots r).Mem (phase r) := by
  have h := rootsBox_mem ⟨r.toNat % 36, Nat.mod_lt _ (by decide)⟩
  have he : ((r.toNat % 36 : ℕ) : ℂ) = (r:ℂ) := by
    have hb : 0 ≤ r ∧ r < 36 := (by decide +kernel : ∀ t ∈ mod36Residues, 0 ≤ t ∧ t < 36) r hr
    rw [← Int.cast_natCast, show ((r.toNat % 36 : ℕ) : ℤ) = r by omega]
  simp only [he] at h
  rw [phase, show (Real.pi:ℂ) * Complex.I * r / 18 =
      2 * (kappa:ℂ) * r * Complex.I by unfold kappa; push_cast; ring]
  exact h

lemma conj_mem {r : ℤ} (hr : r ∈ mod36Residues) :
    (roots r).conj.Mem (phase (-r)) := by
  have he : (starRingEnd ℂ) (phase r) = phase (-r) := by
    unfold phase
    rw [← Complex.exp_conj, map_div₀, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_intCast, map_ofNat]
    ring_nf
  rw [← he]
  exact CI.mem_conj (root_mem hr)

def shift (p : ℕ → CI) (d n : ℕ) := if d ≤ n then p (n-d) else CI.point 0
def step (r : ℤ) (p : ℕ → CI) (n : ℕ) :=
  (((roots r).neg.mul (p n)).add ((CI.point 2).mul (shift p 1 n))).sub
    ((roots r).conj.mul (shift p 2 n))
def poly : List ℤ → ℕ → CI
  | [], n => if n = 0 then CI.point 1 else CI.point 0
  | r :: rs, 0 => step r (poly rs) 0
  | r :: rs, n+1 => step r (poly rs) (n+1)

def halves : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | r :: rs => ((r :: (halves rs).2), (halves rs).1)
def factors (r : ℤ) :=
  halves (([0,1,3,4,7,9,12,13,16,19,21,25,27,28,31] : List ℤ).erase r)

def cRange (f : ℕ → CI) : ℕ → CI
  | 0 => CI.point 0
  | k+1 => (cRange f k).add (f k)
lemma cRange_mem {f : ℕ → CI} {g : ℕ → ℂ} (h : ∀ i, (f i).Mem (g i)) (k : ℕ) :
    (cRange f k).Mem (∑ i ∈ Finset.range k, g i) := by
  induction k with
  | zero => simpa [cRange] using CI.mem_point 0
  | succ k ih => rw [Finset.sum_range_succ]; exact CI.mem_add ih (h k)

def productB (r : ℤ) (n : ℕ) : CI :=
  cRange (fun i => (poly (factors r).1 i).mul (poly (factors r).2 (n-i))) (n+1)

section Polynomials
open Polynomial

lemma shift_mem {p : Polynomial ℂ} {f : ℕ → CI}
    (hp : ∀ n, (f n).Mem (p.coeff n)) (d n : ℕ) :
    (shift f d n).Mem ((X ^ d * p).coeff n) := by
  rw [shift, coeff_X_pow_mul']
  split
  · exact hp _
  · simpa using CI.mem_point 0

lemma poly_mem (rs : List ℤ) (h : ∀ r ∈ rs, r ∈ mod36Residues) :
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

abbrev GoodFactors (r : ℤ) :=
  ((factors r).1 ++ (factors r).2).Nodup ∧
    ((factors r).1 ++ (factors r).2).toFinset = mod36Residues.erase r

lemma product_mem (r : ℤ) (h : GoodFactors r) (n : ℕ) :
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

def rawC (r : ℤ) (l : Fin 31) :=
  (CI.ofReal ((RI.point 4).mul (kappaBox.pow 2))).mul (shift (productB r) 1 l.val)
def rawD (r : ℤ) (l : Fin 31) :=
  (CI.imag.mul (.ofReal kappaBox)).mul
    (((roots r).mul (productB r l.val)).sub ((roots r).conj.mul (shift (productB r) 2 l.val)))

lemma rawC_mem (r : ℤ) (h : GoodFactors r) (l : Fin 31) :
    (rawC r l).Mem (cCoefficient r l) := by
  have he : cShiftPolynomial r =
      C ((4 * kappa^2 : ℝ) : ℂ) * (X^1 * restPolynomial r) := by
    unfold cShiftPolynomial cAtomPolynomial restPolynomial
    push_cast
    ring
  rw [cCoefficient, he, coeff_C_mul]
  exact CI.mem_mul (CI.mem_ofReal (RI.mem_mul (by simpa using RI.mem_point 4)
    (RI.mem_pow kappaBox_mem 2))) (shift_mem (product_mem r h) 1 l.val)

lemma rawD_mem (r : ℤ) (hr : r ∈ mod36Residues) (h : GoodFactors r) (l : Fin 31) :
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

def rawColumn (i : Fin 23) (l : Fin 31) : CI :=
  if i = 22 then productB (-1) l.val else
  if i.val % 2 = 0 then rawC (localNodes ⟨i.val/2 % 11, by omega⟩) l
  else rawD (localNodes ⟨i.val/2 % 11, by omega⟩) l

lemma rawColumn_mem (i : Fin 23) (l : Fin 31) :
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

theorem column_checked (i : Fin 23) : ∀ l,
    columnBox i l = rawColumn i l ∧ NormCheck (columnBox i l) (columnMagBox i l) := by
  fin_cases i <;> decide +kernel

theorem columnBox_mem (i : Fin 23) (l : Fin 31) : (columnBox i l).Mem (column i l) := by
  rw [(column_checked i l).1]
  exact rawColumn_mem i l

theorem columnMagBox_mem (i : Fin 23) (l : Fin 31) :
    (columnMagBox i l).Mem ‖column i l‖ :=
  normMem (columnBox_mem _ _) (column_checked i l).2

/- Each integer node power uses the same one-step complex exponential. -/
def expCB (z : CI) (q : ℤ) :=
  (CI.ofReal (expBox z.re 12)).mul (cisBox z.im q)

abbrev ExpCheck (z : CI) (q : ℤ) :=
  z.re.abs.hi ≤ scale*512 ∧ (reduced z.im q).abs.hi ≤ scale*4

lemma expC_mem {a : CI} {z : ℂ} (ha : a.Mem z) (q : ℤ) (h : ExpCheck a q) :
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

def freqB (l : Fin 31) := RI.rat ((l.val : ℤ)-15) 18
lemma freq_mem (l : Fin 31) : (freqB l).Mem (freq l) := by
  simpa [freqB, freq] using RI.mem_rat ((l.val : ℤ)-15) 18 (by decide)

def source (b : Fin 2) := if b = 0 then HDamp else hDamp
def srcB (b : Fin 2) := if b = 0 then HBox else hBox
def signedBox (b : Fin 2) (l : Fin 31) : WaveBox :=
  let k := srcB b
  let t := freqB l
  ⟨xB k t, lamB k t, zetaB k HBox t, rateB k HBox t, directB k HBox t⟩
def turn (b : Fin 2) (l : Fin 31) := integer Data.turns b l
theorem signed_checks : ∀ b l, DenCheck (srcB b) (freqB l) ∧
    ExpCheck (signedBox b l).rate (turn b l) := by decide +kernel
lemma signed_mem (b : Fin 2) (l : Fin 31) :
    (signedBox b l).Mem (source b) HDamp (freq l) := by
  have hk : (srcB b).Mem (source b) := by unfold srcB source; split <;> first | exact HBox_mem | exact hBox_mem
  exact wave_mem hk HBox_mem (freq_mem l) (signed_checks b l).1

def valueBox (b : Fin 2) (i : Fin 10) (l : Fin 31) := cbox Data.values (b.val*10+i.val) l
theorem value_checked (b : Fin 2) : ∀ i l, valueBox b i l =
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

def rowB (b : Fin 2) (i : Fin 20) (l : Fin 31) :=
  let f := valueBox b (slot i) l
  if isValue i then f.neg else
    f.mul ((CI.ofReal (DBox (finRes (slot i)))).sub (signedBox b l).rate)

lemma row_mem (b : Fin 2) (i : Fin 20) (l : Fin 31) :
    (rowB b i l).Mem (rowWeight b i l) := by
  simp only [rowB, rowWeight]
  split
  · exact CI.mem_neg (valueBox_mem _ _ _)
  · exact CI.mem_mul (valueBox_mem _ _ _)
      (CI.mem_sub (CI.mem_ofReal (DBox_mem _)) (signed_mem b l).2.2.2.1)

def project (b : Fin 2) (i : Fin 20) (j : Fin 23) :=
  (∑ l : Fin 31, (rowWeight b i l * column j l).re) / Q (residue (finRes (slot i)))
def projB (b : Fin 2) (i : Fin 20) (j : Fin 23) :=
  (RI.sum (fun l => ((rowB b i l).mul (columnBox j l)).re)).mul (QBox (finRes (slot i))).invPos
lemma proj_mem (b : Fin 2) (i : Fin 20) (j : Fin 23) :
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

theorem project_checked (i : Fin 20) :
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
def candB (u : IntMat) (i j : Fin 20) := RI.singleton (u i j)
def minusB (i j : Fin 20) := (matrixOne i j).sub (R20Box i j)
def plusB (i j : Fin 20) := (matrixOne i j).add (R20Box i j)
def residualB (a : BoxMat) (u : IntMat) (i j : Fin 20) :=
  (matrixOne i j).sub (matrixMul a (candB u) i j)

lemma minus_mem (i j : Fin 20) : (minusB i j).Mem ((1-R20) i j) :=
  RI.mem_sub (matrixOne_mem _ _) (R20Box_mem _ _)
lemma plus_mem (i j : Fin 20) : (plusB i j).Mem ((1+R20) i j) :=
  RI.mem_add (matrixOne_mem _ _) (R20Box_mem _ _)

abbrev InverseCheck (a : BoxMat) (u : IntMat) (k e : ℤ) :=
  (∀ j, matrixColBound (candB u) j ≤ k) ∧ (∃ j, matrixColBound (candB u) j = k) ∧
  (∀ j, matrixColBound (residualB a u) j ≤ e) ∧ e < scale

theorem checkPlus : InverseCheck minusB UPlus Data.normPlus Data.errorPlus := by
  decide +kernel
theorem checkMinus : InverseCheck plusB UMinus Data.normMinus Data.errorMinus := by
  decide +kernel

lemma certified {A : Mat20} {a : BoxMat} (ha : ∀ i j, (a i j).Mem (A i j))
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

lemma block_mul (A B : Mat20) : block 1 A * block 1 B = block 1 (A*B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block, Matrix.mul_apply, Fin.sum_univ_succ]
lemma block_one : block 1 1 = 1 := by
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

lemma block_inverse {A : Mat20} (ha : IsUnit A) {b : ℝ} (hb : 1 ≤ b)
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
def weightB (i : Fin 10) :=
  ((piBox.mul HBox).sub cScaleBox).mul (RI.point (finiteNodes i))
theorem node_checks : ∀ i, 0 < (xNodeBox i).lo ∧
    100 * scale ≤ 2^steps i * (xNodeBox i).lo ∧
    2^steps i * (xNodeBox i).hi ≤ 200 * scale ∧
    (weightB i).abs.hi ≤ scale*512 := by decide +kernel
lemma x_mem (i : Fin 10) : (xNodeBox i).Mem (xNode i) :=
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

def jetB (j : Fin 20) (a b : RI) :=
  let i := slot j
  let w := expBox (weightB i) 12
  let y := w.mul a
  let dy := w.mul (((piBox.mul HBox).mul a).sub (cScaleBox.mul b))
  (if isValue j then y else dy.sub ((DBox (finRes i)).mul y)).mul (QBox (finRes i)).invPos

lemma jet_mem (j : Fin 20) {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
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
def momB (a b : RI) := (CposBox.mul a).sub (CnegBox.mul b)
lemma mom_mem {a b : RI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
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

theorem targets_checked (i : Fin 10) : ∀ j : Fin 20, slot j = i →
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
def rhsP (j : Fin 20) :=
  ((((RI.point 2).mul C0Box).mul (R0Box j 0)).add (y1Box j)).add (y2Box j)
def rhsM (j : Fin 20) :=
  ((((RI.point 2).mul CabsBox).mul (R0Box j 2)).add (y1Box j)).sub (y2Box j)

def midP (j : Fin 20) := Data.midPlus.getD j.val 0
def midM (j : Fin 20) := Data.midMinus.getD j.val 0
def solveResidual (a : BoxMat) (b : Fin 20 → RI) (m : Fin 20 → ℤ) :=
  RI.sum fun i => ((b i).sub (RI.sum fun j => (a i j).mul (RI.singleton (m j)))).abs

lemma solve_mem {A : Mat20} {a : BoxMat} (ha : ∀ i j, (a i j).Mem (A i j))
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

theorem plusResidual : (solveResidual minusB rhsP midP).hi ≤ Data.residualPlus := by
  decide +kernel
theorem minusResidual : (solveResidual plusB rhsM midM).hi ≤ Data.residualMinus := by
  decide +kernel

def pBox (j : Fin 20) := (RI.singleton (midP j)).widen (Data.residualPlus*17)
def mBox (j : Fin 20) := (RI.singleton (midM j)).widen (Data.residualMinus*4)

lemma p_mem (j : Fin 20) : (pBox j).Mem (p_sol j) :=
  solve_mem (b := rhsP) (y := plus_rhs) minus_mem
    (fun i => RI.mem_add (RI.mem_add (RI.mem_mul (RI.mem_mul twoMem C0Box_mem) (R0Box_mem i 0))
      (y1Box_mem i)) (y2Box_mem i))
    midP one_sub_R20_isUnit 17 (inv_one_sub_R20_norm.trans (by norm_num)) _ plusResidual j

lemma m_mem (j : Fin 20) : (mBox j).Mem (m_sol j) :=
  solve_mem (b := rhsM) (y := minus_rhs) plus_mem
    (fun i => RI.mem_sub (RI.mem_add (RI.mem_mul (RI.mem_mul twoMem CabsBox_mem) (R0Box_mem i 2))
      (y1Box_mem i)) (y2Box_mem i))
    midM one_add_R20_isUnit 4 (inv_one_add_R20_norm.trans (by norm_num)) _ minusResidual j

def a1Box (j : Fin 21) := Data.a1.getD j.val (RI.point 0)
def a2Box (j : Fin 21) := Data.a2.getD j.val (RI.point 0)

end
end LJOperatorNumericCert
