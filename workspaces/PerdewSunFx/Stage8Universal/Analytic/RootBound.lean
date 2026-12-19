import Stage8Universal.Analytic.Laurent
import Stage8Universal.Analytic.Partition
import Stage8Universal.Analytic.Contraction

noncomputable section
namespace Stage8Universal.Bernstein
open Stage8Universal.Core Profile Laguerre Finset
set_option maxHeartbeats 1500000

theorem value_sum (x : ℝ) (n j m : ℕ) (f : ℕ → ℕ → ℝ) :
    value x (fun i => ∑ k ∈ range m, f i k) n j =
      ∑ k ∈ range m, value x (fun i => f i k) n j := by
  induction m with
  | zero => simp
  | succ m ih => simp only [sum_range_succ, value_add, ih]

theorem value_error {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} {f g : ℕ → ℝ} {e : ℝ} (he : ∀ i ≤ n, |f i - g i| ≤ e) :
    |value x f n 0 - value x g n 0| ≤ e := by
  have h1 : value x f n 0 ≤ value x (fun i => g i + e) n 0 :=
    value_mono hx n 0 fun i _ hi => by linarith [(abs_le.mp (he i (by omega))).2]
  have h2 : value x g n 0 ≤ value x (fun i => f i + e) n 0 :=
    value_mono hx n 0 fun i _ hi => by linarith [(abs_le.mp (he i (by omega))).1]
  rw [value_add, average_const] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def sample (n s : ℕ) (x : ℝ) (a : ℕ → ℤ) :=
  value x (fun i => (a i:ℝ)/2^s) n 0

theorem dot_error (m r s t u : ℕ) (a b : ℕ → ℤ) (z : ℤ)
    (h : z = (∑ i ∈ range m, a i*b i) / 2^t) (he : r+s = t+u) :
    |(∑ i ∈ range m, (a i:ℝ)/2^r * ((b i:ℝ)/2^s)) - (z:ℝ)/2^u| ≤ 1/2^u := by
  let p := ∑ i ∈ range m, a i*b i
  have hd : 0 ≤ p - z*2^t ∧ p - z*2^t < (2:ℤ)^t := by
    change z = p / 2^t at h
    rw [h, mul_comm (p / _), ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have hd' : 0 ≤ (p:ℝ) - z*2^t ∧ (p:ℝ) - z*2^t < 2^t := by exact_mod_cast hd
  have eq : (∑ i ∈ range m, (a i:ℝ)/2^r * ((b i:ℝ)/2^s)) = (p:ℝ)/(2^t*2^u) := by
    rw [← pow_add, ← he, pow_add]
    unfold p
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun _ _ => div_mul_div_comm _ _ _ _
  rw [eq, abs_le]
  constructor <;> field_simp <;> linarith

def Precontracted (d n : ℕ) (C : Table) (b m : Table) : Prop :=
  ∀ j < d+2, ∀ i ≤ n, m j i = (∑ k ∈ range (2*d+2), C j (k+1)*b k i) / 2^66

def Contracted (d n : ℕ) (a m g : Table) : Prop :=
  ∀ i ≤ n, ∀ l ≤ n, g i l = (∑ j ∈ range (d+2), a j i*m j l) / 2^62

theorem precontract_error {d n : ℕ} {C b m : Table} (hm : Precontracted d n C b m)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) {j : ℕ} (hj : j < d+2) :
    |(∑ k ∈ range (2*d+2), (C j (k+1):ℝ)/2^56 * sample n 58 y (b k)) -
      sample n 48 y (m j)| ≤ 1/2^48 := by
  unfold sample
  simp_rw [← value_mul]
  rw [← value_sum]
  apply value_error hy
  intro i hi
  exact dot_error _ 56 58 66 48 (fun k => C j (k+1)) (fun k => b k i) _ (hm j hj i hi) rfl

theorem root_error {d n : ℕ} {a m g : Table} (hg : Contracted d n a m g)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(∑ j ∈ range (d+2), sample n 58 x (a j) * sample n 48 y (m j)) -
      surface n n x y g / 2^44| ≤ 1/2^44 := by
  have eq : surface n n x y g / 2^44 =
      value x (fun i => value y (fun l => (g i l:ℝ)/2^44) n 0) n 0 := by
    simp only [div_eq_inv_mul, value_mul, surface, atRow]
  rw [eq]
  unfold sample
  simp_rw [mul_comm (value x _ n 0), ← value_mul]
  rw [← value_sum]
  apply value_error hx
  intro i hi
  simp_rw [mul_comm (value y _ n 0), ← value_mul]
  rw [← value_sum]
  apply value_error hy
  intro l hl
  exact dot_error _ 58 48 62 44 (fun j => a j i) (fun j => m j l) _ (hg i hi l hl) rfl

def Radial (d n e : ℕ) (z : Box) (a : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ j < d+2,
    |Real.cos (2*j*Real.arccos (pos z.r z.t x)) - sample n 58 x (a j)| ≤ axisError n e

def Angular (d n e : ℕ) (z : Box) (b : Table) :=
  ∀ y ∈ Set.Icc (0:ℝ) 1, 0 < pos z.u z.v y →
    ∀ k < 2*d+2, let u := pos z.u z.v y
    |Real.sin ((k+1:ℕ)*(2*Real.arctan (if z.inv then u⁻¹ else u))) -
      sample n 58 y (b k)| ≤ axisError n e

theorem on_axes (d : ℕ) (C : Table) {r w : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (hw : 0 < w) :
    matrixUpper d C (w/(3*(1-r))) (w/(3*(1+r))) =
      roundedSeries d C (Real.arccos r) w + ((d:ℝ)+2)*(2*d+2)/2^56 := by
  have h1 : 0 < 1-r := sub_pos.mpr hr.2
  have h2 : 0 < 1+r := by linarith [hr.1]
  have h3 : 0 < w/(3*(1-r))+w/(3*(1+r)) := by positivity
  unfold matrixUpper
  rw [show (w/(3*(1-r))-w/(3*(1+r)))/(w/(3*(1+r))+w/(3*(1-r))) = r by
        rw [add_comm (w/(3*(1+r))), div_eq_iff h3.ne']; field_simp; ring,
      show 6*(w/(3*(1+r)))*(w/(3*(1-r)))/(w/(3*(1+r))+w/(3*(1-r))) = w by
        rw [add_comm (w/(3*(1+r))), div_eq_iff h3.ne']; field_simp; ring]

theorem kernel_upper {d n eA eB err T : ℕ} {C a b m g : Table} {z : Box}
    (hA : Radial d n eA z a) (hB : Angular d n eB z b)
    (hm : Precontracted d n C b m) (hg : Contracted d n a m g)
    (he : ((d:ℝ)+2)*(2*d+2)/2^56 + contractionError d C
      (axisError n eA) (axisError n eB) ≤ err/2^44) :
    KernelUpper (matrixUpper d C) n err T z g := by
  intro x hx y hy r u w hd
  have hu : 0 < u := hd.2.1.1
  have hw : 0 < w := by unfold w; split <;> positivity
  rw [on_axes d C hd.1 hw]
  have h := contraction_error d C (Real.arccos r) w
    (fun j => sample n 58 x (a j)) (fun k => sample n 58 y (b k))
    (fun j => sample n 48 y (m j)) (surface n n x y g/2^44) _ _
    (hA x hx) (hB y hy hu) (fun _ hj => precontract_error hm hy hj) (root_error hg hx hy)
  have upper := (abs_le.mp h).2
  norm_num [B] at upper he ⊢
  linarith only [upper,he]

end Stage8Universal.Bernstein
