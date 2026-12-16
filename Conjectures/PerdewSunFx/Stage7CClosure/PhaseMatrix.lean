import Stage7CClosure.PhaseHornerProof
import Stage7CClosure.PhaseRows
import Stage7CClosure.PhaseTrig
import Stage7CClosure.PhaseKernel
import Stage7CClosure.PhaseDecay

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {t u : ℝ} {a : Box}

def Time (a : Box) (t : ℝ) : Prop := Has a t ∧ 0 < a.lo ∧ a.hi ≤ unit

theorem amplitude_has (bs : List Block) (h : Time a t) (i j : ℕ) :
    Has (amplitude bs (waves bs a) i j) (Full.matrix bs i j t) := by
  let v := fun b : Fin bs.length =>
    let g := block bs b.val
    let θ := g.freq/8 * Real.log t
    Real.cos θ * (Full.gram false g i j : ℝ) + -Real.sin θ * (Full.gram true g i j : ℝ)
  have hz : Has (Signed.sum (fun b =>
      let g := block bs b
      (weight ((waves bs a) b).1 (gram false g i j)).add
        (weight ((waves bs a) b).2 (gram true g i j))) bs.length) (∑ b, v b) := by
    apply sum_has
    intro b
    let g := block bs b.val
    have hw := phase_has h.1 h.2.1 h.2.2 g.freq
    simp only [waves,tab_eq]
    exact (hw.1.weight (Full.gram false g i j)).add (hw.2.weight (Full.gram true g i j))
  refine Eq.mp (congrArg (Has _) ?_) (hz.down (by decide : 0 < 2^104))
  rw [Finset.sum_div,Full.matrix]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [v,Full.entry,Nat.cast_pow,Nat.cast_ofNat]
  ring

def Model (g : Gaussian) (p : ℝ) (n : ℕ) (v : Fin n → ℝ) :=
  Has g.rate p ∧ g.degree = n ∧ ∀ j < n, Has (g.coeff j)
    (s6Pi32 p * ∑ k : Fin n, v k * (lag k.val).coeff j)

theorem poly_has {n : ℕ} (hn : n ≤ 13) {w : ℕ → Box} {v : Fin n → ℝ}
    {p : ℝ} {r : Box} (h : Has r p) (hp : 0 ≤ p) (hw : ∀ k, Has (w k.val) (v k)) :
    Model (polynomial r n w) p n v := by
  refine ⟨h,rfl,?_⟩
  intro j _
  simp only [polynomial,tab_eq]
  apply (pref_has h hp).mul
  let f := fun k : Fin n => v k * (Signed.component (j%2) (coeffN k.val j) : ℝ)
  have hh : Has (Signed.sum (fun k => weight (w k) (Signed.component (j%2) (coeffN k j))) n)
      (∑ k, f k) := sum_has fun k => (hw k).weight _
  refine Eq.mp (congrArg (Has _) ?_) (hh.down (by decide : 0 < 4096))
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Signed.sign_eq _ _ (by omega)]
  simp [f,mul_div_assoc]

theorem mono_tail {x : ℝ} (hx : 256 ≤ x) {k : ℕ} (hk : k ≤ 12) :
    x^k * Real.exp (-x) ≤ 256^k / (unit:ℝ) := by
  have hh : (k:ℝ) ≤ 256 := by exact_mod_cast (by omega : k ≤ 256)
  have he := PerdewSunSchurPSD.MellinInterval.joint_antitone (by norm_num : (0:ℝ)<256) hh hx
  refine he.trans ?_
  simpa only [realUnit,Nat.cast_one,← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (exp_tail le_rfl)
    (by positivity : (0:ℝ) ≤ 256^k)

theorem eval_tail {g : Gaussian} {n : ℕ} (hn : n ≤ 13)
    {f : ℕ → ℝ} (h : ∀ k < n, Has (g.coeff k) (f k)) (hd : g.degree = n)
    (x : ℝ) (hx : 256 ≤ x) :
    Has ((point 0).inflate (tailWeight g))
      ((∑ k : Fin n, f k.val*x^k.val)*Real.exp (-x)) := by
  apply zero_has.inflate
  rw [sub_zero,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let b := fun k => (g.coeff k).radius * 256^k
  have he : (∑ k : Fin n, |f k.val*x^k.val*Real.exp (-x)|) ≤
      (∑ k : Fin n, (b k.val:ℝ)) / unit / unit := by
    rw [Finset.sum_div,Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    refine (mul_le_mul (h k k.isLt).radius (mono_tail hx (by omega)) (by
      have : 0 ≤ x := by linarith
      positivity) (val_nn _)).trans_eq ?_
    simp only [val,Int.cast_natCast,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  refine he.trans ?_
  rw [tailWeight,hd,val,Int.cast_natCast]
  apply div_le_div_of_nonneg_right _ upos.le
  have ht := (div_le_iff₀ upos).mpr (Dyad.up_spec (total b n) unit upos)
  rw [total_fin] at ht
  exact ht


theorem eval_has {g : Gaussian} {n : ℕ} (hn : n ≤ 13)
    {p : ℝ} {w : Fin n → ℝ} (h : Model g p n w) (hp : 0 ≤ p)
    {U : Box} (hu : Has U u) :
    Has (evaluateG g (mul U U)) (∑ k, w k * hermiteSingle6 p k.val u) := by
  let f := fun j => s6Pi32 p * ∑ k, w k * (lag k.val).coeff j
  have hz := h.1.mul (hu.mul hu)
  rw [← sq] at hz
  have eq : (∑ k, w k * hermiteSingle6 p k.val u) =
      (∑ j : Fin n, f j.val * (p*u^2)^j.val)*Real.exp (-(p*u^2)) := by
    simp only [f,Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hermiteSingle6,s6Pi32,Polynomial.eval_eq_sum_range'
      ((lag_natDegree_le k.val).trans_lt k.isLt),Finset.sum_range,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq,evaluateG]
  split
  · rename_i hk
    refine eval_tail hn h.2.2 h.2.1 _ (le_trans ?_ hz.1)
    rw [val,le_div_iff₀ upos]
    exact_mod_cast hk
  · rw [Horner.correct (v := f) hz (h.2.1.symm ▸ h.2.2),h.2.1]
    have hh := series_has (F := g.coeff) (f := f) hz 0 n
      (fun j _ h' => h.2.2 j (by simpa using h'))
    simp only [Nat.zero_add] at hh
    exact hh.mul (exp_has hz (by positivity))

end Stage7C.Phase
