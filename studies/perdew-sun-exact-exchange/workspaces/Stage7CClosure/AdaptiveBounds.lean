import Stage7CClosure.AdaptiveEval
import Stage7CClosure.GeneralKernel

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored Full PerdewSunSchurPSD6
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem budget_le {m n : ℕ} {f : ℕ → Bool → ℕ → Range}
    {v : Fin m → Bool → Fin n → ℝ} (θ : Fin m → ℝ)
    (h : ∀ b s i, Has (f b.val s i.val) (v b s i)) :
    (∑ b, ∑ i, (Real.cos (θ b)*v b false i - Real.sin (θ b)*v b true i)) ≤
      val (budget f n m) := by
  rw [budget,val,Int.cast_natCast,total_fin,Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Nat.cast_add,add_div]
  have estimate (s : Bool) (x : ℝ) (hx : |x| ≤ 1) :
      x * (∑ i, v b s i) ≤ val (sum (f b.val s) n).radius := by
    have hh := (has_sum (F := f b.val s) (h b s)).radius
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hh
  rw [sub_eq_add_neg,← neg_mul]
  simpa only [val,Int.cast_natCast] using add_le_add
    (estimate false _ (Real.abs_cos_le_one _))
    (estimate true _ (by rw [abs_neg]; exact Real.abs_sin_le_one _))

def Eterm (x : ℝ) (B : Block) (s : Bool) (i : Fin 8) :=
  ∑ l : Fin 7, ((leftE s B (Dyad.here i.val l.val) : ℝ)/2^104) *
    hermiteSingle6 (rateE i) l.val x

theorem projection_eq (s : Bool) (B : Block) (i k : ℕ) :
    (projectedE s B i k : ℝ)/2^116 =
      ∑ l : Fin 7, ((leftE s B (Dyad.here i l.val) : ℝ)/2^104) *
        (lag l.val).coeff k := by
  rw [projectedE,isum_fin,Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sign_eq _ _ (by omega),Int.cast_mul]
  ring

theorem Eterm_has {x : ℝ} {X : Range} {code b : ℕ} (h : matchE code b = true)
    (hx : Has X x) (s : Bool) (i : Fin 8) :
    Has (bandE code X s i.val) (Eterm x (block blocksE b) s i) := by
  let B := block blocksE b
  let c := fun k => (projectedE s B i.val k : ℝ)/2^116
  have hp : Has (pVal i.val) (rateE i) := by
    unfold pVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateE,val,unit]; ring
  have hz := hp.mul (hx.mul hx)
  rw [← sq] at hz
  have hc (k : ℕ) (hk : k < 7) :
      Has (point (unpack code s (7*i.val+k) * 2^12)) (c k) := by
    have hh := each_lt (each_lt h i.isLt) hk
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    have he : unpack code s (7*i.val+k) = projectedE s B i.val k := by
      cases s
      · exact hh.1
      · exact hh.2
    rw [he]
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit,c]; ring
  have H := (eval_models (F := fun k => point (unpack code s (7*i.val+k) * 2^12))
    (f := c) (constant (δ := 0) hz) 0 7 (fun k _ hk => hc k (by omega))).base
  have eq (a n : ℕ) (Y : Range) (F : ℕ → Range) :
      (evalJ (constJ Y) F a n).base = horner Y F a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [evalJ,Jet.add,Jet.mul,ih,horner]; rfl
  rw [eq] at H
  have h0 : 0 < rateE i := certificate.p_pos i
  refine Eq.mp (congrArg (Has _) ?_) ((H.mul (pref_has i)).mul (hz.decay (by positivity)))
  simp only [series,c,Nat.zero_add,projection_eq,Finset.sum_mul,Eterm,B]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hermiteSingle6,s6Pi32,Polynomial.eval_eq_sum_range' ((lag_natDegree_le l.val).trans_lt l.isLt),
    Finset.sum_range,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem leadE {t u : ℝ} {table : ℕ → ℕ} {l r k : ℕ}
    (h : each (fun b => matchE (table b) b) blocksE.length = true)
    (hc : checkE table l r k = true) (ht : 0 < t) (hx : Has ⟨l,r⟩ (t*u)) :
    (∑ j : EI, General.column t j * hermiteSingle6 (rateE j.1*t^2) j.2.val u) ≤ k*t^3 := by
  let θ := fun b : Fin blocksE.length => ((block blocksE b.val).freq:ℝ)/8 * Real.log t
  have H := budget_le (f := fun b => bandE (table b) ⟨l,r⟩)
    (v := fun b => Eterm (t*u) (block blocksE b.val)) θ
    (fun b => Eterm_has (each_lt h b.isLt) hx)
  have hk : val (budget (fun b => bandE (table b) ⟨l,r⟩) 8 blocksE.length) ≤ k := by
    refine (div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.ofNat_le.mpr
      (of_decide_eq_true hc))) upos.le).trans_eq ?_
    rw [Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ upos.ne']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (H.trans hk) (pow_pos ht 3).le)
  have e (i : Fin 8) (j : Fin 7) :
      hermiteSingle6 (rateE i*t^2) j.val u = hermiteSingle6 (rateE i) j.val (t*u)*t^3 := by
    change s6Pi32 (rateE i*t^2) * _ * _ = s6Pi32 (rateE i) * _ * _ * t^3
    rw [s6Pi32_mul_sq (show 0 < rateE i from certificate.p_pos i) ht,
      mul_assoc (rateE i) (t^2),← mul_pow]
    ring
  simp only [Fintype.sum_prod_type,e,General.column,field,Full.matrix]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Eterm,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (f := fun a : Fin 8 => fun b : Fin blocksE.length =>
      entry (block blocksE b.val) (Dyad.slot eIndex (some (a,0))) (eIndex (i,j)+1) t),
    ← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [entry,Dyad.slot,eIndex,leftE,isum_fin,Int.cast_add,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_div,θ,Dyad.here,Fin.val_zero,Nat.add_zero]
  ring

end Stage7C.Adaptive
