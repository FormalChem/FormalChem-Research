import Stage7CClosure.AdaptiveBounds

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored Full PerdewSunSchurPSD6 General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Yterm (x : ℝ) (B : Block) (s : Bool) (j : YI) :=
  ((sumY s B j.val : ℝ)/2^104) * (rateY j^2/(4*Real.pi)) * (Real.exp (-(rateY j*x))-1)

theorem Yterm_has {x : ℝ} {X : Range} (b : Fin blocksY.length)
    (hx : Has X x) (hx0 : 0 ≤ x) (s : Bool) (j : YI) :
    Has (bandY b.val X s j.val) (Yterm x (block blocksY b.val) s j) := by
  have hp : Has (yVal j.val) (rateY j) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]; ring
  have ha (c : ℤ) : Has (point (c*2^24)) ((c:ℝ)/2^104) := by
    refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [val,unit]; ring
  exact ((ha _).mul (yuk_pref_has j)).mul (((hp.mul hx).decay
    (mul_nonneg (certificate.y_pos j).le hx0)).sub unit_has)

theorem leadY {t u : ℝ} {l r k : ℕ} (hc : checkY l r k = true)
    (ht : 0 < t) (hu : 0 < u) (hx : Has ⟨l,r⟩ (t*u)) :
    (∑ i : Option YI, ∑ j : YI, yf t i j * correction t u j) ≤ k*(u*t^3) := by
  let θ := fun b : Fin blocksY.length => ((block blocksY b.val).freq:ℝ)/8 * Real.log t
  have H := budget_le (f := fun b => bandY b ⟨l,r⟩)
    (v := fun b => Yterm (t*u) (block blocksY b.val)) θ
    (fun b => Yterm_has b hx (mul_pos ht hu).le)
  have hk : val (budget (fun b => bandY b ⟨l,r⟩) 14 blocksY.length) ≤ k*(t*u) := by
    refine (div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.ofNat_le.mpr
      (of_decide_eq_true hc))) upos.le).trans ?_
    rw [Int.cast_natCast,Nat.cast_mul,mul_div_assoc]
    simpa only [val,Int.cast_natCast] using mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg (α := ℝ) k)
  rw [show (k:ℝ)*(u*t^3) = k*(t*u)*t^2 by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (H.trans hk) (sq_nonneg _))
  rw [Finset.sum_comm]
  simp only [yf,field,Full.matrix,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_option]
  simp only [Dyad.slot,entry,correction,Yterm,sumY,isum_fin,Int.cast_add,
    ← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,θ]
  ring

def Ybound (t u k : ℝ) :=
  u * (t * (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u)) ≤
    (∑ i : Option YI, shape u i * (yCoeff t i / (4*Real.pi))) * t^2 + k*(u*t^3)

theorem combineY {t u k : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hc : (∑ i : Option YI, ∑ j : YI, yf t i j * correction t u j) +
      (∑ i : YI, ∑ j : YI, yf t (some i) j * extra t u i j) ≤ k*(u*t^3)) : Ybound t u k := by
  unfold Ybound
  rw [show (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u) =
    ∑ b : Fin blocksY.length, cBlockRealNonDirect (decode Fin.val (block blocksY b.val))
      (yukawaEntry6 rateY) 1 t u by rfl,matrix_eq _ _ _ ht]
  refine le_trans (le_of_eq ?_) (add_le_add (le_refl _) hc)
  have hd (i : Option YI) (j : YI) :
      u*(field blocksY Fin.val t i j*yukawaEntry6 rateY 1 t u i (some j)) =
        shape u i * (field blocksY Fin.val t i j * rateY j^2 / (4*Real.pi))*t^2 +
        yf t i j * correction t u j + yf t i j * i.elim 0 (fun k => extra t u k j) := by
    rw [mul_left_comm,expand_y ht hu]
    unfold yModel yf
    ring
  rw [← add_assoc]
  simp only [Finset.mul_sum,hd,Finset.sum_add_distrib,yCoeff,Finset.sum_div,Finset.sum_mul]
  conv_lhs => rhs; rw [Fintype.sum_option]
  simp only [Option.elim,mul_zero,Finset.sum_const_zero,zero_add]

end Stage7C.Adaptive
