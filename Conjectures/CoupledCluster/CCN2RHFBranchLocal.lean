import Conjectures.CoupledCluster.CCN2RHFBranchReal
import Conjectures.CoupledCluster.CCN2RHFBranchIsolation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCIntervalNorm CCN2Integrals CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (one_mem zero_mem)
open CCLocalTopologyAndBranches
open Metric Set Function Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

def center (s b : Pair) (R : ℝ) : V :=
  WithLp.toLp 2 fun i => TM.value (coordSub s R) (curve s b i) / D

def reference (s b : Pair) (R : ℝ) : V :=
  WithLp.toLp 2 fun i => TM.value (coordSub s R) ((curve s b i).take 8) / D

def state (b : Pair) (prev u : V) (a : Pair) : V :=
  if a = b then u else if b = 1 then 0 else prev

def residual (b : Pair) (p : ℝ → V) (R : ℝ) (u : V) : V :=
  WithLp.toLp 2 fun i => (equation b i).val R (state b (p R) u)

def shifted (s b : Pair) (p : ℝ → V) (R : ℝ) (x : V) : V :=
  residual b p R (center s b R + x)

theorem polySmooth (s : Pair) (l : List ℤ) :
    ContDiff ℝ 1 (fun R => TM.value (coordSub s R) l) := by
  induction l with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : ContDiff ℝ 1 (coordSub s) := (contDiff_id.sub contDiff_const).div_const _
    exact contDiff_const.add (h.mul ih)

theorem centerSmooth (s b : Pair) : ContDiff ℝ 1 (center s b) :=
  (contDiff_piLp 2).mpr fun i => (polySmooth s (curve s b i)).div_const _

theorem refSmooth (s b : Pair) : ContDiff ℝ 1 (reference s b) :=
  (contDiff_piLp 2).mpr fun i => (polySmooth s ((curve s b i).take 8)).div_const _

theorem joint {p : ℝ → V} (hp : ContDiffOn ℝ 1 p n2Neighborhood)
    (b : Pair) (c : ℝ → V) (hc : ContDiff ℝ 1 c) :
    ContDiffOn ℝ 1 (fun x : ℝ × V => residual b p x.1 (c x.1 + x.2))
      (n2Neighborhood ×ˢ (univ : Set V)) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  apply Expr.smooth (S := n2Neighborhood ×ˢ (univ : Set V)) (r := Prod.fst) (z := fun x : ℝ × V => state b (p x.1) (c x.1 + x.2))
    contDiffOn_fst (fun _ hx => hx.1) _ (equation b i)
  intro a
  unfold state
  split_ifs
  · exact ((hc.comp contDiff_fst).add contDiff_snd).contDiffOn
  · exact contDiffOn_const
  · exact hp.comp contDiffOn_fst (fun _ hx => hx.1)

theorem nearMem {s b i : Pair} {R y : ℝ} {e : ℕ}
    (hy : |y - center s b R i| ≤ (e : ℝ) / scale) :
    (near s b i e).Mem (coordSub s R) y := by
  have hd : (0:ℝ) < D := by norm_num [D]
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have he : e * D ≤ (e * D / scale + 1) * scale := by
    have h := Nat.mod_lt (e*D) (show 0 < scale by decide)
    have hh := Nat.div_add_mod (e*D) scale
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (e*D/scale)]
    omega
  have hc : (e:ℝ)*D ≤ ((e*D/scale+1 : ℕ):ℝ)*scale := by exact_mod_cast he
  intro _
  refine ⟨_,TM.rep_row _ _,?_⟩
  have h := mul_le_mul_of_nonneg_right hy hd.le
  change |y - TM.value _ _ / D| * D ≤ _ at h
  rw [show ∀ a : ℝ, |a| * D = |a * D| from fun a => by rw [abs_mul,abs_of_pos hd], sub_mul, div_mul_cancel₀ _ hd.ne'] at h
  change _ ≤ ((↑(e * D / scale + 1) : ℤ) : ℝ)
  rw [Int.cast_natCast]
  exact h.trans (by rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hs).mpr hc)

def Previous (s b : Pair) (R : ℝ) (p : ℝ → V) :=
  b ≠ 1 → dist (p R) (center s 1 R) ≤ radius 1

theorem otherMem {p : ℝ → V} {s b : Pair} {R : ℝ}
    (hp : Previous s b R p) {a : Pair} (ha : a ≠ b) (hb : b ≠ 1) (i : Pair) :
    (near s a i (acc a)).Mem (coordSub s R) (p R i) := by
  have he : a = 1 := by unfold Pair at *; omega
  subst a
  apply nearMem
  have h := hp hb
  rw [dist_eq_norm] at h
  simpa [radius] using (PiLp.norm_apply_le (p R - center s 1 R) i).trans h

def line (x : V) (j : Pair) (t : ℝ) := x + t • direction j

theorem line_zero (x : V) (j : Pair) : line x j 0 = x := by simp [line]

theorem line_deriv (x : V) (j : Pair) : HasDerivAt (line x j) (direction j) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (direction j)).const_add x

theorem variablesDir {p : ℝ → V} {s b : Pair} {R : ℝ} (hp : Previous s b R p)
    {x : V} (hx : x ∈ closedBall 0 outer) (j a i : Pair) :
    Jet.Valid (coordSub s R) (input s b (some j) a i)
      (fun t => state b (p R) (center s b R + line x j t) a i) := by
  unfold input state
  by_cases ha : a = b
  · subst a
    simp only [ite_true]
    refine ⟨?_,direction j i,?_,?_⟩
    · dsimp only
      rw [line_zero]
      apply nearMem
      rw [PiLp.add_apply,add_sub_cancel_left]
      simpa [scale] using (show |x i| ≤ 1100000000 / (scale:ℝ) by
        exact (component hx i).trans (by norm_num [outer,scale]))
    · exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((line_deriv x j).const_add (center s b R))
    · change (if some j = some i then TM.exact D else TM.exact 0).Mem _ _
      by_cases hij : j = i
      · subst j
        simpa [direction] using one_mem (coordSub s R)
      · simpa [direction,hij,Ne.symm hij] using zero_mem (coordSub s R)
  simp only [ha,ite_false]
  split
  · exact Jet.constant (zero_mem _)
  · rename_i hb
    exact Jet.constant (otherMem hp ha hb i)

theorem variablesZero {p : ℝ → V} {s b : Pair} {R : ℝ} (hp : Previous s b R p) (a i : Pair) :
    Jet.Valid (coordSub s R) (input s b none a i)
      (fun _ => state b (p R) (center s b R + 0) a i) := by
  unfold input state
  split
  · exact Jet.constant (nearMem (e := 0) (by simp))
  · rename_i ha
    split
    · exact Jet.constant (zero_mem _)
    · rename_i hb
      exact Jet.constant (otherMem hp ha hb i)

end
end W4_CoupledCluster.CCN2RHFBranch
