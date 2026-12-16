import Stage7CClosure.PhaseNodes
import Stage7CClosure.PhaseOrigin

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def contactY (t : ℝ) (i : Fin 14) :=
  Full.matrix blocksY (i.val+1) 0 t * (rateY i^2/(4*Real.pi)) +
  Full.matrix blocksY 0 (i.val+1) t * ((rateY i*t)^2/(4*Real.pi))

theorem atZero_eq {t : ℝ} (h : 0 < t) :
    complexScaledSmoothResidual certificate spec.alpha t 0 =
      t^2 * (t + 2 * ∑ i, contactY t i) := by
  have hy : yukawa t 0 = ∑ i, contactY t i := by
    rw [yukawa,split_matrix blocksY Fin.val t (yukawaScaledEntry6 rateY 1 t 0) (by rfl)]
    simp only [yukawaScaledEntry6,mul_zero,neg_zero,Real.exp_zero,mul_one,
      zero_mul,Finset.sum_const_zero,add_zero,contactY,Finset.sum_add_distrib,mul_assoc]
  rw [residual_eq h,← rowE_eq,hy]
  ring

theorem atZero_has {a : Box} {t : ℝ} (h : Time a t) :
    Has (atZero a) (complexScaledSmoothResidual certificate spec.alpha t 0) := by
  let m := amplitude blocksY (waves blocksY a)
  let f := fun i => (ySingle (screenRate i) (m (i+1) 0)).add
      (ySingle (mul (screenRate i) a) (m 0 (i+1)))
  have hv : Has (Signed.sum f 14) (∑ i, contactY t i) :=
    sum_has fun i => (single_ok (screen_has i) (amplitude_has blocksY h (i.val+1) 0)).add
      (single_ok ((screen_has i).mul h.1) (amplitude_has blocksY h 0 (i.val+1)))
  have hh := (h.1.mul h.1).mul (h.1.add (hv.scale 2))
  rw [← sq,Nat.cast_ofNat,mul_comm _ (2:ℝ)] at hh
  rw [atZero_eq h.pos]
  exact hh

theorem last_node : lobattoNode 16 = -1 := by
  rw [lobattoNode,lobattoAngle,show (↑(16:Fin 17).val:ℝ)*Real.pi/16 = Real.pi by norm_num,
    Real.cos_pi]

theorem origin (x : ℝ) : physNode 0 x 16 = 0 := by
  rw [physNode,affineMap,last_node]
  ring

theorem edge_grid {c d : Controls} (h : ∀ k, c k 0 = d k 0) (i : Fin 17) :
    grid c i 16 = grid d i 16 := by
  unfold grid
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · rw [hj,h]
  · have hn : j.val ≠ 0 := by intro e; exact hj (Fin.ext e)
    simp [bernstein1D,last_node,zero_pow hn]

def Edge.Fits (e : Edge) (s : Sample) :=
  Has e.yd s.yd ∧ Has e.ys s.ys ∧ ∀ k, s.net k 0 = net (edgePanel e) k 0

theorem edge_sound {e : Edge} {s : Sample} (h : e.Fits s)
    (hc : each (onEdge e) 17 = true) {z : S6Box} (ha : z.ta = scale e.a)
    (hb : z.tb = scale e.b) (hu : z.uc = 0) (i : Fin 17) : s.nodeOK z i 16 := by
  obtain ⟨ht,hh⟩ := Bool.and_eq_true_iff.mp (each_lt hc i.isLt)
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ht
  have ht' : Time (argT e.a e.b i.val) (physNode (scale e.a) (scale e.b) i) :=
    ⟨time_has _ _ _,ht⟩
  have hc' := (((atZero_has ht').sub (h.1.add ((ht'.1.pow 6).mul h.2.1))).add
    (collocate_has (edgePanel e) i 16)).radius
  simp only [Sample.nodeOK,ha,hb,hu,Rat.cast_zero,origin,Sample.hat,mul_zero,zero_add,edge_grid h.2.2 i]
  rw [sub_eq_add_neg _ (grid _ _ _)]
  refine hc'.trans (le_trans (div_le_div_of_nonneg_right
    (Int.cast_le.mpr (Int.ofNat_le.mpr (of_decide_eq_true hh))) upos.le) ?_)
  norm_num [eps,unit]

end Stage7C.Phase
