import Stage7CClosure.PhaseCheck
import Stage7CClosure.PhaseTrig
import Stage7CClosure.PhaseKernel

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def raw (x : ℕ) := (x:ℝ) / 2^160

theorem round_upper (x d : ℕ) (hd : 0 < d) :
    (x:ℝ)/d ≤ ((x+d-1)/d : ℕ) := by
  have hq : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh := Nat.lt_div_mul_add (a := x+d-1) hd
  rw [div_le_iff₀ hq]
  exact_mod_cast (show x ≤ (x+d-1)/d*d by omega)

def shape (i k : Fin 17) := bernstein1D 16 k.val ((1+lobattoNode i)/2)

theorem shape_nn (i k : Fin 17) : 0 ≤ shape i k :=
  bernstein1D_nonneg (by linarith [(lobattoNode_mem_Icc i).1])
    (by linarith [(lobattoNode_mem_Icc i).2])

theorem basis_has (i k : Fin 17) :
    raw (basis i.val k.val).1 ≤ shape i k ∧ shape i k ≤ raw (basis i.val k.val).2 := by
  let x := node i.val
  let b := (mul (powers x k.val) (powers (one.sub x) (16-k.val))).scale (binom k.val)
  have hb : Has b (shape i k) := by
    have h := node_has i
    have he := ((h.pow k.val).mul ((one_has.sub h).pow (16-k.val))).scale (binom k.val)
    have eq : binom k.val = Nat.choose 16 k.val := by
      simp only [binom,factorial_eq,Nat.choose_eq_factorial_div_factorial (by omega : k.val ≤ 16)]
    refine Eq.mp (congrArg (Has _) ?_) he
    unfold shape bernstein1D
    rw [eq]
    ring
  obtain ⟨hl,hr⟩ := hb.toNat (shape_nn i k)
  have e (x : ℕ) : val x = (x:ℝ)/(↑(2^96:ℕ):ℝ)/2^160 := by norm_num [val,unit]; ring
  rw [e] at hl hr
  refine ⟨le_trans ?_ hl,hr.trans ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (Dyad.down_spec b.lo.toNat _)
  · exact div_le_div_of_nonneg_right (round_upper b.hi.toNat _ (by decide)) (by positivity)

def net (p : Panel) : Controls := fun k l => -((control p k.val l.val:ℚ)/2^112)

def tensor (p : Panel) (x y : ℕ → ℕ) :=
  total (fun l => total (fun k => control p k l * x k) 17 * y l) 17

theorem tensor_eq (p : Panel) (x y : ℕ → ℕ) :
    (tensor p x y:ℝ) / (↑(2^176:ℕ):ℝ) / unit =
      ∑ k : Fin 17, ∑ l : Fin 17, (control p k.val l.val:ℝ)/2^112 * raw (x k.val) * raw (y l.val) := by
  simp only [tensor,total_fin,Nat.cast_mul,Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [raw,unit_eq,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem tensor_bounds (p : Panel) (i j : Fin 17) :
    (tensor p (fun k => (basis i.val k).1) (fun k => (basis j.val k).1):ℝ) /
        (↑(2^176:ℕ):ℝ) / unit ≤ -grid (net p) i j ∧
      -grid (net p) i j ≤ (tensor p (fun k => (basis i.val k).2) (fun k => (basis j.val k).2):ℝ) /
        (↑(2^176:ℕ):ℝ) / unit := by
  have eq : -grid (net p) i j =
      ∑ k : Fin 17, ∑ l : Fin 17, (control p k.val l.val:ℝ)/2^112 * shape i k * shape j l := by
    simp [grid,net,shape,neg_mul,Finset.sum_neg_distrib]
  rw [tensor_eq,tensor_eq,eq]
  have nn (n : ℕ) : 0 ≤ raw n := by unfold raw; positivity
  constructor
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (basis_has i k).1 (by positivity))
      (basis_has j l).1 (nn _) (mul_nonneg (by positivity) (shape_nn _ _))
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (basis_has i k).2 (by positivity))
      (basis_has j l).2 (shape_nn _ _) (mul_nonneg (by positivity) (nn _))

theorem collocate_has (p : Panel) (i j : Fin 17) :
    Has (collocate p i.val j.val) (-grid (net p) i j) := by
  simp only [collocate,basisTable,tab_eq,Has,val,Int.cast_natCast]
  have h := tensor_bounds p i j
  refine ⟨le_trans ?_ h.1,h.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
      (Dyad.down_spec _ _)) upos.le
  · exact div_le_div_of_nonneg_right (round_upper _ _ (by decide)) upos.le

theorem onNet_le {p : Panel} (h : onNet p = true) (k l : Fin 17) :
    (net p k l : ℝ) ≤ -(p.top:ℝ)/2^100 := by
  have he := of_decide_eq_true (each_lt (each_lt h k.isLt) l.isLt)
  have hh : (p.top:ℝ)*2^12 ≤ (control p k.val l.val:ℝ) := by exact_mod_cast he
  simp only [net,Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  linarith only [hh]

end Stage7C.Phase
