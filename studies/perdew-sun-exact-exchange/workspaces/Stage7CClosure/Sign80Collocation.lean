import Stage7CClosure.Sign80Rect
import Stage7CClosure.Sign80Tensor
import Stage7CClosure.Sign80MeshProof

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {m : ℕ}

def shape (m : ℕ) (i k : Fin (m+1)) := bernstein1D m k.val (node m i)

theorem shape_nn (i k : Fin (m+1)) : 0 ≤ shape m i k :=
  bernstein1D_nonneg (node_mem i).1 (node_mem i).2

theorem basis_has (hm : 0 < m) (i k : Fin (m+1)) :
    raw (basis m i.val k.val).1 ≤ shape m i k ∧ shape m i k ≤ raw (basis m i.val k.val).2 := by
  let x := unitNode m i.val
  let b := (mul (powers x k.val) (powers (one.sub x) (m-k.val))).scale (binom m k.val)
  have hb : Has b (shape m i k) := by
    have h := unitNode_has hm i
    have he := ((h.pow k.val).mul ((one_has.sub h).pow (m-k.val))).scale (binom m k.val)
    have eq : binom m k.val = Nat.choose m k.val := by
      simp only [binom,factorial_eq,Nat.choose_eq_factorial_div_factorial (by omega : k.val ≤ m)]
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

def upper (p : Tile) := -(p.top:ℝ)/2^52

def ordinates (m : ℕ) (p : Tile) (i j : ℕ) :=
  if i < m+1 ∧ j < p.n+1 then -(Phase.control p.data.panel i j:ℝ)/2^112 else upper p

def net (m : ℕ) (p : Tile) (i : Fin (m+1)) (j : Fin (p.n+1)) :=
  ∑ k : Fin (m+1), ∑ l : Fin (p.n+1),
    ordinates m p k l * shape m i k * shape p.n j l

theorem onNet_le {p : Tile} (h : onNet m p = true) (i j : ℕ) :
    ordinates m p i j ≤ upper p := by
  unfold ordinates
  split
  · rename_i he
    have hh := Nat.ble_eq.mp (each_lt (each_lt h he.1) he.2)
    have hh' : (p.top:ℝ)*2^60 ≤ Phase.control p.data.panel i j := by exact_mod_cast hh
    unfold upper
    linarith only [hh']
  · exact le_rfl

def tensor (m : ℕ) (p : Tile) (x y : ℕ → ℕ) :=
  total (fun l => total (fun k => Phase.control p.data.panel k l * x k) (m+1) * y l) (p.n+1)

theorem tensor_eq (m : ℕ) (p : Tile) (x y : ℕ → ℕ) :
    (tensor m p x y:ℝ) / (↑(2^176:ℕ):ℝ) / unit =
      ∑ k : Fin (m+1), ∑ l : Fin (p.n+1), (Phase.control p.data.panel k.val l.val:ℝ)/2^112 *
        raw (x k.val) * raw (y l.val) := by
  simp only [tensor,total_fin,Nat.cast_mul,Finset.sum_mul,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [raw,unit_eq,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem tensor_bounds (hm : 0 < m) (p : Tile) (hn : 0 < p.n) (i : Fin (m+1)) (j : Fin (p.n+1)) :
    (tensor m p (fun k => (basis m i k).1) (fun k => (basis p.n j k).1):ℝ) /
        (↑(2^176:ℕ):ℝ) / unit ≤ -net m p i j ∧
      -net m p i j ≤ (tensor m p (fun k => (basis m i k).2) (fun k => (basis p.n j k).2):ℝ) /
        (↑(2^176:ℕ):ℝ) / unit := by
  have eq : -net m p i j =
      ∑ k : Fin (m+1), ∑ l : Fin (p.n+1), (Phase.control p.data.panel k l:ℝ)/2^112 *
        shape m i k * shape p.n j l := by
    simp only [net,ordinates,Fin.isLt,true_and,ite_true,neg_div,neg_mul,Finset.sum_neg_distrib,neg_neg]
  rw [tensor_eq,tensor_eq,eq]
  have nn (n : ℕ) : 0 ≤ raw n := by unfold raw; positivity
  constructor
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (basis_has hm i k).1 (by positivity))
      (basis_has hn j l).1 (nn _) (mul_nonneg (by positivity) (shape_nn _ _))
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (basis_has hm i k).2 (by positivity))
      (basis_has hn j l).2 (shape_nn _ _) (mul_nonneg (by positivity) (nn _))

theorem collocate_has (hm : 0 < m) (p : Tile) (hn : 0 < p.n) (i : Fin (m+1)) (j : Fin (p.n+1)) :
    Has (collocate m p i j) (-net m p i j) := by
  simp only [collocate,Has,val,Int.cast_natCast]
  have h := tensor_bounds hm p hn i j
  refine ⟨le_trans ?_ h.1,h.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
      (Dyad.down_spec _ _)) upos.le
  · exact div_le_div_of_nonneg_right (round_upper _ _ (by decide)) upos.le

theorem net_eq (p : Tile) (a b c d : ℝ) (ht : a < b) (hu : c < d)
    (i : Fin (m+1)) (j : Fin (p.n+1)) :
    surface m p.n (ordinates m p) a b c d (coord a b m i) (coord c d p.n j) = net m p i j := by
  rw [surface,arg_coord ht,arg_coord hu,Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_range]; rfl

end Stage7C.Sign80.Lobatto
