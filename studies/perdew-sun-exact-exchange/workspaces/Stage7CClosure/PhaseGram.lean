import Stage7CClosure.PhaseSign

noncomputable section
namespace Stage7C.Phase.Vector
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem line_eq (b : ℤ) (f : ℕ → ℤ) (s n : ℕ) :
    line b f s n = ∑ i : Fin n, f (s+i.val) * b^i.val := by
  induction n generalizing s with
  | zero => simp [line]
  | succ n ih =>
    rw [line,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,add_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s+1+i.val = s+(i.val+1) by omega]
    ring

def flat (n : ℕ) (f : ℕ → ℕ → ℤ) (k : ℕ) := f (k/n) (k%n)

theorem outer_eq (n : ℕ) (f g : ℕ → ℤ) :
    line (shift n) f 0 n * line base g 0 n =
      encode (n*n) (flat n fun i j => f i * g j) := by
  rw [line_eq,line_eq,encode,← Equiv.sum_comp (@finProdFinEquiv n n),Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,zero_add,shift_eq,Nat.cast_pow,← pow_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := (@finProdFinEquiv n n).symm_apply_apply (i,j)
  rw [finProdFinEquiv_symm_apply] at he
  have hi := congrArg (fun a => a.1.val) he
  have hj := congrArg (fun a => a.2.val) he
  change (finProdFinEquiv (i,j)).val/n = i.val at hi
  change (finProdFinEquiv (i,j)).val%n = j.val at hj
  rw [flat,hi,hj,show (finProdFinEquiv (i,j)).val = j.val+n*i.val from rfl,pow_add]
  ring

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) :
    Signed.isum f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [Signed.isum]
  | succ n ih => rw [Signed.isum,ih,Fin.sum_univ_castSucc]; rfl

theorem packed_eq (n : ℕ) (b : Block) (im : Bool) :
    packed n b im = encode (n*n) (flat n (gram im b)) := by
  rw [packed,isum_eq]
  cases im <;>
    simp only [outer,Bool.false_eq_true,ite_false,ite_true,outer_eq,encode,flat,gram,
      isum_eq,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,add_mul,sub_mul] <;>
    congr 1 <;> rw [Finset.sum_comm]

theorem component_bound (b x : ℕ) (hx : x < 2^64) :
    |Signed.component b x| ≤ (2:ℤ)^64 := by
  unfold Signed.component
  split <;> simp <;> exact_mod_cast hx.le

theorem gram_bound (b : Block) (hb : b.rows.length ≤ 1024) (im : Bool) (i j : ℕ) :
    |gram im b i j| < digit := by
  have hr (r : Row) (k : ℕ) : |Signed.re r k| ≤ (2:ℤ)^64 :=
    component_bound _ _ (Nat.mod_lt _ (by positivity))
  have hs (r : Row) (k : ℕ) : |Signed.im r k| ≤ (2:ℤ)^64 :=
    component_bound _ _ (Nat.mod_lt _ (by positivity))
  rw [gram,isum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_le_card_nsmul _ _ ((2:ℤ)^129) ?_).trans_lt ?_)
  · intro k _
    let r := row b k.val
    have prod {x y : ℤ} (hx : |x| ≤ 2^64) (hy : |y| ≤ 2^64) : |x*y| ≤ 2^64*2^64 := by
      rw [abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
    split
    · exact (abs_sub _ _).trans ((add_le_add (prod (hr r i) (hs r j)) (prod (hs r i) (hr r j))).trans
        (by norm_num))
    · exact (abs_add_le _ _).trans ((add_le_add (prod (hr r i) (hr r j)) (prod (hs r i) (hs r j))).trans
        (by norm_num))
  · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hl : (b.rows.length:ℤ) ≤ 1024 := by exact_mod_cast hb
    norm_num [digit]
    omega

end Stage7C.Phase.Vector
