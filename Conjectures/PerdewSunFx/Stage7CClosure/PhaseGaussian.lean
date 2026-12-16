import Stage7CClosure.PhaseMatrix

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {a U : Box} {t u : ℝ}

theorem Time.pos (h : Time a t) : 0 < t :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast h.2.1) upos : 0 < val a.lo) h.1.1

theorem mul_nn {r s : Box} (hr : 0 ≤ r.lo) (hr' : 0 ≤ r.hi)
    (hs : 0 ≤ s.lo) (hs' : 0 ≤ s.hi) : 0 ≤ (mul r s).lo ∧ 0 ≤ (mul r s).hi := by
  have hq : (0:ℤ) < unit := by decide
  have h0 : 0 ≤ (r.prod s).lo := by
    simp only [Signed.Range.prod,le_min_iff]
    exact ⟨⟨mul_nonneg hr hs,mul_nonneg hr hs'⟩,⟨mul_nonneg hr' hs,mul_nonneg hr' hs'⟩⟩
  have h1 : 0 ≤ (r.prod s).hi := (mul_nonneg hr hs).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨Int.ediv_nonneg h0 hq.le, neg_nonneg.mpr (Int.ediv_nonpos_of_nonpos_of_neg
    (neg_nonpos.mpr h1) hq)⟩

theorem Time.hi (h : Time a t) : 0 ≤ a.hi := by
  have hh := h.pos.trans_le h.1.2
  rw [val,div_pos_iff_of_pos_right upos] at hh
  exact_mod_cast hh.le

theorem pos_g (i : Fin 8) : 0 < (gaussianRate i.val).lo := by
  have h := (certificate.p_pos i).trans_le (gaussian_has i).2
  rw [val,div_pos_iff_of_pos_right upos] at h
  exact_mod_cast h

def matrixE (t : ℝ) (i j : ℕ) := Full.matrix blocksE i j t

def pairTerm (t : ℝ) (i j : Fin 8) (k l : ℕ) :=
  let p := rateE i
  let q := rateE j*t^2
  matrixE t (ix i.val k) (ix j.val l) * ((q/(p+q))^k*(p/(p+q))^l)

def pairCoeff (t : ℝ) (i j : Fin 8) (r : Fin 13) :=
  ∑ k : Fin 7, if k.val ≤ r.val ∧ r.val-k.val < 7 then
    pairTerm t i j k.val (r.val-k.val) else 0

def joint (t : ℝ) (i j : Fin 8) :=
  rateE i * (rateE j*t^2)/(rateE i + rateE j*t^2)

theorem joint_nn (t : ℝ) (i j : Fin 8) : 0 ≤ joint t i j := by
  have h1 : 0 < rateE i := certificate.p_pos i
  have h2 : 0 < rateE j := certificate.p_pos j
  unfold joint
  positivity

theorem pair_model (h : Time a t) (i j : Fin 8) :
    Model (pair (amplitude blocksE (waves blocksE a)) a i.val j.val)
      (joint t i j) 13 (pairCoeff t i j) := by
  have hp := gaussian_has i
  have hq := (gaussian_has j).mul (h.1.mul h.1)
  rw [← sq] at hq
  have ht := mul_nn h.2.1.le h.hi h.2.1.le h.hi
  have hq0 := mul_nn (pos_g j).le (pos_g j).le ht.1 ht.2
  have hd := hp.add hq
  have hd0 := add_pos_of_pos_of_nonneg (pos_g i) hq0.1
  unfold pair
  simp only [tab_eq]
  refine poly_has le_rfl ((hp.mul hq).div hd hd0) (joint_nn _ _ _) ?_
  intro r
  refine sum_has ?_
  intro k
  split
  · simp only [pairTerm,matrixE]
    exact (amplitude_has blocksE h _ _).mul (((hq.div hd hd0).pow _).mul ((hp.div hd hd0).pow _))
  · exact zero_has

theorem pair_sum (t u : ℝ) (i j : Fin 8) :
    (∑ r : Fin 13, pairCoeff t i j r * hermiteSingle6 (joint t i j) r.val u) =
      ∑ k : Fin 7, ∑ l : Fin 7, matrixE t (ix i.val k.val) (ix j.val l.val) *
        hermitePair6 (rateE i) (rateE j*t^2) k.val l.val u := by
  let f := fun (k l : ℕ) => pairTerm t i j k l * hermiteSingle6 (joint t i j) (k+l) u
  simp only [pairCoeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he (r : Fin 13) :
      (if k.val ≤ r.val ∧ r.val-k.val < 7 then pairTerm t i j k.val (r.val-k.val) else 0) *
        hermiteSingle6 (joint t i j) r.val u =
      ∑ l : Fin 7, if r.val = k.val + l.val then f k.val l.val else 0 := by
    split
    · rename_i ha
      let l : Fin 7 := ⟨r.val-k.val,ha.2⟩
      rw [Finset.sum_eq_single l]
      · rw [ite_eq_left (show r.val=k.val+l.val by unfold l; dsimp; omega)]
        unfold f l
        simp only [Nat.add_sub_of_le ha.1]
      · intro l' _ hne
        rw [ite_eq_right (by intro g; apply hne; apply Fin.ext; unfold l; dsimp; omega)]
      · simp
    · rename_i hn
      rw [zero_mul]
      exact (Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (⟨k.val+l.val,by omega⟩ : Fin 13)]
  · simp only [ite_true,f,pairTerm,joint,hermitePair6]
    ring
  · intro r _ hn
    rw [ite_eq_right (by intro e; exact hn (Fin.ext e))]
  · simp

def rowE (t u : ℝ) (i : Fin 8) :=
  (∑ k : Fin 7, matrixE t (ix i.val k.val) 0 * hermiteSingle6 (rateE i) k.val u) +
  (∑ l : Fin 7, matrixE t 0 (ix i.val l.val) * hermiteSingle6 (rateE i*t^2) l.val u) +
  ∑ j : Fin 8, ∑ r, pairCoeff t i j r * hermiteSingle6 (joint t i j) r.val u

theorem rowE_eq (t u : ℝ) : (∑ i, rowE t u i)*u = gaussian t u := by
  rw [gaussian,split_matrix blocksE eIndex t (hermiteScaledEntry6 rateE 1 t u) (by rfl)]
  simp only [rowE,pair_sum,Finset.sum_add_distrib,Fintype.sum_prod_type,
    eIndex,ix,hermiteScaledEntry6,one_pow,mul_one,add_mul,Finset.sum_mul,
    matrixE,mul_comm u,← mul_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem gauss_has (h : Time a t) (hu : Has U u) :
    Has (gaussValue (frame a) U) (gaussian t u) := by
  rw [← rowE_eq]
  refine Has.mul ?_ hu
  refine sum_has ?_
  intro i
  let m := amplitude blocksE (waves blocksE a)
  have hp : 0 < rateE i := certificate.p_pos i
  have h1 : Model (direct m i.val) (rateE i) 7 (fun k => matrixE t (ix i.val k.val) 0) := by
    unfold direct
    simp only [tab_eq]
    refine poly_has (by decide) (gaussian_has i) hp.le ?_
    intro k
    exact amplitude_has blocksE h _ _
  have h2 : Model (reverseCol m a i.val) (rateE i*t^2) 7
      (fun k => matrixE t 0 (ix i.val k.val)) := by
    have hw := (gaussian_has i).mul (h.1.mul h.1)
    rw [← sq] at hw
    unfold reverseCol
    simp only [tab_eq]
    refine poly_has (by decide) hw (by positivity) ?_
    intro k
    exact amplitude_has blocksE h _ _
  have he := (eval_has (by decide) h1 hp.le hu).add (eval_has (by decide) h2 (by positivity) hu)
  have hs : Has (Signed.sum (fun j => evaluateG (pair m a i.val j) (mul U U)) 8)
      (∑ j : Fin 8, ∑ r, pairCoeff t i j r * hermiteSingle6 (joint t i j) r.val u) :=
    sum_has fun j => eval_has le_rfl (pair_model h i j) (joint_nn _ _ _) hu
  simp only [frame,bankE,cached_eq,tab_eq]
  exact he.add hs

end Stage7C.Phase
