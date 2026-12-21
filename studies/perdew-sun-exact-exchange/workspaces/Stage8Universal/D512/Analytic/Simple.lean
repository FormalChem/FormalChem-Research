import Stage8Universal.D512.Core.GridValues
import Stage8Universal.D512.Analytic.Decode
import Stage8Universal.Analytic.LeafBound

namespace Stage8Universal.D512.Simple
open Stage8Universal.Core Stage8Universal.D512.Basis Stage8Universal.Bernstein
set_option maxHeartbeats 1000000

theorem linearNum_floor {n k : ℕ} {l r w v : ℤ} {f : ℕ → ℤ}
    (hk : k ≤ n+1) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlw : l ≤ w) (hrw : r ≤ w)
    (hv : v ≤ 0) (hf : ∀ i ≤ n, v ≤ f i) :
    ((n+1:ℕ):ℤ)*w*v ≤ linearNum n l r f k := by
  have ht : ((n+1-k:ℕ):ℤ) + k = ((n+1:ℕ):ℤ) := by omega
  have h1 : ((n+1-k:ℕ):ℤ)*w*v ≤ ((n+1-k:ℕ):ℤ)*l*f k := by
    by_cases h : k = n+1
    · simp [h]
    refine le_trans (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hlw (by positivity)) hv) ?_
    exact mul_le_mul_of_nonneg_left (hf _ (by omega)) (by positivity)
  have h2 : (k:ℤ)*w*v ≤ k*r*atPrev f k := by
    cases k with
    | zero => simp
    | succ k =>
      refine le_trans (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hrw (by positivity)) hv) ?_
      exact mul_le_mul_of_nonneg_left (hf k (by omega)) (by positivity)
  rw [← ht,add_mul,add_mul]
  exact add_le_add h1 h2

theorem linear_floor {n k : ℕ} {l r w v : ℤ} {f : ℕ → ℤ}
    (hk : k ≤ n+1) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlw : l ≤ w) (hrw : r ≤ w)
    (hv : v ≤ 0) (hf : ∀ i ≤ n, v ≤ f i) :
    w*v / Q ≤ linear n l r Q f k := by
  have hq : (0:ℤ) < Q := by decide +kernel
  rw [linear,Int.le_ediv_iff_mul_le (by positivity)]
  rw [mul_left_comm]
  refine le_trans ?_ (linearNum_floor hk hl hr hlw hrw hv hf)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Int.ediv_mul_le _ hq.ne') (by positivity)

theorem base_nonneg {z : Box} {g : List ℕ} (h : test z g = true) :
    ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ base 60 220 z (readGrid g) i j := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hr,ht,hu,hw,hg,ha,hb,hc⟩,hrows⟩ := h
  have lower (j : ℕ) (hj : j ≤ 60) (i : ℕ) (hi : i ≤ 60) :
      -(cap z:ℤ) ≤ -(readGrid g i j + B + 220) := by
    have hi' : i < g.length := by omega
    have hd := upper_le hw (List.all_eq_true.mp hrows g[i] (List.getElem_mem _)) j (by omega)
    rw [readGrid,List.getElem?_eq_getElem hi',Option.getD_some,field]
    unfold radix sign B at *
    omega
  intro i hi' j hj
  let h₁ (p : ℕ) := linear 60 (Q-(z.r:ℤ)) (Q-(z.t:ℤ)) Q
    (fun k => -(readGrid g k p + B + 220))
  let h₂ (p : ℕ) := linear 61 (Q+(z.r:ℤ)) (Q+(z.t:ℤ)) Q (h₁ p) i
  have h₁b (p : ℕ) (hp : p ≤ 60) (k : ℕ) (hk : k ≤ 61) : first z ≤ h₁ p k :=
    linear_floor hk (by omega) (by omega) le_rfl (by omega) (by omega) (lower p hp)
  have h₂b (p : ℕ) (hp : p ≤ 60) : second z ≤ h₂ p :=
    linear_floor hi' (by omega) (by omega) (by omega) le_rfl ha (h₁b p hp)
  let a : ℤ := if z.inv then z.u else Q
  let b : ℤ := if z.inv then z.v else Q
  have hz : ((61:ℕ):ℤ)*hi z*second z ≤ linearNum 60 a b h₂ j := by
    apply linearNum_floor hj _ _ _ _ hb h₂b <;> simp only [a,b,Simple.hi] <;> split_ifs <;> omega
  let m := if z.inv then 61*Q else (61-j)*z.u + j*z.v
  have hm : 61*lo z ≤ m := by
    unfold lo m
    split
    · exact le_rfl
    · have hmul := Nat.mul_le_mul_left j hu
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right z.u hj
      omega
  have hm' : 61*(lo z:ℤ) ≤ m := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℤ) ≤ 2*B)
  have hq : (0:ℤ) < Q := by decide +kernel
  change 0 ≤ (3*linearNum 60 a b h₂ j + 2*(B:ℤ)*m) / (3*((61*Q:ℕ):ℤ))
  apply Int.ediv_nonneg _ (by positivity)
  push_cast at hz
  linarith only [hz,hp,hc]

private theorem all_true {f : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = true) :
    every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every, Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h n (by omega)⟩

theorem simple_sound {z : Box} {g : List ℕ} {t : Tree}
    (h : D512.isSimple t = true) (hg : test z g = true)
    (M : ℝ) (ps : List Piece) (T : ℕ) :
    CheckedTree M ps T 60 t z (Rows.base 60 220 z (readGrid g)) := by
  have he : t = .leaf .simple := by
    cases t with
    | fork => contradiction
    | leaf m => cases m <;> first | rfl | contradiction
  rw [he,CheckedTree,Evidence,Rows.base_eq,Rows.nonnegative_eq]
  apply all_true
  intro i hi
  apply all_true
  intro j hj
  exact decide_eq_true (base_nonneg hg i (by omega) j (by omega))

end Stage8Universal.D512.Simple
