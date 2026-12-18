import Stage7CClosure.AdaptiveDot

noncomputable section
namespace Stage7C.Adaptive.Packed
open Signed Factored
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem sum_append (f : ℕ → Range) (i n : ℕ) :
    sum f (i+n) = (sum f i).add (sum (fun j => f (i+j)) n) := by
  induction n with
  | zero => simp [sum,Range.add,point]
  | succ n ih =>
    rw [← Nat.add_assoc,sum,ih,sum.eq_2 (fun j => f (i+j)) n]
    simp only [Range.add,add_assoc]

theorem reshape (f : ℕ → Range) (n : ℕ) :
    sum f (7*n) = sum (fun i => sum (fun k => f (7*i+k)) 7) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,sum_append,ih,sum.eq_2 (fun i => sum (fun k => f (7*i+k)) 7) n]

theorem inner_eq (code : ℕ) (row data : Coeff) :
    General.inner code row data =
      sum (fun k => (load data k).mul (coord code row k)) 70 := by
  rw [show 70 = 7*8 + 14 by decide,sum_append,reshape]
  unfold General.inner
  have cong {n : ℕ} {f g : ℕ → Range} (h : ∀ i, i < n → f i = g i) : sum f n = sum g n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum,sum.eq_2 g n,ih (fun i hi => h i (by omega)),h n (by omega)]
  apply congrArg₂ Range.add
  · refine cong fun i hi => cong fun k hk => ?_
    rw [coord,ite_eq_left (by omega : 7*i+k < 56),show (7*i+k)/7 = i by omega,
      show (7*i+k)%7 = k by omega]
  · refine cong fun k _ => ?_
    rw [coord,ite_eq_right (by omega : ¬7*8+k < 56)]

theorem inside_scale {x y z : Range} {k : ℕ}
    (h : inside x y = true) (g : inside (y.scale k) z = true) : inside (x.scale k) z = true := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h g ⊢
  simp only [Range.scale] at g ⊢
  exact ⟨g.1.trans (mul_le_mul_of_nonneg_right h.1 (by positivity)),
    (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans g.2⟩

theorem checked {code j : ℕ} {rows : List Coeff} {ws : List Words} {p : Cache}
    {values : List (Range × Range)} (hp : bounded (load p.endpoint) = true)
    (hq : bounded (load p.secant) = true) (h : valid code rows ws = true)
    (k : products (make left (load p.endpoint)) (make left (load p.secant)) j ws values = true) :
    General.productsAt code p j rows values = true := by
  induction rows generalizing ws values j with
  | nil =>
    cases ws <;> cases values <;> simp_all [valid,products,General.productsAt]
  | cons r rs ih =>
    cases ws with
    | nil => simp [valid] at h
    | cons w ws =>
      cases values with
      | nil => simp [products] at k
      | cons v vs =>
        simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨hb,ha⟩,hb'⟩,hc⟩,hd⟩,hr⟩ := h
        have hw : make right (coord code r) = w := by
          cases w
          simp only [make] at ha hb' hc hd ⊢
          rw [ha,hb',hc,hd]
        subst w
        simp only [products,Bool.and_eq_true] at k
        simp only [General.productsAt,Bool.and_eq_true,inner_eq]
        exact ⟨⟨inside_scale (enclose hp hb) k.1.1,inside_scale (enclose hq hb) k.1.2⟩, ih hr k.2⟩

end Stage7C.Adaptive.Packed
