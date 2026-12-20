import Stage7CClosure.AdaptiveConvolution

noncomputable section
namespace Stage7C.Adaptive.Packed
open Signed Factored
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def lower (x y : Range) : ℤ :=
  (posLo x:ℤ)*posLo y + (negLo x:ℤ)*negLo y - (posHi x:ℤ)*negHi y - (negHi x:ℤ)*posHi y

def upper (x y : Range) : ℤ :=
  (posHi x:ℤ)*posHi y + (negHi x:ℤ)*negHi y - (posLo x:ℤ)*negLo y - (negLo x:ℤ)*posLo y

theorem scalar {x y : Range} {a b : ℤ} (hx : a = x.lo ∨ a = x.hi)
    (hy : b = y.lo ∨ b = y.hi) : lower x y ≤ a*b ∧ a*b ≤ upper x y := by
  have absParts (r : Range) (n : ℤ) (h : n = r.lo ∨ n = r.hi) :
      (posLo r:ℤ) ≤ n.toNat ∧ (n.toNat:ℤ) ≤ posHi r ∧
      (negLo r:ℤ) ≤ (-n).toNat ∧ ((-n).toNat:ℤ) ≤ negHi r := by
    unfold posLo posHi negLo negHi
    omega
  obtain ⟨al,ah,bl,bh⟩ := absParts _ _ hx
  obtain ⟨cl,ch,dl,dh⟩ := absParts _ _ hy
  have mt {a b c d : ℕ} (h : (a:ℤ) ≤ b) (h' : (c:ℤ) ≤ d) : (a:ℤ)*c ≤ (b:ℤ)*d :=
    mul_le_mul h h' (by positivity) (by positivity)
  have e (n : ℤ) : n = (n.toNat:ℤ)-(-n).toNat := by omega
  rw [e a,e b]
  unfold lower upper
  constructor
  · linarith only [mt al cl,mt bl dl,mt ah dh,mt bh ch]
  · linarith only [mt ah ch,mt bh dh,mt al dl,mt bl cl]

theorem floor_bound (x y : Range) :
    lower x y ≤ (x.mul y).lo * (unit:ℤ) + unit ∧
    -upper x y ≤ -(x.mul y).hi * (unit:ℤ) + unit := by
  have a := scalar (x := x) (y := y) (.inl rfl) (.inl rfl)
  have b := scalar (x := x) (y := y) (.inl rfl) (.inr rfl)
  have c := scalar (x := x) (y := y) (.inr rfl) (.inl rfl)
  have d := scalar (x := x) (y := y) (.inr rfl) (.inr rfl)
  have hl : lower x y ≤ (x.prod y).lo := le_min (le_min a.1 b.1) (le_min c.1 d.1)
  have hh : (x.prod y).hi ≤ upper x y := max_le (max_le a.2 b.2) (max_le c.2 d.2)
  have h (z : ℤ) : z ≤ z / (unit:ℤ) * (unit:ℤ) + unit := by
    norm_num [unit]
    omega
  simp only [Range.mul,Range.down,neg_neg]
  exact ⟨hl.trans (h _),(neg_le_neg hh).trans (h _)⟩

theorem sums (f : ℕ → Range) (n : ℕ) :
    (sum f n).lo = ∑ i : Fin n, (f i.val).lo ∧ (sum f n).hi = ∑ i : Fin n, (f i.val).hi := by
  induction n with
  | zero => simp [sum,point]
  | succ n ih =>
    rw [sum,Range.add,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f := fun i : Fin (n+1) => (f i.val).hi)]
    simp only [ih,Fin.val_castSucc,Fin.val_last,and_self]

theorem lanes {f : ℕ → Range} (hf : bounded f = true) :
    (∀ i : Fin 70, (posHi ∘ f) i.val ≤ width) ∧ (∀ i : Fin 70, (posLo ∘ f) i.val ≤ width) ∧
    (∀ i : Fin 70, (negHi ∘ f) i.val ≤ width) ∧ (∀ i : Fin 70, (negLo ∘ f) i.val ≤ width) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> have h := of_decide_eq_true (each_lt hf i.isLt) <;>
    simp only [Range.radius,Function.comp_apply,posHi,posLo,negHi,negLo] at * <;> omega

theorem enclose {x y : ℕ → Range} (hx : bounded x = true) (hy : bounded y = true) :
    inside (sum (fun i => (x i).mul (y i)) 70) (dot (make left x) (make right y)) = true := by
  obtain ⟨a,b,c,d⟩ := lanes hx
  obtain ⟨e,f,g,h⟩ := lanes hy
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (floor_bound (x (i:Fin 70)) (y i)).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (floor_bound (x (i:Fin 70)) (y i)).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.sum_mul,Finset.sum_neg_distrib] at hl hu
  have hp (v z : ℤ) (hh : v ≤ z * (unit:ℤ) + 70 * unit) : v / (unit:ℤ) - 70 ≤ z := by
    have hi := Int.ediv_mul_le v (by decide +kernel : (unit:ℤ) ≠ 0)
    unfold unit at *
    norm_num at *
    omega
  have low := hp _ _ hl
  have high := hp _ _ hu
  simp only [lower,upper,Finset.sum_add_distrib,Finset.sum_sub_distrib] at low high
  simp only [inside,dot,make,Range.inflate,Range.down,convolution b f,convolution d h,convolution a g,
    convolution c e,convolution a e,convolution c g,convolution b h,convolution d f,Function.comp_apply,
    (sums _ _).1,(sums _ _).2,decide_eq_true_eq,Bool.and_eq_true,Nat.cast_ofNat]
  constructor
  · exact low
  · omega

end Stage7C.Adaptive.Packed
