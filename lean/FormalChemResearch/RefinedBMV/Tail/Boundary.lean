module

public import FormalChemResearch.RefinedBMV.Tail.Extension

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open Polynomial Finset Clearing
noncomputable section

/-- A Newton step on the exponents is a shifted Euler derivative. -/
def moment {ι : Type} (s : Finset ι) (c : ι → ℝ) (a : ι → ℕ) : ℝ[X] :=
  ∑ i ∈ s, C (c i) * X ^ a i

variable {ι : Type} {s : Finset ι} {c : ι → ℝ} {a : ι → ℕ}

theorem moment_step (r : ℝ) :
    moment s (fun i => c i * (a i - r)) a =
      X * derivative (moment s c a) - C r * moment s c a := by
  simp only [moment,derivative_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : a i with
  | zero => simp; ring
  | succ k =>
    rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,pow_succ,map_mul,map_sub]
    ring

theorem vanish (xs : List ℝ) (k d : ℕ) (hk : k < d)
    (h : (X-1)^d ∣ moment s c a) :
    ∑ i ∈ s, c i * pivot (a i) xs k = 0 := by
  induction xs generalizing k d c with
  | nil =>
    have e : X - C (1:ℝ) ∣ moment s c a := by
      rw [map_one]
      exact (dvd_pow_self _ (by omega : d ≠ 0)).trans h
    simpa [IsRoot,moment,eval_finsetSum,pivot] using dvd_iff_isRoot.mp e
  | cons r xs ih =>
    cases k with
    | zero =>
      have e : X - C (1:ℝ) ∣ moment s c a := by
        rw [map_one]
        exact (dvd_pow_self _ (by omega : d ≠ 0)).trans h
      simpa [IsRoot,moment,eval_finsetSum,pivot] using dvd_iff_isRoot.mp e
    | succ k =>
      cases d with
      | zero => omega
      | succ d =>
        simp only [pivot,List.take_succ_cons,List.map_cons,List.prod_cons,← mul_assoc]
        apply ih k d (by omega) (c := fun i => c i * (a i - r))
        rw [moment_step]
        obtain ⟨p,hp⟩ := h
        rw [hp,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_add
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _)
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem mixed_vanish {b : ι → ℕ} {d k : ℕ} (hk : k < d)
    (h : ∀ z : ℝ, (X-1)^d ∣ moment s (fun i => c i*z^b i) a)
    (xs ys : List ℝ) (l : ℕ) :
    cell s c (fun i => a i) (fun i => b i) xs ys k l = 0 := by
  have e : moment s (fun i => c i*pivot (a i) xs k) b = 0 := by
    apply Polynomial.funext
    intro z
    simp only [moment,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
    refine (sum_congr rfl fun i _ => ?_).trans (vanish xs k d hk (h z))
    ring
  exact vanish ys l (l+1) (by omega) (by rw [e]; exact dvd_zero _)

theorem discr_divides (b c : ℝ[X]) (n u : ℕ) (h : u/100+u/10%10+u%10=5) :
    (discr (b^5) (c^5))^4 ∣ cleared (n:ℝ[X]) (b^5) (c^5) (b^n) (c^n) u := by
  let f := geom (1:ℝ[X])^(u/100) * geom (b^5)^(u/10%10) * geom (b^5*c^5)^(u%10)
  have he : divided (n:ℝ[X]) (b^5) (c^5) ((b^n)^5) ((c^n)^5) 4 0 (u/100) (u/10%10) (u%10) =
      24 * discr (b^5) (c^5)^4 * PowerSeries.coeff n f := by
    apply Polynomial.funext
    intro z
    let g := evalRingHom z
    have hm (a : ℝ[X]) : PowerSeries.map g (geom a) = geom (g a) := by
      ext i
      simp [PowerSeries.coeff_map,geom]
    change g _ = g _
    rw [map_divided,map_mul,map_mul,← PowerSeries.coeff_map]
    simp only [map_pow,map_natCast,map_ofNat,f,hm,map_one,Clearing.discr,map_sub,map_mul]
    rw [show (g b ^ n)^5 = (g b ^ 5)^n by rw [← pow_mul,← pow_mul,Nat.mul_comm],
      show (g c ^ n)^5 = (g c ^ 5)^n by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    exact divided_value (g b^5) (g c^5) n 0 4 _ _ _ (by decide) h
  unfold cleared
  dsimp only
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem expression_divides (b c : ℝ[X]) (n : ℕ) (q : Fin 7) (i : Fin 6)
    (s v w : ℝ[X]) (h : X-1 ∣ discr (b^5) (c^5)) :
    (X-1)^4 ∣ expression q i (n:ℝ[X]) (b^5) (c^5) (b^n) (c^n) s v w := by
  apply (pow_dvd_pow_of_dvd h 4).trans
  let p := coordinates (n:ℝ[X]) (b^5) (c^5) (c^n) q s v w
  have h₀ (u : ℕ) (hu : u/100+u/10%10+u%10=5) :
      discr (b^5) (c^5)^4 ∣ scale (cleared (n:ℝ[X]) (b^5) (c^5) (b^n) (c^n))
        p.1 p.2.1 p.2.2 u :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (discr_divides b c n u hu) _) _) _
  fin_cases i <;> simp only [expression,row] <;>
    repeat' first | apply dvd_add | apply dvd_sub | exact h₀ _ (by decide) |
      exact dvd_mul_of_dvd_right (h₀ _ (by decide)) _

def indexX (m : ℕ) (e : Exponent) := 5*e 1+(51+m)*e 3
def indexY (m : ℕ) (e : Exponent) := 5*e 2+(51+m)*e 4

theorem ordinary (q : Fin 7) (i : Fin 6) (m : ℕ) (s v w x y : ℝ) :
    ∑ e ∈ (source q i).support, amplitude (source q i) s v w m e *
      x^indexX m e * y^indexY m e =
      expression q i ((51+m:ℕ):ℝ) (x^5) (y^5) (x^(51+m)) (y^(51+m)) s v w := by
  let z : Fin 8 → ℝ := ![((51+m:ℕ):ℝ),x^5,y^5,x^(51+m),y^(51+m),s,v,w]
  let f := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z
  have he : f (source q i) =
      expression q i ((51+m:ℕ):ℝ) (x^5) (y^5) (x^(51+m)) (y^(51+m)) s v w := by
    rw [source,map_expression]
    simp [f,z]
  rw [← he]
  change _ = MvPolynomial.eval₂ (Int.castRingHom ℝ) z (source q i)
  rw [MvPolynomial.eval₂_eq']
  refine sum_congr rfl fun e _ => ?_
  simp [Fin.prod_univ_succ,z,amplitude,indexX,indexY,pow_add,pow_mul]
  ring

theorem border_nat (q : Fin 7) (i : Fin 6) (m : ℕ) (s v w : ℝ)
    (xs ys : List ℝ) (k l : ℕ) (h : k < 4 ∨ l < 4) :
    cell (source q i).support (amplitude (source q i) s v w m)
      (value m ∘ rateX) (value m ∘ rateY) xs ys k l = 0 := by
  have hx : value m ∘ rateX = fun e => (indexX m e:ℝ) := by
    ext e; simp [value,rateX,indexX]; ring
  have hy : value m ∘ rateY = fun e => (indexY m e:ℝ) := by
    ext e; simp [value,rateY,indexY]; ring
  rw [hx,hy]
  have hf : (X-1 : ℝ[X]) ∣ X^5-1 := by
    rw [← map_one (C : ℝ →+* ℝ[X]),dvd_iff_isRoot]
    simp [IsRoot]
  rcases h with h|h
  · apply mixed_vanish h
    intro z
    have hd := expression_divides X (C z) (51+m) q i (C s) (C v) (C w)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _)
    convert hd using 1
    apply Polynomial.funext
    intro x
    rw [← coe_evalRingHom,map_expression]
    simp only [coe_evalRingHom,eval_X,eval_C,eval_natCast,eval_pow,moment,eval_finsetSum,eval_mul]
    refine (sum_congr rfl fun e _ => ?_).trans (ordinary q i m s v w x z)
    ring
  · have he : cell (source q i).support (amplitude (source q i) s v w m)
        (fun e => (indexX m e:ℝ)) (fun e => (indexY m e:ℝ)) xs ys k l =
        cell (source q i).support (amplitude (source q i) s v w m)
        (fun e => (indexY m e:ℝ)) (fun e => (indexX m e:ℝ)) ys xs l k := by
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    rw [he]
    apply mixed_vanish h
    intro z
    have hd := expression_divides (C z) X (51+m) q i (C s) (C v) (C w)
      (dvd_mul_of_dvd_right (by rw [← mul_sub_one]; exact dvd_mul_of_dvd_right hf _) _)
    convert hd using 1
    apply Polynomial.funext
    intro y
    rw [← coe_evalRingHom,map_expression]
    simp only [coe_evalRingHom,eval_X,eval_C,eval_natCast,eval_pow,moment,eval_finsetSum,eval_mul]
    exact ordinary q i m s v w z y

def shifted (a : ℕ × ℕ) := (a.1:ℝ[X])*X+(a.2:ℝ[X])

theorem boundary_cell (q : Fin 7) (i : Fin 6) (M s v w : ℝ)
    (xs ys : List ℝ) (k l : ℕ) (h : k < 4 ∨ l < 4) :
    cell (source q i).support (amplitude (source q i) s v w M)
      (value M ∘ rateX) (value M ∘ rateY) xs ys k l = 0 := by
  let p := source q i
  let f := fun (a : ℕ × ℕ) (zs : List ℝ) (r : ℕ) =>
    ((zs.take r).map fun z => shifted a - C z).prod
  let P : ℝ[X] := ∑ e ∈ p.support, C (p.coeff e : ℝ) * (51+X)^e 0 *
    C s^e 5 * C v^e 6 * C w^e 7 * f (rateX e) xs k * f (rateY e) ys l
  have ef (z : ℝ) (a : ℕ × ℕ) (zs : List ℝ) (r : ℕ) :
      eval z (f a zs r) = pivot (value z a) zs r := by
    rw [← coe_evalRingHom]
    simp [f,shifted,pivot,value,map_list_prod,List.map_map,Function.comp_def]
  have ep (z : ℝ) : eval z P = cell p.support (amplitude p s v w z)
      (value z ∘ rateX) (value z ∘ rateY) xs ys k l := by
    simp [P,cell,amplitude,eval_finsetSum,ef]
  have he : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n,rfl⟩
    exact (ep n).trans ((border_nat q i n s v w xs ys k l h).trans eval_zero.symm)
  rw [← ep,he,eval_zero]

def interior (z : Allocation) :=
  decide (5 ≤ z.move.k ∧ 4 ≤ z.move.j ∧ 4 ≤ z.move.left ∧ 4 ≤ z.move.right)

set_option maxHeartbeats 2000000 in
theorem interior_moves (q : Fin 7) (i : Fin 6) :
    (tailMoves (moves q i)).all interior = true := by
  fin_cases q <;> fin_cases i <;> decide +kernel

theorem boundary_change (q : Fin 7) (i : Fin 6) (x : Fin 4 → ℝ)
    (k l : ℕ) (h : k < 4 ∨ l < 4) :
    ((tailMoves (moves q i)).map (change x)).sum k l = 0 := by
  have hi := List.all_eq_true.mp (interior_moves q i)
  generalize tailMoves (moves q i) = ms at *
  induction ms with
  | nil => rfl
  | cons z ms ih =>
    have hz := of_decide_eq_true (hi z (by simp) : interior z = true)
    have ht := ih fun a ha => hi a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ht,add_zero,change,Pi.sub_apply,atom]
    split_ifs <;> first | omega | ring

def InteriorResiduals (q : Fin 7) (i : Fin 6) : Prop :=
  ∀ M s v w : ℝ, 0 ≤ M → 0 ≤ s → 0 ≤ v → 0 ≤ w →
    ∀ k < (nodesX q i M).length, 4 ≤ k → ∀ l < (nodesY q i M).length, 4 ≤ l →
      ((tailMoves (moves q i)).map (change ![s,v,w,M])).sum k l ≤
      cell (source q i).support (amplitude (source q i) s v w M)
        (value M ∘ rateX) (value M ∘ rateY) (nodesX q i M) (nodesY q i M) k l

theorem residuals_of_interior {q : Fin 7} {i : Fin 6} (h : InteriorResiduals q i) :
    Residuals q i := by
  intro M s v w hM hs hv hw k hk l hl
  by_cases he : k < 4 ∨ l < 4
  · rw [boundary_change q i _ k l he,boundary_cell q i M s v w _ _ k l he]
  exact h M s v w hM hs hv hw k hk (by omega) l hl (by omega)

end
end FormalChemResearch.RefinedBMV.Newton
