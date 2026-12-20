import BinaryEdgeStrict
import SweepCorrectness

namespace RefinedBMV.Phase5R5
open Set
noncomputable section

def rate (M : ℝ) (x : Cell) := (x.a : ℝ) * (M+1) + x.b

def expSum (M : ℝ) (xs : List Cell) (t : ℝ) : ℝ :=
  (xs.map fun x => polyVal M x.c * Real.exp (rate M x * t)).sum

theorem polyVal_zip (M : ℝ) (a b : List ℤ) :
    polyVal M (zipAdd a b) = polyVal M a + polyVal M b := by
  induction a generalizing b with
  | nil => simp [zipAdd, polyVal]
  | cons c cs ih =>
    cases b with
    | nil => simp [zipAdd, polyVal]
    | cons d ds =>
      change ((c+d : ℤ) : ℝ) + M * polyVal M (zipAdd cs ds) =
        (c + M * polyVal M cs) + (d + M * polyVal M ds)
      rw [ih]; push_cast; ring

theorem expSum_zero (M : ℝ) (xs : List Cell) :
    expSum M xs 0 = polyVal M (zsum xs) := by
  have aux (ys : List Cell) (cs : List ℤ) :
      polyVal M (ys.foldl (fun z y => zipAdd z y.c) cs) = polyVal M cs + expSum M ys 0 := by
    induction ys generalizing cs with
    | nil => simp [expSum]
    | cons y ys ih =>
      rw [List.foldl_cons, ih, polyVal_zip]
      simp [expSum, add_assoc]
  cases xs with
  | nil => simp [expSum, zsum, polyVal]
  | cons x xs => rw [zsum, aux]; simp [expSum]

theorem expSum_deriv (M : ℝ) (x : Cell) (xs : List Cell) (t : ℝ) :
    HasDerivAt (expSum M (x::xs))
      (expSum M (xs.map (step x)) t + rate M x * expSum M (x::xs) t) t := by
  have hd (y : Cell) : HasDerivAt (fun u => polyVal M y.c * Real.exp (rate M y*u))
      (polyVal M y.c * (Real.exp (rate M y*t) * (rate M y * 1))) t :=
    (((hasDerivAt_id' t).const_mul _).exp).const_mul _
  have aux (ys : List Cell) : HasDerivAt (expSum M ys)
      (expSum M (ys.map (step x)) t + rate M x * expSum M ys t) t := by
    induction ys with
    | nil => simp only [List.map_nil, expSum, List.sum_nil, mul_zero, add_zero]; exact hasDerivAt_const t (0 : ℝ)
    | cons y ys ih =>
      apply ((hd y).add ih).congr_deriv
      simp only [expSum, List.map_cons, List.sum_cons, step, polyVal_adv, rate]
      push_cast
      ring
  apply ((hd x).add (aux xs)).congr_deriv
  simp only [expSum, List.map_cons, List.sum_cons]
  ring

theorem expSum_chain (M : ℝ) (xs : List Cell) (k : ℕ) (hk : xs.length ≤ k)
    (hs : ∀ z ∈ trace k xs, 0 ≤ polyVal M z) :
    Chain (xs.map (rate M)) (expSum M xs) := by
  induction k generalizing xs with
  | zero => have := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
            subst xs; intro t; simp [expSum]
  | succ k ih =>
    cases xs with
    | nil => intro t; simp [expSum]
    | cons x xs =>
      refine ⟨by rw [expSum_zero]; exact hs _ (by simp [trace]), _,
        expSum_deriv M x xs, ?_⟩
      have h := ih (xs.map (step x)) (by simpa using hk) (fun z hz => hs z (by simp [trace, hz]))
      simpa only [List.map_map, show rate M ∘ step x = rate M by rfl] using h

theorem expSum_strict {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    {k i c : ℕ} {xs : List Cell} (hk : xs.length ≤ k) (hs : sweep k xs = true)
    (hc : 0 < c) (hi : ((trace k xs)[i]?).bind List.head? = some (c : ℤ)) :
    0 < expSum M xs t := by
  induction k generalizing xs i t with
  | zero => simp [trace] at hi
  | succ k ih =>
    cases xs with
    | nil => simp [trace] at hi
    | cons x xs =>
      have hh := expSum_chain M (x::xs) (k+1) hk (fun z hz => row_sign hs _ hz _ hM)
      cases i with
      | zero =>
        apply chain_strict hh _ ht
        rw [expSum_zero]
        have hn := sweep_sound hs (zsum (x::xs)) (by simp [trace])
        simp only [trace, List.getElem?_cons_zero, Option.bind_some] at hi
        cases he : zsum (x::xs) with
        | nil => simp [he] at hi
        | cons a as =>
          simp [he] at hi
          rw [he] at hn
          have ha : 0 < (a : ℝ) := by rw [hi]; positivity
          exact add_pos_of_pos_of_nonneg ha (mul_nonneg hM
            (polyVal_nonneg hM (fun u hu => hn u (List.mem_cons_of_mem _ hu))))
      | succ i =>
        have htail : sweep k (xs.map (step x)) = true := by
          simp only [sweep, trace, List.all_cons, Bool.and_eq_true] at hs
          exact hs.2
        rw [trace, List.getElem?_cons_succ] at hi
        let F := fun u => Real.exp (-(rate M x)*u) * expSum M (x::xs) u
        have hf (u : ℝ) : HasDerivAt F
            (Real.exp (-(rate M x)*u) * expSum M (xs.map (step x)) u) u := by
          apply ((((hasDerivAt_id' u).const_mul (-(rate M x))).exp).mul
            (expSum_deriv M x xs u)).congr_deriv
          ring
        have hmono : StrictMonoOn F (Ici 0) :=
          strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
            (fun u _ => (hf u).continuousAt.continuousWithinAt)
            (fun u _ => (hf u).hasDerivWithinAt)
            (fun u hu => mul_pos (Real.exp_pos _)
              (ih (by simpa [interior_Ici] using hu) (by simpa using hk) htail hi))
        have h0 : 0 ≤ F 0 := by simpa [F] using chain_nonneg hh (le_refl 0)
        exact pos_of_mul_pos_right ((h0.trans_lt (hmono (mem_Ici.mpr le_rfl)
          (mem_Ici.mpr ht.le) ht)) : 0 < Real.exp _ * _) (Real.exp_pos _).le

end
end RefinedBMV.Phase5R5
