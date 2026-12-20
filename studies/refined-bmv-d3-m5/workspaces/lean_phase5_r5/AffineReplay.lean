import AffineSource

namespace RefinedBMV.Phase5R5
noncomputable section
set_option maxHeartbeats 1000000

def amplitude (xs : List Knot) (M t : ℝ) (f : ℕ → List ℤ) :=
  expSum M (asColumn xs f) t

theorem amplitude_add (xs : List Knot) (M t : ℝ) (f g : ℕ → List ℤ) :
    amplitude xs M t (fun i => zipAdd (f i) (g i)) =
      amplitude xs M t f + amplitude xs M t g := by
  unfold amplitude expSum asColumn
  simp only [List.map_map, Function.comp_def, rate, polyVal_zip, add_mul]
  generalize xs.zipIdx = l
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem amplitude_adv (xs : List Knot) (M t : ℝ) (f : ℕ → List ℤ) (a b : ℤ) :
    amplitude xs M t (fun i => adv a b (f i) 0) =
      ((a:ℝ)*M + (a+b)) * amplitude xs M t f := by
  unfold amplitude expSum asColumn
  simp only [List.map_map, Function.comp_def, rate, polyVal_adv]
  generalize xs.zipIdx = l
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem surface_zero (xs : List Knot) (ys : List Slice) (M t : ℝ) :
    surface xs ys M t 0 = expSum M (project xs ys) t := by
  unfold project
  change _ = amplitude _ _ _ _
  induction ys with
  | nil =>
    simp [surface, amplitude, expSum, asColumn, Function.comp_def, polyVal]
  | cons y ys ih =>
    simp only [List.map_cons, List.foldr_cons, amplitude_add, ← ih]
    simp [surface, amplitude]

def Slice.freq (M : ℝ) (y : Slice) := (y.a:ℝ)*(M+1)+y.b

theorem surface_deriv (xs : List Knot) (y : Slice) (ys : List Slice) (M t u : ℝ) :
    HasDerivAt (surface xs (y::ys) M t)
      (surface xs (ys.map (Slice.advance y)) M t u +
        Slice.freq M y * surface xs (y::ys) M t u) u := by
  have hd (z : Slice) : HasDerivAt
      (fun v => amplitude xs M t z.coeff * Real.exp (Slice.freq M z*v))
      (amplitude xs M t z.coeff * (Real.exp (Slice.freq M z*u) * (Slice.freq M z * 1))) u :=
    (((hasDerivAt_id' u).const_mul _).exp).const_mul _
  have aux (zs : List Slice) : HasDerivAt (surface xs zs M t)
      (surface xs (zs.map (Slice.advance y)) M t u + Slice.freq M y * surface xs zs M t u) u := by
    induction zs with
    | nil =>
      simp only [List.map_nil, surface, List.sum_nil, mul_zero, add_zero]
      exact hasDerivAt_const u (0 : ℝ)
    | cons z zs ih =>
      apply ((hd z).add ih).congr_deriv
      have he : expSum M (asColumn xs (Slice.advance y z).coeff) t =
          (Slice.freq M z - Slice.freq M y) * amplitude xs M t z.coeff := by
        change amplitude xs M t (fun i => adv (z.a-y.a) (z.b-y.b) (z.coeff i) 0) = _
        rw [amplitude_adv, Slice.freq, Slice.freq]; push_cast; ring
      simp only [surface, List.map_cons, List.sum_cons, he]
      simp only [amplitude, Slice.freq, Slice.advance]
      ring
  apply ((hd y).add (aux ys)).congr_deriv
  simp only [surface, List.map_cons, List.sum_cons, amplitude, Slice.freq]
  ring

theorem surface_chain (xs : List Knot) (ys : List Slice) (M t : ℝ) (k : ℕ)
    (hk : ys.length ≤ k) (h : ∀ col ∈ projections xs k ys, 0 ≤ expSum M col t) :
    Chain (ys.map (Slice.freq M)) (surface xs ys M t) := by
  induction k generalizing ys with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : ys.length = 0)
    subst ys; intro u; simp [surface]
  | succ k ih =>
    cases ys with
    | nil => intro u; simp [surface]
    | cons y ys =>
      refine ⟨by rw [surface_zero]; exact h _ (by simp [projections]), _,
        surface_deriv xs y ys M t, ?_⟩
      have ht := ih (ys.map (Slice.advance y)) (by simpa using hk)
        (fun z hz => h z (by simp [projections, hz]))
      simpa only [List.map_map, show Slice.freq M ∘ Slice.advance y = Slice.freq M by rfl] using ht

def Certified (s : AffineSource) : Prop :=
  ∀ col ∈ s.columns, ∃ B K d, checkColumn B K d col = true

theorem surface_sound {s : AffineSource} (hs : Certified s)
    {M t u : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ s.value M t u := by
  refine chain_nonneg (surface_chain s.xs s.slices M t s.ys.length
    (by simp [AffineSource.slices]) ?_) hu
  intro col hc
  obtain ⟨_,_,_,h⟩ := hs col hc
  exact checkColumn_sound h hM ht

end
end RefinedBMV.Phase5R5
