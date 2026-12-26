module

public import FormalChemResearch.PerdewSunFx.Sub120.Endpoints

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

variable {α : Type} [DecidableEq α]

@[expose] def collect (p : α × ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => [p]
  | q :: qs =>
    if p.1 = q.1 then (p.1,p.2+q.2) :: qs else p :: q :: qs

/-- A bounded radix partition keeps the order proof independent of the key encoding. -/
@[expose] def distribute (code : α → ℕ) : ℕ → List (α × ℤ) → List (α × ℤ)
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
    let bit := fun p : α × ℤ => code p.1 / 2^n % 2 == 0
    distribute code n (xs.filter bit) ++ distribute code n (xs.filter (fun x => !bit x))

omit [DecidableEq α] in
theorem distribute_perm (code : α → ℕ) (n : ℕ) (xs : List (α × ℤ)) :
    (distribute code n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [distribute]
    split
    · rename_i h
      simp at h
      subst xs
      exact List.Perm.refl _
    · exact ((ih _).append (ih _)).trans (List.filter_append_perm _ xs)

@[expose] def combine (code : α → ℕ) (n : ℕ) (xs : List (α × ℤ)) :=
  let ordered := distribute code n xs
  (ordered.foldr collect []).filter (fun p => p.2 != 0)

@[expose] noncomputable def total (f : α → ℝ) (xs : List (α × ℤ)) :=
  (xs.map fun p => p.2 * f p.1).sum

theorem total_combine (f : α → ℝ) (code : α → ℕ) (n : ℕ) (xs : List (α × ℤ)) :
    total f (combine code n xs) = total f xs := by
  have e (ys : List (α × ℤ)) :
      total f (ys.filter (fun p => p.2 != 0)) = total f ys := by
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      unfold total at *
      by_cases hp : p.2 = 0 <;> simp [hp,ih]
  have g (p : α × ℤ) (ys : List (α × ℤ)) :
      total f (collect p ys) = p.2 * f p.1 + total f ys := by
    cases ys with
    | nil => simp [total,collect]
    | cons q qs =>
      by_cases h : p.1 = q.1 <;> simp [total,collect,h,add_mul,add_assoc]
  have h (ys : List (α × ℤ)) : total f (ys.foldr collect []) = total f ys := by
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldr_cons,g,ih]
      simp [total]
  rw [combine,e,h]
  exact ((distribute_perm code n xs).map _).sum_eq

end FormalChemResearch.PerdewSunFx.Sub120
