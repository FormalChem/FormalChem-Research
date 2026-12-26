module

public import FormalChemResearch.Morse8GlobalMin.Full.Dual
public import FormalChemResearch.Morse8GlobalMin.Full.Rigidity
public import FormalChemResearch.Morse8GlobalMin.Full.Tree
public import FormalChemResearch.Morse8GlobalMin.Full.Census
public import FormalChemResearch.Morse8GlobalMin.Full.Witness

@[expose] public section


/-! The remaining archive obligations are on stationary configurations only.
In particular, the witness provides the cap but is not the exact reference Y. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
open scoped Matrix.Norms.Frobenius Matrix

noncomputable def weak (X : Shape) := weakPairs (morsePair 3) X (3/10)

theorem weak_budget (X : Shape) (hf : CollisionFree X) (hu : E X ≤ target) :
    (weak X).card ≤ 8 := by
  by_contra! hn
  have h := weak_edge_count_le (morsePair 3) X (3/10) target
    (fun r _ => morsePair_ge_neg_one _ r) hf (by norm_num) 9 hn hu
  norm_num [target] at h

private theorem pair_lt (a b : ℚ) (hr : |3*(1-a)| ≤ 8)
    (hv : (pairRange 10 a a).2 < b) : morsePair 3 a < (b:ℝ) :=
  lt_of_le_of_lt (pairRange_sound 10 a a hr hr _ ⟨le_rfl,le_rfl⟩).2
    ((Rat.cast_lt (K := ℝ)).mpr hv)

theorem initial_separation (X : Shape) (hf : CollisionFree X) (hu : E X ≤ target)
    (h₇ : ∀ i, (-4388240251:ℝ)/250000000 ≤ retainedEnergy (morsePair 3) X {i})
    (i j : Fin 8) (hne : i ≠ j) : (1367:ℝ)/2000 < morseDistance X i j := by
  have h := morse_sublevel_star_budget_rmin 3 X (target:ℝ) _ hu i j hne (h₇ i)
  let a : ℚ := 1367/2000
  have hq : (6 + target + 4388240251/250000000 : ℚ) < (pairRange 10 a a).1 := by decide +kernel
  have hv := ((Rat.cast_lt (K := ℝ)).mpr hq).trans_le
    (pairRange_sound 10 a a (by decide +kernel) (by decide +kernel) _ ⟨le_rfl,le_rfl⟩).1
  push_cast at hv
  by_contra! hr
  have hm := (morsePair_strictAntiOn (by norm_num : (0:ℝ) < 3)).antitoneOn
    (show morseDistance X i j ∈ Set.Ioc (0:ℝ) 1 from
      ⟨Real.sqrt_pos_of_pos (hf i j hne),hr.trans (by norm_num)⟩)
    (show (a:ℝ) ∈ Set.Ioc (0:ℝ) 1 by norm_num [a]) (by simpa [a] using hr)
  norm_num at h
  exact (not_lt_of_ge (hm.trans (h.trans (le_of_eq (by ring))))) hv

theorem long_weak (r : ℝ) (hr : (3987:ℝ)/5000 ≤ r) (hw : -(3/10:ℝ) ≤ morsePair 3 r) :
    (weakRadius:ℝ) ≤ r := by
  have hlo := pair_lt (3987/5000) (-(3/10)) (by decide +kernel) (by decide +kernel)
  have hhi := pair_lt weakRadius (-(3/10)) (by decide +kernel) (by decide +kernel)
  push_cast at hlo hhi
  by_contra! hr'
  rcases le_total r 1 with h | h
  · have hle := (morsePair_strictAntiOn (by norm_num : (0:ℝ) < 3)).antitoneOn
      (show (3987:ℝ)/5000 ∈ Set.Ioc (0:ℝ) 1 by norm_num) ⟨by linarith,h⟩ hr
    exact (not_lt_of_ge hw) (hle.trans_lt hlo)
  · have hle := (morsePair_strictMonoOn (by norm_num : (0:ℝ) < 3)).monotoneOn
      h (h.trans hr'.le) hr'.le
    exact (not_lt_of_ge hw) (hle.trans_lt hhi)

def Separated (X : Shape) : Prop :=
  ∀ i j, i ≠ j → (3987:ℝ)/5000 ≤ morseDistance X i j

theorem shell_of_outer (X : Shape) (hs : Separated X) (O : Finset Pair)
    (ho : O ⊆ unorderedPairs 8 \ weak X)
    (hr : ∀ p ∈ O, ((3/2:ℚ):ℝ) ≤ morseDistance X p.1 p.2) :
    Shell X (weak X).card O.card := by
  refine ⟨weak X,O,Finset.filter_subset _ _,ho,rfl,rfl,?_,hr⟩
  intro p hp
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hp
  exact long_weak _ (hs _ _ (ne_of_lt (Finset.mem_filter.mp h).2)) hv

/-- Each alternative retains the physical hypotheses of its own verifier. -/
def Excluded (X : Shape) : Prop :=
  (∃ b t, inside b X ∧ TreeOK t b = true) ∨
  (∃ (t : Projected) (C : Cells), t.check = true ∧ t.support C 0 ∧ C.domain 0 X) ∨
  (∃ (w : ℕ) (c : Scalar), c.check w = true ∧ Shell X w c.count) ∨
  (∃ cs z, Feasible cs z ∧ -2204290079 * (2:ℤ)^140 < dualValue cs * 100000000 ∧
    primal cs z / 2^140 ≤ E X)

set_option maxRecDepth 8192 in
theorem excluded_sound (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    (h : Excluded X) : (target:ℝ) < E X := by
  rcases h with ⟨b,t,hx,hc⟩ | ⟨t,C,hc,h,hx⟩ | ⟨w,c,hc,hd⟩ | ⟨cs,z,hf,hv,ho⟩
  · exact tree_sound t b hc X hx
  · exact projected_sound t hc C 0 h X hx
  · exact lt_of_lt_of_le (scalar_sound w c hc X hf hs hd).1 (scalar_sound w c hc X hf hs hd).2

  · have hbound := (relaxation_sound cs hv z hf).trans_le ho
    simpa [target] using hbound

def Localized (X Y : Points 3 8) (D : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 8), distanceError (relabel σ X) Y ≤ D

def Replay (catalogue : ℕ → Layer) (Y : Points 3 8) (D : ℝ) : Prop :=
  ∀ (X : Shape), CollisionFree X → Stationary E X → E X ≤ target → Separated X →
    ∀ (p : Equiv.Perm (Fin 8)) (row : ℕ × ℕ), row ∈ catalogue (weak X).card →
      (weak X).image (rename p) = graph row.1 →
      Excluded X ∨ (row.1 = 390 ∧ Localized X Y D)

theorem move_reference (catalogue : ℕ → Layer) (B Y : Points 3 8) (c : Limits)
    (hc : c.ok = true) (he : distanceError B Y ≤ c.error)
    (h : Replay catalogue B c.distance) : Replay catalogue Y (2*(c.epsilon:ℝ)^2) := by
  intro X hf hs hu hsep p row hr hg
  rcases h X hf hs hu hsep p row hr hg with ex | ⟨hrow,σ,hσ⟩
  · exact Or.inl ex
  · exact Or.inr ⟨hrow,σ,transfer c hc _ B _ hσ he⟩

theorem unique_of_replay {m K : ℕ} {basis : Fin m → Points 3 8}
    {Y : Points 3 8} {D R lam : ℝ}
    (cap : ∃ X, CollisionFree X ∧ E X < (target:ℝ))
    (catalogue : ℕ → Layer) (cover : ∀ n, n ≤ 8 → Covered n (catalogue n))
    (separation : ∀ X, CollisionFree X → Stationary E X → E X ≤ target → Separated X)
    (replay : Replay catalogue Y (2*D^2))
    (hY : CollisionFree Y) (hstat : Stationary E Y) (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis)
    (hc : GeneralRigidityUniqueness.centered Y) (hg : gramLower lam (Yᵀ * Y))
    (hD : 0 ≤ D) (hgap : D < lam) (hR : 0 ≤ R)
    (hrad : D^2 ≤ 2*R^2*(lam-D)) :
    GlobalMinimizer E Y ∧ ∀ X, GlobalMinimizer E X ↔ congruent X Y := by
  obtain ⟨W,hW,hw⟩ := cap
  have same (X : Points 3 8) (hx : GlobalMinimizer E X) : congruent X Y := by
    have hu := (hx.2 W hW).trans hw.le
    have hs := global_minimizer_stationary hx (differentiable _ hx.1)
    obtain ⟨p,row,hr,he⟩ := cover _ (weak_budget X hx.1 hu) (weak X)
      (Finset.filter_subset _ _) rfl
    obtain ⟨_,σ,hσ⟩ := (replay X hx.1 hs hu (separation X hx.1 hs hu) p row hr he).resolve_left
      (fun h => (not_lt_of_ge hu) (excluded_sound X hx.1 hs h))
    obtain ⟨Z,hz,hsl,hn⟩ := procrustes_glue_of_distance_bound X Y σ hc hg hσ hD hgap hR hrad
    have heq : Z = Y := by
      by_contra hne
      have hp : 0 < frobNorm (Z-Y) := by
        have hnorm : frobNorm (Z-Y) = ‖Z-Y‖ := by
          rw [frobNorm,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
          simp [frobSq, Real.norm_eq_abs, sq_abs]
        rw [hnorm]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hstrict := sliced_hessian_strict_minimum hK cert hstat hsl hp hn
      rw [add_comm Y,sub_add_cancel,← invariant X Z hz] at hstrict
      exact (not_lt_of_ge (hx.2 Y hY)) hstrict
    exact heq ▸ hz
  obtain ⟨X,hx⟩ := attained
  have hy := (congruent_globalMinimizer invariant (same X hx)).mp hx
  exact ⟨hy,fun Z => ⟨same Z,fun hz => (congruent_globalMinimizer invariant hz).mpr hy⟩⟩

end Morse8
