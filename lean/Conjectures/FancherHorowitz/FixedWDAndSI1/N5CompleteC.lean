import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Assembly
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Counting
import Conjectures.FancherHorowitz.N4Complete

/-! Fixed-data Fancher–Horowitz conjecture C through five vertices.

The spanning reduction is applied to the original rates and data. Its
positive support may be relabelled, and the catalogue covers that support
by a closed-cut and lexicographic search. On the surviving charts, exact
homogeneous mixtures rule out simultaneous strict losses. -/

open Relation
namespace FancherHorowitz.FixedWDAndSI1

theorem conjectureC_all_n5_stronglyConnected
    (G : Fin 5 → Fin 5 → Prop) [DecidableRel G]
    (hloop : ∀ a, ¬ G a a) (hconn : ∀ a b, ReflTransGen G a b)
    (W : Fin 5 → Fin 5 → ℝ) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin 5 × Fin 5 → ℝ) : ConjectureC G W d := by
  refine conjectureC_of_sparse_strong_cases (by decide) hconn hloop d ?_ W hW
  intro p hp hn hc hm hi
  have hl (a) : ¬ 0 < p a a := fun h => h.ne' (hp.support a a (hloop a))
  have hq : Circulation (fun i j => 0 < p i j) p :=
    ⟨hp.nonneg,fun i j h => le_antisymm (le_of_not_gt h) (hp.nonneg i j),hp.balance⟩
  exact N5.sparse_case _ hl hc hn hm p hq (fun _ _ h => h) hi d

theorem conjectureC_all_le5_stronglyConnected {N : ℕ} (hN : N ≤ 5)
    (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hloop : ∀ a, ¬ G a a) (hconn : ∀ a b, ReflTransGen G a b)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin N × Fin N → ℝ) : ConjectureC G W d := by
  rcases eq_or_lt_of_le hN with rfl | lt
  · exact conjectureC_all_n5_stronglyConnected G hloop hconn W hW d
  obtain ⟨θ,hθ,hm⟩ := ((sharp_dimension_threshold_AB N).1.mp (by omega)
    G hloop hconn W hW).2
  exact ⟨θ,hθ,hm d⟩

theorem globalAdjointBound_all_n5_stronglyConnected
    (G : Fin 5 → Fin 5 → Prop) [DecidableRel G]
    (hloop : ∀ a, ¬ G a a) (hconn : ∀ a b, ReflTransGen G a b)
    (v : Fin 5 → ℝ) (d : Fin 5 × Fin 5 → ℝ) : GlobalAdjointBound G v d :=
  fun W hW => (conjectureC_iff_forall_adjObs_bound G W hconn hW d).mp
    (conjectureC_all_n5_stronglyConnected G hloop hconn W hW d) v

theorem eq8_all_n5_stronglyConnected
    (G : Fin 5 → Fin 5 → Prop) [DecidableRel G]
    (hloop : ∀ a, ¬ G a a) (hconn : ∀ a b, ReflTransGen G a b)
    (W : Fin 5 → Fin 5 → ℝ) (hW : ∀ a b, G a b → 0 < W a b)
    (d : Fin 5 × Fin 5 → ℝ) (Q : Fin 5 → ℝ) :
    ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
      (∑ j, steadyState G W j * Q j * logResponse G W d j) ≤
        covariance (steadyState G W) Q (G_factor d α) :=
  (conjectureC_iff_forall_eq8 G W hconn hW d).mp
    (conjectureC_all_n5_stronglyConnected G hloop hconn W hW d) Q

end FancherHorowitz.FixedWDAndSI1
