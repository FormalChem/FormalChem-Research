module

public import FormalChemResearch.FancherHorowitz.Erratum
public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.Cube
open Finset Chemlib.Foundations.MatrixTree

abbrev Channel := Site × Fin 3
def graph : Graph Site Channel :=
  ⟨Prod.fst, fun (i,k) => if k = 0 then i + 1 else if k = 1 then i - 1 else chord i⟩

def cycle := (univ : Finset Site).image fun i => (i, (0 : Fin 3))
def gray (r : Site) := cycle.erase (r,0)
def binding (e : Channel) : ℝ := d (graph.tail e) (graph.head e)
def expose (e : Channel) : ℝ := if e ∈ cycle then 2 else 1

theorem channels : ∀ i j, arc i j ↔ ∃ k, graph.head (i,k) = j := by
  unfold arc
  decide +kernel

theorem loopless : ∀ e, graph.tail e ≠ graph.head e := by decide +kernel

theorem gray_tree (r : Site) : Tree graph r (gray r) := by
  have hf : Functional graph cycle := by
    intro a
    refine ⟨(a,0), ⟨mem_image_of_mem _ (mem_univ _), rfl⟩, ?_⟩
    rintro e ⟨he, ht⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    change i = a at ht
    rw [ht]
  convert delete_mark graph hf (show (r, (0 : Fin 3)) ∈ cycle from mem_image_of_mem _ (mem_univ _)) ?_ using 1
  all_goals simp [gray, graph]
  · ext e; simp
  change Drains graph r cycle
  intro C hc hr
  by_contra! hn
  obtain ⟨a, ha⟩ := hc
  have step (i : Site) : a + i ∈ C := by
    induction i using Fin.induction with
    | zero => simpa
    | succ i ih =>
      rw [show i.succ = i.castSucc + 1 from ((by decide +kernel : ∀ j : Fin 7, j.succ = j.castSucc + 1) i), ← add_assoc]
      exact hn (a + i.castSucc, 0) (mem_image_of_mem _ (mem_univ _)) ih
  have h := step (r - a)
  exact hr (by simpa using h)

theorem gray_weight (r : Site) : massOf expose (gray r) = 128 := by
  have h : (gray r).card = 7 := by revert r; decide +kernel
  unfold massOf
  rw [prod_congr (f := expose) (s₂ := gray r) (g := fun _ => (2 : ℝ)) rfl
    (fun _ he => ite_eq_left (mem_of_mem_erase he)), prod_const, h]
  norm_num

theorem other_channels {r : Site} {T : Finset Channel} (ht : Tree graph r T)
    (hn : T ≠ gray r) : ∃ e ∈ T, e ∉ cycle := by
  by_contra! h
  have sub : T ⊆ gray r := by
    intro e he
    apply mem_erase.mpr
    refine ⟨?_, h e he⟩
    rintro rfl
    exact (tree_rows graph loopless ht r).1 _ he rfl rfl
  exact hn (Subset.antisymm sub ((gray_tree r).2 T sub ht.1))

theorem gray_dominant : Dominant graph gray := by
  let L (e : Channel) : ℝ := if e ∈ cycle then 0 else -1
  refine ⟨gray_tree, L, fun r T ht hn => ?_⟩
  obtain ⟨e, he, hh⟩ := other_channels ht hn
  have hz : cost L (gray r) = 0 := sum_eq_zero fun _ hx => ite_eq_left (mem_of_mem_erase hx)
  rw [hz]
  exact sum_neg' (fun i _ => by unfold L; split <;> norm_num)
    ⟨e, he, by simp [L, hh]⟩

theorem gray_margin {r : Site} {T : Finset Channel} (ht : Tree graph r T)
    (hn : T ≠ gray r) : massOf expose T ≤ 64 := by
  obtain ⟨e, he, hh⟩ := other_channels ht hn
  have hc : T.card = 7 := by
    have h := row_cost graph loopless ht (fun _ => 1)
    norm_num [cost, Site] at h
    exact_mod_cast h
  unfold massOf
  rw [← prod_erase_mul _ _ he, show expose e = 1 from ite_eq_right hh, mul_one]
  calc
    _ ≤ ∏ _i ∈ T.erase e, (2 : ℝ) := by
      apply prod_le_prod₀
      · intro i _
        unfold expose
        split <;> norm_num
      intro i _
      unfold expose
      split <;> norm_num
    _ = 64 := by rw [prod_const, card_erase_of_mem he, hc]; norm_num

theorem gray_counts : factors gray binding 0 = 3 ∧ factors gray binding 3 = 4 := by
  have h (r : Site) : factors gray binding r =
      (∑ i, d i (i+1)) - d r (r+1) := by
    unfold factors cost gray
    unfold cycle
    rw [sum_erase_eq_sub (mem_image_of_mem (fun i : Site => (i, (0 : Fin 3))) (mem_univ r))]
    rw [sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
    rfl
  rw [h, h]
  simp only [Fin.sum_univ_succ]
  norm_num [Fin.sum_univ_succ, d, level]

theorem gray_covariance :
    observable (mass 0) Q (center (mass 0) (factors gray binding)) = 1/4 := by
  change ∑ i, mass 0 i * Q i * (factors gray binding i -
    ∑ j, mass 0 j * factors gray binding j) = _
  norm_num [Fin.sum_univ_succ, mass, Q, level, gray_counts.1, gray_counts.2]

end FormalChemResearch.FancherHorowitz.Cube
