module

public import FormalChemResearch.PerdewSunFx.ProfilePaths

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition
set_option maxHeartbeats 1600000

private theorem parent_step {p n : ℕ} {b c : Cell} (hp : 0 < p) (axis high : Bool)
    (h : follow n (pushPath axis high p) b = some c) :
    ∃ m, (b.child axis high).asBox = half b.asBox axis high ∧
      follow m p (b.child axis high) = some c := by
  cases n with
  | zero => contradiction
  | succ n =>
    have hh : pushPath axis high p ≠ 1 := by unfold pushPath; omega
    have ha : decide (pushPath axis high p%4 ≥ 2) = axis := by
      cases axis <;> cases high <;> simp [pushPath]; omega
    have hd : pushPath axis high p/4 = p := by
      cases axis <;> cases high <;> simp [pushPath] <;> omega
    have he : (pushPath axis high p%2 == 1) = high := by
      cases axis <;> cases high <;> simp [pushPath] <;> omega
    simp only [follow,hh,↓reduceIte,ha,hd,he] at h
    split at h
    · rename_i hc
      exact ⟨n,cell_half _ _ _ hc,h⟩
    · contradiction

theorem reached_path {t : Tree} {b d : Box} {k : ℕ} (h : Reached t b k d) (hk : k = 3) :
    ∃ p ∈ paths t, 0 < p ∧ ∀ (n : ℕ) (start finish : Cell),
      start.asBox = b → follow n p start = some finish → finish.asBox = d := by
  induction h with
  | stop k b =>
    subst k
    refine ⟨1,by simp [paths],by decide,?_⟩
    intro n s f he hf
    cases n with
    | zero => contradiction
    | succ n =>
      simp [follow] at hf
      exact hf ▸ he
  | @left axis l r b d k _ ih =>
    obtain ⟨p,hp,h₀,ih⟩ := ih hk
    refine ⟨pushPath axis false p,List.mem_append_left _ (List.mem_map_of_mem hp),
      by unfold pushPath; omega,?_⟩
    intro n s f he hf
    obtain ⟨m,hs,hm⟩ := parent_step h₀ axis false hf
    exact ih m _ f (hs.trans (by rw [he])) hm
  | @right axis l r b d k _ ih =>
    obtain ⟨p,hp,h₀,ih⟩ := ih hk
    refine ⟨pushPath axis true p,List.mem_append_right _ (List.mem_map_of_mem hp),
      by unfold pushPath; omega,?_⟩
    intro n s f he hf
    obtain ⟨m,hs,hm⟩ := parent_step h₀ axis true hf
    exact ih m _ f (hs.trans (by rw [he])) hm

private theorem lookup_leaf {i j : ℕ} {inv : Bool} {t : Tree} {p : ℕ}
    (hi : i < 24) (hj : j < 25) (ht : parse (codeAt i j inv) = some t)
    (hp : p ∈ paths t) :
    ∃ a ∈ addresses, address a / 50 % 24 = i ∧ address a % 25 = j ∧
      inverse a = inv ∧ address a / 1200 = p := by
  let n := 50*i+(j+if inv then 25 else 0)
  have hn : n < 1200 := by unfold n; split <;> omega
  have e : treeAt n = some t := by
    rw [treeAt,show n/50%24 = i by unfold n; split <;> omega,
      show n%50 = j + if inv then 25 else 0 by unfold n; split <;> omega]
    exact ht
  have hm : 1200*p+n ∈ markers := by
    refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,?_⟩
    rw [e]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨a,ha,he⟩ := address_complete hm
  refine ⟨a,ha,?_⟩
  unfold inverse
  unfold n at he
  cases inv <;> simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
    decide_eq_false_iff_not] at he ⊢ <;> omega

/-- Every decoded profile leaf receives a pair of polynomial lower bounds
throughout the part of the box used by the interior comparison. -/
theorem all_profile_domains {inv : Bool} {b : Box} (h : Leaf inv 3 b) :
    ∃ a ∈ addresses, ∃ p q, candidates[first a]? = some p ∧ candidates[second a]? = some q ∧
      ∀ r u : ℝ, inside b r u → r ∈ Set.Ico 0 1 → 0 < u →
        let w := if inv then u⁻¹ else u
        (1+r)/w ≤ Reciprocal.node lastKnot → Credit r w (coveredValue r w p q) := by
  obtain ⟨i,j,x,y,t,hx,hy,ht,hb⟩ := h
  obtain ⟨n,hn,_,hf⟩ := reached_path hb rfl
  have hi := List.getElem?_eq_some_iff.mp hx
  have hj := List.getElem?_eq_some_iff.mp hy
  obtain ⟨a,ha,ei,ej,ev,ep⟩ := lookup_leaf (hi.choose.trans_le chart_grid.1.le)
    (hj.choose.trans_le chart_grid.2.1.le) ht hn
  obtain ⟨c,p,q,hc,_,hp,hq,hg⟩ := profile_domains ha
  have h₀ : (origin a).asBox = root x y := by
    simp only [origin,ei,ej,hx,hy]
    rfl
  rw [atProfile,ep] at hc
  rw [hf _ _ _ h₀ hc,ev] at hg
  exact ⟨a,ha,p,q,hp,hq,hg⟩

end FormalChemResearch.PerdewSunFx.D128
