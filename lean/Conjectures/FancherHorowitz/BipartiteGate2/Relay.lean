import Conjectures.FancherHorowitz.BipartiteGate2.Completion

/-! An arc entering a vertex with a unique predecessor can be deleted
when changing the root to its tail. With a unique successor as well,
the resulting two-step cost vanishes for every dominant family. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {a b c : Fin N}

theorem change_root (T : RootedTree G c) (hne : a ≠ c) (he : G c b)
    (hit : ∃ k, (T.parent^[k]) b = a) :
    ∃ U : RootedTree G a, (∀ d, cutTreeScore U d + d (a,T.parent a) =
      cutTreeScore T d + d (c,b)) ∧ U.parent c = b := by
  let p := update (update T.parent c b) a a
  have ha : p a = a := update_self _ _ _
  have hc : p c = b := by simp [p,hne.symm]
  have other (x) (hx : x ≠ a) (hy : x ≠ c) : p x = T.parent x := by
    simp [p,hx,hy]
  have along (k y) (h : (T.parent^[k]) y = a) : ∃ j, (p^[j]) y = a := by
    induction k generalizing y with
    | zero => exact ⟨0,h⟩
    | succ k ih =>
      by_cases hya : y = a
      · exact ⟨0,hya⟩
      have hyc : y ≠ c := by
        rintro rfl
        exact hne (h.symm.trans (iterate_fixed T.root_fixed _))
      obtain ⟨j,hj⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using h)
      exact ⟨j+1,by rw [iterate_succ_apply,other _ hya hyc,hj]⟩
  obtain ⟨j,hj⟩ := along _ _ hit.choose_spec
  have fromC : ∃ m, (p^[m]) c = a := ⟨j+1,by rw [iterate_succ_apply,hc,hj]⟩
  have reach (k y) (h : (T.parent^[k]) y = c) : ∃ j, (p^[j]) y = a := by
    induction k generalizing y with
    | zero => exact (show y = c from h).symm ▸ fromC
    | succ k ih =>
      by_cases hya : y = a
      · exact ⟨0,hya⟩
      by_cases hyc : y = c
      · rw [hyc]; exact fromC
      obtain ⟨i,hi⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using h)
      exact ⟨i+1,by rw [iterate_succ_apply,other _ hya hyc,hi]⟩
  have valid (x) (hx : x ≠ a) : G x (p x) := by
    by_cases hy : x = c
    · rwa [hy,hc]
    rw [other _ hx hy]
    exact T.valid_edge x hy
  let U : RootedTree G a := ⟨p,ha,valid,fun x =>
    iterate_eq_fixed_of_exists ha (reach N x (T.reaches_root x))⟩
  refine ⟨U,fun d => ?_,hc⟩
  have hsum : ∑ x, d (x,if x = a then T.parent a else p x) =
      ∑ x, d (x,if x = c then b else T.parent x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = a
    · simp [hx,hne]
    by_cases hy : x = c
    · simp [hy,hne.symm,hc]
    simp [hx,hy,other _ hx hy]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun x => d (x,if x = c then b else T.parent x))
      (Finset.mem_univ c)] at hsum
  have part (r y : Fin N) (f : Fin N → Fin N) :
      (∑ x ∈ Finset.univ.erase r, d (x, if x = r then y else f x)) =
        ∑ x ∈ Finset.univ.erase r, d (x, f x) :=
    Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
  simpa only [part,ite_true,cutTreeScore,U] using hsum

theorem change_root_unique_in (T : RootedTree G c) (hne : a ≠ c)
    (hb : b ≠ c) (he : G c b) (hi : ∀ i, G i c → i = a) :
    ∃ U : RootedTree G a, ∀ d, cutTreeScore U d + d (a,c) = cutTreeScore T d + d (c,b) := by
  have hit (k y) (h : (T.parent^[k]) y = c) (hy : y ≠ c) :
      T.parent a = c ∧ ∃ j, (T.parent^[j]) y = a := by
    induction k generalizing y with
    | zero => exact (hy h).elim
    | succ k ih =>
      by_cases heq : T.parent y = c
      · have hya := hi y (heq ▸ T.valid_edge y hy)
        exact ⟨hya ▸ heq,0,hya⟩
      obtain ⟨ha,j,hj⟩ := ih _ (by simpa only [iterate_succ_apply] using h) heq
      exact ⟨ha,j+1,by rw [iterate_succ_apply,hj]⟩
  obtain ⟨ha,h⟩ := hit N b (T.reaches_root b) hb
  obtain ⟨U,hu,_⟩ := change_root T hne he h
  exact ⟨U,fun d => by simpa only [ha] using hu d⟩

open FixedWDAndSI1

theorem relay_eq (hac : G a c) (hcb : G c b) (hn : a ≠ c) (hb : b ≠ c)
    (hi : ∀ i, G i c → i = a) (ho : ∀ i, G c i → i = b)
    {α : TreeFamily G} (hα : IsDominant G α) (d : MatrixData N) :
    G_factor d α a + d (a,c) = G_factor d α c + d (c,b) := by
  obtain ⟨U,hu⟩ := change_root_unique_in (α c) hn hb hcb hi
  obtain ⟨V,hv,_⟩ := change_root (α a) hn.symm hac ⟨0,rfl⟩
  have he := ho _ ((α a).valid_edge c hn.symm)
  rw [he] at hv
  obtain ⟨L,hL⟩ := csf_integerDominates ((all_N_dominant_iff_csf G α).mp hα)
  let w : MatrixData N := fun e => L e.1 e.2
  have lt (r) (T : RootedTree G r) (h : T ≠ α r) :
      cutTreeScore T w < cutTreeScore (α r) w := by
    simp only [cutTreeScore,w]
    exact_mod_cast Int.lt_of_add_one_le (hL r T h)
  have eu : U = α a := by
    by_contra h
    have hle : cutTreeScore V w ≤ cutTreeScore (α c) w := by
      by_cases heq : V = α c
      · exact le_of_eq (congrArg (fun T => cutTreeScore T w) heq)
      exact (lt c V heq).le
    linarith only [lt a U h,hle,hu w,hv w]
  rw [G_factor_eq_cutTreeScore,G_factor_eq_cutTreeScore,← eu,hu d]

/-- At a right vertex with a unique incoming arc the unrestricted maximum
d-score family already satisfies every two-step inequality through it. -/
theorem unique_in_potential [DecidableRel G] (hConn : ∀ i j, ReflTransGen G i j)
    (S : Finset (Fin N)) (hG : PureBipartite G S)
    (hin : ∀ r, r ∉ S → ∃! a, G a r) (d : MatrixData N) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  obtain ⟨α,hα,opt⟩ := lexicographic_dominance (trees_of_strongly_connected hConn) d 0 0
  have ex (r) : ∃ a, r ∉ S → G a r ∧ ∀ i, G i r → i = a := by
    by_cases hr : r ∈ S
    · exact ⟨r,fun hn => (hn hr).elim⟩
    obtain ⟨a,ha,hu⟩ := hin r hr
    exact ⟨a,fun _ => ⟨ha,hu⟩⟩
  choose p hp using ex
  let ψ (r) := if r ∈ S then 0 else -(G_factor d α (p r) + d (p r,r))
  refine ⟨α,hα,ψ,fun i j he => ?_⟩
  by_cases hi : i ∈ S
  · have hj := (hG i j he).mp hi
    have hu := (hp j hj).2 i he
    simp only [ψ,cutIndicator,ite_eq_left hi,ite_eq_right hj,← hu]
    linarith
  · have hj := not_not.mp (mt (hG i j he).mpr hi)
    have hpi := (hG _ _ (hp i hi).1).mpr hi
    obtain ⟨U,hu⟩ := change_root_unique_in (α i) (show p i ≠ i from fun h => hi (h ▸ hpi))
      (fun h => hi (h ▸ hj)) he (hp i hi).2
    simp only [ψ,cutIndicator,ite_eq_left hj,ite_eq_right hi,G_factor_eq_cutTreeScore]
    linarith only [hu d,(opt (p i) U).1]

end
end FancherHorowitz.BipartiteGate2
