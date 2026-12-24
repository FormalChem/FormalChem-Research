import Conjectures.FancherHorowitz.BipartiteGate2.Transport

/-! Localization on possibly disconnected flow support. On changing the root
inside one component, all parent choices outside it agree. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : MatrixData N}

def Active (q : MatrixData N) (a b : Fin N) := 0 < q (a,b)

def Respects (q : MatrixData N) (α : TreeFamily G) : Prop :=
  ∀ r x, x ≠ r → ReflTransGen (Active q) x r → Active q x ((α r).parent x)

theorem Flow.edge (hq : Flow G q) {a b} (h : Active q a b) : G a b := by
  by_contra hn
  exact (ne_of_gt h) (hq.supported _ _ hn)

theorem Flow.back (hq : Flow G q) {a b} (h : Active q a b) :
    ReflTransGen (Active q) b a := by
  classical
  let p (x) : ℝ := if ReflTransGen (Active q) b x then 1 else 0
  by_contra hn
  have ht : ∀ e ∈ Finset.univ, q e * (p e.1 - p e.2) ≤ 0 := by
    rintro ⟨i,j⟩ _
    rcases (hq.nonneg (i,j)).eq_or_lt with hz|hp
    · simp [← hz]
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    apply sub_nonpos.mpr
    by_cases hi : ReflTransGen (Active q) b i
    · simp [p,hi,hi.tail (show Active q i j from hp)]
    · simp [p,hi]
      split <;> norm_num
  have he := (Finset.sum_eq_zero_iff_of_nonpos ht).mp (hq.telescopes p) (a,b) (Finset.mem_univ _)
  have hb : ReflTransGen (Active q) b b := .refl
  simp [p,hn,hb,ne_of_gt (show 0 < q (a,b) from h)] at he

private theorem extend_outside {P : Fin N → Prop} {r s : Fin N} {R : Fin N → Fin N → Prop}
    (T : RootedTree G s) (hs : P s)
    (hin : ∀ x, P x → ReflTransGen R x r)
    (hout : ∀ x, ¬P x → R x (T.parent x)) (x : Fin N) : ReflTransGen R x r := by
  suffices ∀ k y, (T.parent^[k]) y = s → ReflTransGen R y r from this N x (T.reaches_root x)
  intro k
  induction k with
  | zero =>
    intro y hy
    exact hin y ((show y = s from hy).symm ▸ hs)
  | succ k ih =>
    intro y hy
    by_cases h : P y
    · exact hin y h
    exact (ih (T.parent y) (by simpa only [iterate_succ_apply] using hy)).head (hout y h)

/-- Support priority does not require strong connectivity of the positive arcs. -/
theorem exists_respecting [DecidableRel G] (hConn : ∀ a b, ReflTransGen G a b)
    (hq : Flow G q) (w : MatrixData N) :
    ∃ α : TreeFamily G, IsDominant G α ∧ Respects q α ∧
      ∀ r (T : RootedTree G r), (∀ x, x ≠ r →
        (0 < q (x,(α r).parent x) ↔ 0 < q (x,T.parent x))) →
        cutTreeScore T w ≤ cutTreeScore (α r) w := by
  classical
  let A : MatrixData N := fun e => if 0 < q e then 1 else 0
  obtain ⟨α,hα,hopt⟩ := lexicographic_dominance (trees_of_strongly_connected hConn) A w 0
  refine ⟨α,hα,?_,?_⟩
  · intro r
    let P (x) := ReflTransGen (Active q) x r
    let R (x y) := G x y ∧ (P x → Active q x y) ∧ (¬P x → y = (α r).parent x)
    have hin (x) (hx : P x) : ReflTransGen R x r := by
      induction hx using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head h h' ih => exact ih.head ⟨hq.edge h,fun _ => h,fun hn => (hn (h'.head h)).elim⟩
    have hr : P r := .refl
    have ho (x) (hx : ¬P x) : R x ((α r).parent x) :=
      ⟨(α r).valid_edge x (by rintro rfl; exact hx hr),fun h => (hx h).elim,fun _ => rfl⟩
    obtain ⟨U⟩ := tree_of_reaches_root (extend_outside (α r) hr hin ho)
    let T : RootedTree G r := ⟨U.parent,U.root_fixed,fun x hx => (U.valid_edge x hx).1,U.reaches_root⟩
    have le (x) (hx : x ∈ Finset.univ.erase r) :
        A (x,(α r).parent x) ≤ A (x,T.parent x) := by
      have he := (U.valid_edge x (Finset.mem_erase.mp hx).1).2
      by_cases h : P x
      · have ht : 0 < q (x,T.parent x) := he.1 h
        simp [A,ht]
        split <;> norm_num
      · rw [show T.parent x = (α r).parent x from he.2 h]
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp
      (le_antisymm (Finset.sum_le_sum le) (hopt r T).1)
    intro x hx h
    have he := eq x (Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩)
    have ht : 0 < q (x,T.parent x) := (U.valid_edge x hx).2.1 h
    by_contra hn
    unfold Active at hn
    simp [A,ht,hn] at he
  · intro r T h
    apply (hopt r T).2.1
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [A, h x (Finset.mem_erase.mp hx).1]

theorem splice {H : Fin N → Fin N → Prop} {P : Fin N → Prop} {r s : Fin N} (T : RootedTree H r)
    (U : RootedTree G s) (hr : P r) (hs : P s)
    (ht : ∀ x, P x → x ≠ r → P (T.parent x))
    (hv : ∀ x, P x → x ≠ r → G x (T.parent x)) :
    ∃ W : RootedTree G r, (∀ x, P x → W.parent x = T.parent x) ∧
      ∀ x, ¬ P x → W.parent x = U.parent x := by
  let R (x y) := G x y ∧ (P x → y = T.parent x) ∧ (¬P x → y = U.parent x)
  have hin (x) (hx : P x) : ReflTransGen R x r := by
    suffices ∀ k y, P y → (T.parent^[k]) y = r → ReflTransGen R y r from
      this N x hx (T.reaches_root x)
    intro k
    induction k with
    | zero =>
      intro y _ hy
      rw [show y = r from hy]
    | succ k ih =>
      intro y hy he
      by_cases h : y = r
      · rw [h]
      exact (ih (T.parent y) (ht y hy h) (by simpa only [iterate_succ_apply] using he)).head
        ⟨hv y hy h,fun _ => rfl,fun hn => (hn hy).elim⟩
  have ho (x) (hx : ¬P x) : R x (U.parent x) :=
    ⟨U.valid_edge x (by rintro rfl; exact hx hs),fun h => (hx h).elim,fun _ => rfl⟩
  obtain ⟨W⟩ := tree_of_reaches_root (extend_outside U hs hin ho)
  refine ⟨⟨W.parent,W.root_fixed,fun x hx => (W.valid_edge x hx).1,W.reaches_root⟩,?_,?_⟩
  · intro x hx
    by_cases h : x = r
    · subst x; exact W.root_fixed.trans T.root_fixed.symm
    exact (W.valid_edge x h).2.1 hx
  · exact fun x hx => (W.valid_edge x (by rintro rfl; exact hx hr)).2.2 hx

open FixedWDAndSI1

/-- The two outside forests can be exchanged. Strict dominance forces equality. -/
theorem outside_agree (hq : Flow G q) {α : TreeFamily G} (ha : IsDominant G α)
    (hα : Respects q α) {a b} (h : Active q a b) :
    ∀ x, ¬ ReflTransGen (Active q) x a → (α a).parent x = (α b).parent x := by
  let P (x) := ReflTransGen (Active q) x a
  have h₁ : P a := .refl
  have h₂ : P b := hq.back h
  have hs (x) (hx : P x) (hne : x ≠ a) : P ((α a).parent x) :=
    (hq.back (hα a x hne hx)).trans hx
  have ht (x) (hx : P x) (hne : x ≠ b) : P ((α b).parent x) :=
    (hq.back (hα b x hne (hx.tail h))).trans hx
  obtain ⟨A,hA,hA'⟩ := splice (α a) (α b) h₁ h₂ hs (fun x _ => (α a).valid_edge x)
  obtain ⟨B,hB,hB'⟩ := splice (α b) (α a) h₂ h₁ ht (fun x _ => (α b).valid_edge x)
  obtain ⟨L,hL⟩ := csf_integerDominates ((all_N_dominant_iff_csf G α).mp ha)
  let f {r} (T : RootedTree G r) (x : Fin N) := L x (T.parent x)
  have he : ∑ x, (f A x + f B x) = ∑ x, (f (α a) x + f (α b) x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x
    · simp [f,hA x hx,hB x hx]
    · simp [f,hA' x hx,hB' x hx,add_comm]
  have eq : (∑ x ∈ Finset.univ.erase a, f A x) + (∑ x ∈ Finset.univ.erase b, f B x) =
      (∑ x ∈ Finset.univ.erase a, f (α a) x) + (∑ x ∈ Finset.univ.erase b, f (α b) x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at he
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), f, RootedTree.root_fixed] at he ⊢
    linarith only [he]
  have ea : A = α a := by
    by_contra hne
    have h1 := hL a A hne
    by_cases hb : B = α b
    · rw [hb] at eq
      unfold f at eq
      linarith only [h1,eq]
    · unfold f at eq
      linarith only [h1,eq,hL b B hb]
  exact fun x hx => ea ▸ hA' x hx

theorem off_support_eq (hq : Flow G q) {α : TreeFamily G} (ha : IsDominant G α)
    (hα : Respects q α) {a b} (h : Active q a b)
    (k : MatrixData N) (hk : ∀ x y, Active q x y → k (x,y) = 0) :
    G_factor k α a = G_factor k α b := by
  rw [G_factor_eq_cutTreeScore, G_factor_eq_cutTreeScore]
  have erase (i : Fin N) : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by ext; simp
  simp only [cutTreeScore,erase,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ReflTransGen (Active q) x a
  · split_ifs with h1 h2 h3
    · rw [hk _ _ (hα a x h1 hx), hk _ _ (hα b x h2 (hx.tail h))]
    · exact hk _ _ (hα a x h1 hx)
    · exact (hk _ _ (hα b x h3 (hx.tail h))).symm
    · rfl
  · have hxa : x ≠ a := by rintro rfl; exact hx .refl
    have hxb : x ≠ b := by rintro rfl; exact hx (hq.back h)
    simp [hxa,hxb,outside_agree hq ha hα h x hx]

def headData (h : Fin N → ℝ) : MatrixData N := fun e => h e.2

/-- Once the active arcs have been fixed, the adversary sees only the
vertex marginals and the head prices. -/
def headEnergy (S : Finset (Fin N)) (q : MatrixData N) (h : Fin N → ℝ) (α : TreeFamily G) :=
  ∑ a, (∑ b, q (a,b)) * (sign S a * (G_factor (headData h) α a - h a))

theorem energy_eq_headEnergy {S : Finset (Fin N)} (hG : PureBipartite G S)
    (hq : Flow G q) {α : TreeFamily G} (ha : IsDominant G α) (hα : Respects q α)
    {d : MatrixData N} {t h : Fin N → ℝ}
    (hd : ∀ a b, 0 < q (a,b) → d (a,b) = t a + h b) :
    energy S d q α = headEnergy S q h α := by
  let k : MatrixData N := fun e => d e - (t e.1 + h e.2)
  have hk (a b) (he : Active q a b) : k (a,b) = 0 := sub_eq_zero.mpr (hd _ _ he)
  have dec (a) : G_factor d α a = G_factor k α a + ((∑ x, t x) - t a) +
      G_factor (headData h) α a := by
    simp only [G_factor_eq_cutTreeScore,cutTreeScore]
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ a),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp [k,headData]; ring
  let p (x) := cutIndicator S x * (G_factor k α x + ∑ i, t i) + sign S x * h x
  have he (a b) (hp : Active q a b) : cost S d α (a,b) =
      sign S a * (G_factor (headData h) α a - h a) + (p a - p b) := by
    have hab := hq.edge hp
    have hs : sign S b = - sign S a := by
      by_cases hx : a ∈ S
      · simp [sign,hx,(hG a b hab).mp hx]
      · simp [sign,hx,not_not.mp (mt (hG a b hab).mpr hx)]
    have hf := off_support_eq hq ha hα hp k hk
    simp only [cost, p, dec a, hd a b hp, hf, hs]
    rw [← sign_eq hG hab]
    ring
  unfold energy headEnergy
  conv_rhs => rw [← add_zero (∑ a, _ * _), ← hq.telescopes p]
  rw [Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (hq.nonneg (a,b)).eq_or_lt with hz|hp
  · simp [← hz]
  · rw [he a b hp,mul_add]

/-- A sufficient test for the mixed gate, with arbitrary support components
and with the remaining cost data indexed by vertices only. -/
def HeadTest (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) : Prop :=
  ∀ q, Flow G q → TransportIndependent q → ∀ h : Fin N → ℝ,
    ∃ α : TreeFamily G, IsDominant G α ∧ Respects q α ∧ 0 ≤ headEnergy S q h α

theorem HeadTest.mixed [DecidableRel G] {S : Finset (Fin N)} (hh : HeadTest G S)
    (hG : PureBipartite G S) (d : MatrixData N) :
    ∃ θ ψ, MixedBinaryCutPotential G S d θ ψ := by
  apply (mixed_iff_independent hG d).mpr
  intro q hq hi
  obtain ⟨_,h,hd⟩ := hi d
  obtain ⟨α,ha,hr,he⟩ := hh q hq hi h
  exact ⟨α,ha,by rwa [energy_eq_headEnergy hG hq ha hr hd]⟩

end
end FancherHorowitz.BipartiteGate2
