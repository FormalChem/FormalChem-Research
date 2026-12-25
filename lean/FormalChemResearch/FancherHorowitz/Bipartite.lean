module

public import FormalChemResearch.FancherHorowitz.CutBound

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}

theorem tree_of_reachable {r : Fin N} (h : ∀ x, ReflTransGen G x r) :
    Nonempty (Row G r) :=
  tree_of_reaches_root h

theorem incoming_nonempty (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hG : PureBipartite G S)
    {c : Fin N} (hc : c ∉ S) : ∃ a ∈ S, G a c := by
  obtain ⟨a, ha⟩ := hS
  rcases (hConn a c).cases_tail with h | ⟨b, _, hb⟩
  · exact (hc (h.symm ▸ ha)).elim
  · exact ⟨b, (hG b c hb).mpr hc, hb⟩

theorem outgoing_nonempty (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hG : PureBipartite G S)
    {c : Fin N} (hc : c ∉ S) : ∃ a ∈ S, G c a := by
  obtain ⟨a, ha⟩ := hS
  rcases (hConn c a).cases_head with h | ⟨b, hb, _⟩
  · exact (hc (h.symm ▸ ha)).elim
  · exact ⟨b, not_not.mp (mt (hG c b hb).mpr hc), hb⟩

def rerootAlong {a c : Fin N} (T : Row G a) (h : G a c) (hac : a ≠ c) : Row G c := by
  let p := update (update T.parent a c) c c

  have hp : p c = c := update_self _ _ _
  have ha : p a = c := by simp [p, update_of_ne hac]
  have he (x : Fin N) (hxa : x ≠ a) (hxc : x ≠ c) : p x = T.parent x := by
    simp [p, update_of_ne hxa, update_of_ne hxc]
  refine Row.ofSteps p hp (fun x hx => ?_) (fun x => iterate_eq_fixed_of_exists hp ?_)
  · by_cases hxa : x = a
    · simpa [hxa, ha] using h
    · rw [he x hxa hx]
      exact T.valid_edge x hxa
  · have reach (k : ℕ) (y : Fin N) (hy : (T.parent^[k]) y = a) :
        ∃ j, (p^[j]) y = c := by
      induction k generalizing y with
      | zero => exact ⟨1, by simpa [show y = a from hy] using ha⟩
      | succ k ih =>
        by_cases hyc : y = c
        · exact ⟨0, hyc⟩
        by_cases hya : y = a
        · exact ⟨1, by simpa [hya] using ha⟩
        obtain ⟨j, hj⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using hy)
        exact ⟨j + 1, by rw [iterate_succ_apply, he y hya hyc, hj]⟩
    exact reach N x (T.reaches_root x)

abbrev score {r : Fin N} (t : Row G r) := parentData t

theorem factor_eq_score (d : Fin N × Fin N → ℝ) (α : Profile G) (r : Fin N) :
    totalData d α r = score (α r) d :=
  totalData_parent d α r

theorem score_reroot {a c : Fin N} (T : Row G a) (h : G a c) (hac : a ≠ c)
    (f : Fin N × Fin N → ℝ) :
    score (rerootAlong T h hac) f + f (c, T.parent c) = score T f + f (a, c) := by
  let U := rerootAlong T h hac
  have he : (Finset.univ.erase a : Finset (Fin N)).erase c =
      (Finset.univ.erase c).erase a := by ext x; simp [and_comm]
  have hs : (∑ x ∈ (Finset.univ.erase a).erase c, f (x, T.parent x)) =
      ∑ x ∈ (Finset.univ.erase c).erase a, f (x, U.parent x) := by
    rw [← he]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxc, hxa, _⟩ := (Finset.mem_erase.mp hx).imp_right Finset.mem_erase.mp
    simp [U, rerootAlong, Row.ofSteps, update_of_ne hxc, update_of_ne hxa]
  have hT := Finset.sum_erase_add (Finset.univ.erase a) (fun x => f (x, T.parent x))
    (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩)
  have hU := Finset.sum_erase_add (Finset.univ.erase c) (fun x => f (x, U.parent x))
    (Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩)
  have hp : U.parent a = c := by simp [U, rerootAlong, Row.ofSteps, update_of_ne hac]
  rw [hp, ← hs] at hU
  change (∑ x ∈ Finset.univ.erase c, f (x, U.parent x)) + f (c, T.parent c) =
    (∑ x ∈ Finset.univ.erase a, f (x, T.parent x)) + f (a, c)
  linarith only [hT, hU]

def rightScore (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :=
  fun a : Fin N × Fin N => if a.1 ∈ S then 0 else d a
def leftCost (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :=
  fun a : Fin N × Fin N => if a.1 ∈ S then -d a else 0

theorem score_split {r : Fin N} (T : Row G r)
    (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :
    score T d = score T (rightScore S d) - score T (leftCost S d) := by
  change (∑ x ∈ Finset.univ.erase r, d (x, T.parent x)) =
    (∑ x ∈ Finset.univ.erase r, rightScore S d (x, T.parent x)) -
      ∑ x ∈ Finset.univ.erase r, leftCost S d (x, T.parent x)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [rightScore, leftCost, hx]

theorem best_successor (G : Fin N → Fin N → Prop)
    (w : Fin N × Fin N → ℝ) (c : Fin N) (h : ∃ a, G c a) :
    ∃ a, G c a ∧ ∀ b, G c b → w (c, b) ≤ w (c, a) := by
  classical
  let U := Finset.univ.filter (G c)
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image U (fun x => w (c, x))
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact ⟨b, (Finset.mem_filter.mp hb).2,
    fun x hx => hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

theorem score_eq_of_saturates {r : Fin N} (S : Finset (Fin N))
    (w : Fin N × Fin N → ℝ) (m : Fin N → ℝ)
    (hmax : ∀ x y, x ∉ S → G x y → w (x, y) ≤ m x)
    (T : Row G r) (hT : ∀ x, x ≠ r → x ∉ S → w (x, T.parent x) = m x)
    (U : Row G r) (hU : score T (rightScore S w) ≤ score U (rightScore S w)) :
    ∀ x, x ≠ r → x ∉ S → w (x, U.parent x) = m x := by
  have hpoint (x : Fin N) (hx : x ∈ Finset.univ.erase r) :
      rightScore S w (x, U.parent x) ≤ rightScore S w (x, T.parent x) := by
    by_cases h : x ∈ S
    · simp [rightScore, h]
    · simpa [rightScore, h, hT x (Finset.mem_erase.mp hx).1 h] using
        hmax x (U.parent x) h (U.valid_edge x (Finset.mem_erase.mp hx).1)
  intro x hxr hxS
  have h := (Finset.sum_eq_sum_iff_of_le hpoint).mp
    (le_antisymm (Finset.sum_le_sum hpoint) hU) x (by simp [hxr])
  simpa [rightScore, hxS, hT x hxr hxS] using h

theorem potential_of_two_step (S : Finset (Fin N)) (hG : PureBipartite G S)
    (hIn : ∀ c, c ∉ S → ∃ a ∈ S, G a c)
    (d : Fin N × Fin N → ℝ) (α : Profile G) (p : Fin N → ℝ)
    (h : ∀ a c b, a ∈ S → c ∉ S → G a c → G c b →
      totalData d α c + d (c, b) - p b ≤ totalData d α a + d (a, c) - p a) :
    ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  let ins (c : Fin N) := Finset.univ.filter (fun a => a ∈ S ∧ G a c)
  have hne (c : Fin N) (hc : c ∉ S) : (ins c).Nonempty := by
    obtain ⟨a, ha, he⟩ := hIn c hc
    exact ⟨a, by simp [ins, ha, he]⟩
  let cost (c a : Fin N) := totalData d α a + d (a, c) - p a
  let ψ (a : Fin N) := if ha : a ∉ S then -(ins a).inf' (hne a ha) (cost a) else p a
  refine ⟨ψ, fun a b hab => ?_⟩
  by_cases ha : a ∈ S
  · have hb := (hG a b hab).mp ha
    have hmin := Finset.inf'_le (cost b) (show a ∈ ins b by simp [ins, ha, hab])
    simp [ψ, ha, hb, cutIndicator, cost] at hmin ⊢
    linarith only [hmin]
  · have hb := not_not.mp (mt (hG a b hab).mpr ha)
    have hmin : totalData d α a + d (a, b) - p b ≤ (ins a).inf' (hne a ha) (cost a) := by
      apply Finset.le_inf'
      intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      exact h x a b hm.1 ha hm.2 hab
    simp [ψ, ha, hb, cutIndicator]
    linarith only [hmin]

def VoronoiArc (H : Fin N → Fin N → Prop) (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ) (i j : ↥S) :=
  ∃ b, b ∉ S ∧ H i b ∧ H b j ∧ ∀ x ∈ S, H b x → d (b,x) ≤ d (b,j)

/-- Strong connectivity of the maximizing Voronoi graph gives one dominant
family using the right-first, left-second scores. -/
theorem bipartite_voronoiSC_conjectureC_all_N [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N)) (hS : S.Nonempty)
    (_hSc : Sᶜ.Nonempty) (hG : PureBipartite G S) (d : Fin N × Fin N → ℝ)
    (hH : ∀ a b : ↥S, ReflTransGen (VoronoiArc G S d) a b) :
    ∃ α : Profile G, Strict G α ∧
      (∃ ψ, BinaryCutPotential G S d α ψ) ∧ BinaryCutBound G S d α := by
  classical
  let R (x y : Fin N) := G x y ∧ (x ∉ S → ∀ z, G x z → d (x, z) ≤ d (x, y))
  have hOut (x : Fin N) (hx : x ∉ S) : ∃ y ∈ S, R x y := by
    obtain ⟨y, hy, hm⟩ := best_successor G d x (by
      obtain ⟨y, _, hy⟩ := outgoing_nonempty hConn S hS hG hx
      exact ⟨y, hy⟩)
    exact ⟨y, not_not.mp (mt (hG x y hy).mpr hx), hy, fun _ => hm⟩
  have hLeft (x y : ↥S) : ReflTransGen R x.val y.val := by
    induction hH x y with
    | refl => exact .refl
    | @tail u v _ he ih =>
      obtain ⟨c, _, hxc, hcy, hm⟩ := he
      refine (ih.tail ⟨hxc, fun hn => (hn u.property).elim⟩).tail ⟨hcy, fun hn z hz => ?_⟩
      exact hm z (not_not.mp (mt (hG c z hz).mpr hn)) hz
  have hR (x y : Fin N) : ReflTransGen R x y := by
    have go (a : ↥S) : ReflTransGen R a.val y := by
      by_cases hy : y ∈ S
      · exact hLeft a ⟨y, hy⟩
      · obtain ⟨b, hb, he⟩ := incoming_nonempty hConn S hS hG hy
        exact (hLeft a ⟨b, hb⟩).tail ⟨he, fun hn => (hn hb).elim⟩
    by_cases hx : x ∈ S
    · exact go ⟨x, hx⟩
    · obtain ⟨a, ha, he⟩ := hOut x hx
      exact (go ⟨a, ha⟩).head he
  have hChoice (x : Fin N) : ∃ q, x ∉ S → R x q := by
    by_cases hx : x ∉ S
    · obtain ⟨q, _, hq⟩ := hOut x hx
      exact ⟨q, fun _ => hq⟩
    · exact ⟨x, fun he => (hx he).elim⟩
  choose q hmax using hChoice
  let m (x : Fin N) := d (x, q x)
  have hm (x y) (hx : x ∉ S) (he : G x y) : d (x, y) ≤ m x := (hmax x hx).2 hx y he
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) (rightScore S d) (leftCost S d) (fun _ => 0)
  have hSat (r x : Fin N) (hx : x ≠ r) (hxs : x ∉ S) : d (x, (α r).parent x) = m x := by
    obtain ⟨T⟩ := trees_of_strongly_connected hR r
    let U : Row G r := ⟨T.parent, T.legal.1, fun x hx => (T.valid_edge x hx).1⟩
    apply score_eq_of_saturates S d m hm U _ (α r) (hopt r U).1 x hx hxs
    intro y hy hys
    exact le_antisymm (hm y _ hys (U.valid_edge y hy))
      ((T.valid_edge y hy).2 hys (q y) (hmax y hys).1)
  have hTwo (a c b) (ha : a ∈ S) (hc : c ∉ S) (hac : G a c) (hcb : G c b) :
      totalData d α c + d (c, b) ≤ totalData d α a + d (a, c) := by
    have hn : a ≠ c := fun he => hc (he ▸ ha)
    let U := rerootAlong (α a) hac hn
    have hA : score U (rightScore S d) = score (α c) (rightScore S d) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxc := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [rightScore, hxs]
      · have hxa : x ≠ a := fun he => hxs (he.symm ▸ ha)
        simp [U, rerootAlong, Row.ofSteps, update_of_ne hxa, update_of_ne hxc, rightScore, hxs,
          hSat a x hxa hxs, hSat c x hxc hxs]
    have hB := (hopt c U).2.1 hA
    have h := score_reroot (α a) hac hn d
    rw [score_split U S d, hA] at h
    have hle := hm c b hc hcb
    rw [hSat a c hn.symm hc] at h
    rw [factor_eq_score, factor_eq_score, score_split (α c) S d]
    linarith only [hB, h, hle]
  obtain ⟨ψ, hψ⟩ := potential_of_two_step S hG
    (fun _ => incoming_nonempty hConn S hS hG) d α (fun _ => 0)
    (by simpa using hTwo)
  exact ⟨α, hα, ⟨ψ, hψ⟩, binaryCutBound_of_potential hα hψ⟩

theorem reaches_by_iterate {p : Fin N → Fin N} {r : Fin N}
    {x y : Fin N} (hxy : p x = y) (hy : ∃ k, (p^[k]) y = r) :
    ∃ k, (p^[k]) x = r := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k + 1, by rw [iterate_succ_apply, hxy, hk]⟩

theorem two_step_to_root {a b : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (T : Row G a) :
    T.parent (T.parent b) = a := by
  have hb : b ∈ ({a, b} : Finset (Fin N)) := by simp
  have he := T.valid_edge b hab.symm
  have hOut := (hG _ _ he).mp hb
  have hne : T.parent b ≠ a := fun h => hOut (by simp [h])
  have he' := T.valid_edge (T.parent b) hne
  have hIn := not_not.mp (mt (hG _ _ he').mpr hOut)
  rcases (Finset.mem_insert.mp hIn) with h | h
  · exact h
  · have hfix : (T.parent^[2]) b = b := by simpa [iterate_succ_apply] using h
    have hEven : (T.parent^[N * 2]) b = b := by
      rw [Nat.mul_comm, iterate_mul]
      exact iterate_fixed hfix N
    have hRoot : (T.parent^[N * 2]) b = a := by
      rw [show N * 2 = N + N by omega, iterate_add_apply, T.reaches_root]
    exact (hab (hRoot.symm.trans hEven)).elim

theorem two_step_exists {a b : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ a b, ReflTransGen G a b) :
    ∃ c, G b c ∧ G c a := by
  classical
  obtain ⟨T⟩ := trees_of_strongly_connected hConn a
  have he := T.valid_edge b hab.symm
  have hc : T.parent b ≠ a := fun h => (hG _ _ he).mp (by simp) (by simp [h])
  refine ⟨T.parent b, he, ?_⟩
  exact (congrArg (G (T.parent b)) (two_step_to_root hab hG T)).mp (T.valid_edge _ hc)

def twoSideTree {a b r z : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a,b}) (hr : r = a ∨ G a r)
    (hbz : G b z) (q : Fin N → Fin N) (hq : ∀ x, x ∉ ({a,b} : Finset (Fin N)) → x ≠ r → G x (q x))
    (hz : z = r ∨ q z = a) : Row G r := by
  let p := fun x => if x = r then r else if x = a then r else if x = b then z else q x

  have hp : p r = r := by simp [p]
  have ha : p a = r := by by_cases h : a = r <;> simp [p, h]
  have hbr : b ≠ r := by
    rcases hr with h | h
    · exact h.symm ▸ hab.symm
    · exact fun he => (hG a r h).mp (by simp) (by simp [← he])
  have hb : p b = z := by simp [p, hbr, hab.symm]
  have hzS := (hG b z hbz).mp (by simp)
  have hzReach : ∃ k, (p^[k]) z = r := by
    rcases hz with h | h
    · exact ⟨0, h⟩
    by_cases hzr : z = r
    · exact ⟨0, hzr⟩
    have hza : z ≠ a := fun he => hzS (by simp [he])
    have hzb : z ≠ b := fun he => hzS (by simp [he])
    exact reaches_by_iterate (y := a) (by simp [p, hzr, hza, hzb, h])
      ⟨1, by simpa using ha⟩
  have hbReach := reaches_by_iterate hb hzReach
  refine Row.ofSteps p hp (fun x hxr => ?_) (fun x => iterate_eq_fixed_of_exists hp ?_)
  · by_cases hxa : x = a
    · subst x
      exact ha ▸ hr.resolve_left (Ne.symm hxr)
    by_cases hxb : x = b
    · subst x
      exact hb ▸ hbz
    · simpa [p, hxr, hxa, hxb] using hq x (by simp [hxa, hxb]) hxr
  · by_cases hxr : x = r
    · exact ⟨0, hxr⟩
    by_cases hxa : x = a
    · subst x
      exact ⟨1, by simpa using ha⟩
    by_cases hxb : x = b
    · subst x
      exact hbReach
    have hxS : x ∉ ({a, b} : Finset (Fin N)) := by simp [hxa, hxb]
    have hIn := not_not.mp (mt (hG x _ (hq x hxS hxr)).mpr hxS)
    have hxq : p x = q x := by simp [p, hxr, hxa, hxb]
    rcases Finset.mem_insert.mp hIn with he | he
    · exact reaches_by_iterate (hxq.trans he) ⟨1, by simpa using ha⟩
    · exact reaches_by_iterate (hxq.trans (Finset.mem_singleton.mp he)) hbReach

theorem twoSideTree_parent_right {a b r z : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a, b})
    (hr : r = a ∨ G a r) (hbz : G b z) (q : Fin N → Fin N)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) → x ≠ r → G x (q x))
    (hz : z = r ∨ q z = a) {x : Fin N}
    (hx : x ∉ ({a, b} : Finset (Fin N))) (hxr : x ≠ r) :
    (twoSideTree hab hG hr hbz q hq hz).parent x = q x := by
  have hxa : x ≠ a := fun he => hx (by simp [he])
  have hxb : x ≠ b := fun he => hx (by simp [he])
  simp [twoSideTree, Row.ofSteps, hxr, hxa, hxb]

theorem right_sum_reroot {S : Finset (Fin N)} {a c : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (T : Row G a) (h : G a c) (hac : a ≠ c)
    (w : Fin N × Fin N → ℝ) :
    score (rerootAlong T h hac) (rightScore S w) + w (c, T.parent c) =
      score T (rightScore S w) := by
  simpa [rightScore, ha, hc] using score_reroot T h hac (rightScore S w)

theorem lex_two_step {S : Finset (Fin N)} {d w t : Fin N × Fin N → ℝ}
    {a c b : Fin N} {α : Profile G} (ha : a ∈ S) (hc : c ∉ S)
    (hac : G a c) (hn : a ≠ c) (p : Fin N → ℝ) (k : ℝ)
    (hd : ∀ x y, d (x, y) = w (x, y) + k * t (x, y))
    (hA : score (rerootAlong (α a) hac hn) (rightScore S w) =
      score (α c) (rightScore S w))
    (hB : score (rerootAlong (α a) hac hn) (leftCost S d) ≤ score (α c) (leftCost S d))
    (hmax : w (c, b) ≤ w (c, (α a).parent c))
    (hcount : k * score (α c) (rightScore S t) + k * t (c, b) - p b ≤
      k * score (α a) (rightScore S t) - p a) :
    totalData d α c + d (c, b) - p b ≤ totalData d α a + d (a, c) - p a := by
  have hr (r) (T : Row G r) :
      score T (rightScore S d) = score T (rightScore S w) + k * score T (rightScore S t) := by
    change (∑ x ∈ Finset.univ.erase r, rightScore S d (x, T.parent x)) =
      (∑ x ∈ Finset.univ.erase r, rightScore S w (x, T.parent x)) +
        k * ∑ x ∈ Finset.univ.erase r, rightScore S t (x, T.parent x)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ S <;> simp [rightScore, hx, hd])
  have hL := score_reroot (α a) hac hn (leftCost S d)
  simp [leftCost, ha, hc] at hL
  have hR := right_sum_reroot ha hc (α a) hac hn w
  rw [hA] at hR
  rw [factor_eq_score, factor_eq_score, score_split (α c) S d, score_split (α a) S d,
    hr, hr, hd c b]
  linarith only [hB, hmax, hcount, hL, hR]

theorem no_two_cycle {r x : Fin N} (T : Row G r) (hx : x ≠ r) :
    T.parent (T.parent x) ≠ x := by
  intro he
  have hfix : (T.parent^[2]) x = x := by simpa [iterate_succ_apply] using he
  have hEven : (T.parent^[N * 2]) x = x := by
    rw [Nat.mul_comm, iterate_mul]
    exact iterate_fixed hfix N
  have hRoot : (T.parent^[N * 2]) x = r := by
    rw [show N * 2 = N + N by omega, iterate_add_apply, T.reaches_root]
  exact hx (hEven.symm.trans hRoot)

def headBonus (a : Fin N) := fun e : Fin N × Fin N => if e.snd = a then (1 : ℝ) else 0

theorem twoLeft_maximizing (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) (shift : ℝ) (hShift : 0 ≤ shift)
    (w : Fin N × Fin N → ℝ) (hw : ∀ x y, d (x, y) = w (x, y) + shift * headBonus a (x, y))
    (M : Fin N → ℝ) (Q : Fin N → Fin N)
    (hm : ∀ x y, x ∉ ({a, b} : Finset (Fin N)) → G x y → w (x, y) ≤ M x)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) →
      G x (Q x) ∧ w (x, Q x) = M x)
    (hpref : ∀ x, x ∉ ({a, b} : Finset (Fin N)) → G x a → w (x, a) = M x →
      Q x = a)
    (hall : shift ≠ 0 → ∀ z, G a z → Q z = a)
    (hbridge : (∃ z, G a z ∧ G z b ∧ w (z, b) = M z) ∧
      (∃ z, G b z ∧ G z a ∧ w (z, a) = M z)) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let t := headBonus a
  let B := leftCost S d
  let D := rightScore S (fun e => (if shift = 0 then 0 else 1) * t e)
  let p (x : Fin N) := shift * t (x, x) - shift
  let Sat {r : Fin N} (T : Row G r) := ∀ x, x ≠ r → x ∉ S → w (x, T.parent x) = M x
  have bridgeTree (u v z : Fin N) (huv : u ≠ v) (hS : ({u, v} : Finset (Fin N)) = S)
      (hvz : G v z) (hzu : G z u) (hzm : w (z, u) = M z) :
      ∃ T : Row G u, Sat T ∧ T.parent v = z ∧
        ∀ x, x ∉ S → T.parent x = if x = z then u else Q x := by
    let f := update Q z u
    have hf (x : Fin N) (hx : x ∉ S) : G x (f x) ∧ w (x, f x) = M x := by
      by_cases he : x = z
      · subst x
        simpa [f] using And.intro hzu hzm
      · simpa [f, update_of_ne he] using hq x hx
    have hg : PureBipartite G {u, v} := hS.symm ▸ hG
    let T := twoSideTree huv hg (r := u) (Or.inl rfl) hvz f
      (fun x hx _ => (hf x (hS ▸ hx)).1) (Or.inr (update_self _ _ _))
    have hPar (x : Fin N) (hx : x ∉ S) : T.parent x = f x := by
      apply twoSideTree_parent_right huv hg _ hvz f _ _ (hS.symm ▸ hx)
      exact fun h => hx (by simp [← hS, h])
    exact ⟨T, fun x _ hx => by rw [hPar x hx]; exact (hf x hx).2,
      by simp [T, twoSideTree, Row.ofSteps, huv.symm], fun x hx => by simp [hPar x hx, f, update]⟩
  have hSwap : ({b, a} : Finset (Fin N)) = S := by ext x; simp [S, or_comm]
  have satLeft (x : Fin N) (hx : x ∈ S) : ∃ T : Row G x, Sat T := by
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      obtain ⟨z, hz, hza, hzm⟩ := hbridge.2
      obtain ⟨T, hT, _, _⟩ := bridgeTree a b z hab rfl hz hza hzm
      exact ⟨T, hT⟩
    · have hx' := Finset.mem_singleton.mp h
      subst x
      obtain ⟨z, hz, hzb, hzm⟩ := hbridge.1
      obtain ⟨T, hT, _, _⟩ := bridgeTree b a z hab.symm hSwap hz hzb hzm
      exact ⟨T, hT⟩
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  have hIn (c : Fin N) (hc : c ∉ S) := incoming_nonempty hConn S hS hG hc
  have satAll (r : Fin N) : ∃ T : Row G r, Sat T := by
    by_cases hr : r ∈ S
    · exact satLeft r hr
    obtain ⟨x, hx, he⟩ := hIn r hr
    obtain ⟨T, hT⟩ := satLeft x hx
    have hn : x ≠ r := fun h => hr (h ▸ hx)
    refine ⟨rerootAlong T he hn, fun y hyr hy => ?_⟩
    have hyx : y ≠ x := fun h => hy (h.symm ▸ hx)
    simpa [rerootAlong, Row.ofSteps, update_of_ne hyr, update_of_ne hyx] using hT y hyx hy
  let A := rightScore S w
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) A B D
  have hSat (r : Fin N) : Sat (α r) := by
    obtain ⟨T, hT⟩ := satAll r
    exact score_eq_of_saturates S w M hm T hT (α r) (hopt r T).1
  have point (x y) (hx : x ∉ S) (he : G x y) (hs : w (x, y) = M x) :
      t (x, y) ≤ t (x, Q x) := by
    by_cases hy : y = a
    · subst y
      rw [hpref x hx he hs]
    · by_cases h : Q x = a <;> simp [t, headBonus, hy, h]
  let f (x : Fin N) : ℝ := rightScore S t (x, Q x)
  let total := ∑ x, f x
  have hUp (r : Fin N) : score (α r) (rightScore S t) ≤ total - f r := by
    have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ r)
    have hle : score (α r) (rightScore S t) ≤ ∑ x ∈ Finset.univ.erase r, f x := by
      apply Finset.sum_le_sum
      intro x hx
      have hxr := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [rightScore, hxs, f]
      · simpa [rightScore, hxs, f] using point x _ hxs ((α r).valid_edge x hxr)
          (hSat r x hxr hxs)
    linarith only [hs, hle]
  have hLow (u v : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hShift' : shift ≠ 0) :
      total - (1 - t (u, u)) ≤ score (α u) (rightScore S t) := by
    have hgu : PureBipartite G {u, v} := hSu.symm ▸ hG
    have hu : u ∈ S := hSu ▸ Finset.mem_insert_self _ _
    have hv : v ∈ S := hSu ▸ (by simp : v ∈ ({u, v} : Finset (Fin N)))
    let z := (α u).parent v
    have hvz := (α u).valid_edge v huv.symm
    have hzS : z ∉ S := (hG _ _ hvz).mp hv
    have hzu : (α u).parent z = u := two_step_to_root huv hgu (α u)
    have hzne : z ≠ u := fun he => hzS (he.symm ▸ hu)
    have hzuG : G z u := (congrArg (G z) hzu).mp ((α u).valid_edge z hzne)
    have hzm : w (z, u) = M z :=
      ((congrArg (fun y => w (z, y)) hzu).symm).trans (hSat u z hzne hzS)
    obtain ⟨T, hT, hpv, hpT⟩ := bridgeTree u v z huv hSu hvz hzuG hzm
    have hA : score T A = score (α u) A := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxu := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S <;> simp [A, rightScore, hxs, hT x hxu, hSat u x hxu]
    have hB : score T B = score (α u) B := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxu := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · have hxv : x = v := by simpa [← hSu, hxu] using hxs
        subst x
        simp [B, hpv, z]
      · simp [B, leftCost, hxs]
    have hD := (hopt u T).2.2 hA hB
    change score T D ≤ score (α u) D at hD
    have hD' : score T (rightScore S t) ≤ score (α u) (rightScore S t) := by
      simpa [D, hShift'] using hD
    suffices h : total - (1 - t (u, u)) ≤ score T (rightScore S t) from h.trans hD'
    have hfe : f u = 0 := by simp [f, rightScore, hu]
    have hsum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ u)
    have hsum' := Finset.sum_erase_add (Finset.univ.erase u) f
      (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ z⟩)
    let g (x : Fin N) := rightScore S t (x, T.parent x)
    have heq : ∑ x ∈ (Finset.univ.erase u).erase z, g x =
        ∑ x ∈ (Finset.univ.erase u).erase z, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxs : x ∈ S
      · simp [g, f, rightScore, hxs]
      · simp [g, f, hpT x hxs, (Finset.mem_erase.mp hx).1]
    have hsumT := Finset.sum_erase_add (Finset.univ.erase u) g
      (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ z⟩)
    have hg : g z = t (u, u) := by simp [g, hpT z hzS, rightScore, hzS, t, headBonus]
    have hle : f z ≤ 1 := by
      by_cases he : Q z = a <;> simp [f, rightScore, hzS, t, headBonus, he]
    change total - (1 - t (u, u)) ≤ ∑ x ∈ Finset.univ.erase u, g x
    linarith only [hsum, hsum', hsumT, hfe, hg, hle, heq]
  refine ⟨α, hα, potential_of_two_step S hG hIn d α p ?_⟩
  intro u c v hu hc huc hcv
  have hn : u ≠ c := fun he => hc (he ▸ hu)
  let T := rerootAlong (α u) huc hn
  have hA : score T A = score (α c) A := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxc := (Finset.mem_erase.mp hx).1
    by_cases hxs : x ∈ S
    · simp [A, rightScore, hxs]
    · have hxu : x ≠ u := fun he => hxs (he.symm ▸ hu)
      simp [A, T, rerootAlong, Row.ofSteps, update_of_ne hxu, update_of_ne hxc, rightScore, hxs,
        hSat u x hxu hxs, hSat c x hxc hxs]
  have hB := (hopt c T).2.1 hA
  have hmax : w (c, v) ≤ w (c, (α u).parent c) := by
    rw [hSat u c hn.symm hc]
    exact hm c v hc hcv
  apply lex_two_step hu hc huc hn p shift hw hA hB hmax
  have htv : t (c, v) = t (v, v) := rfl
  change shift * score (α c) (rightScore S t) + shift * t (c, v) - (shift * t (v, v) - shift) ≤
    shift * score (α u) (rightScore S t) - (shift * t (u, u) - shift)
  rw [htv]
  by_cases hzero : shift = 0
  · simp [hzero]
  have hlower : total - (1 - t (u, u)) ≤ score (α u) (rightScore S t) := by
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact hLow a b hab rfl hzero
    · have he' := Finset.mem_singleton.mp he
      subst u
      exact hLow b a hab.symm hSwap hzero
  suffices hcount : score (α c) (rightScore S t) ≤ total - 1 by
    have hle : score (α c) (rightScore S t) ≤ score (α u) (rightScore S t) - t (u, u) := by
      linarith only [hlower, hcount]
    have hmul := mul_le_mul_of_nonneg_left hle hShift
    linarith only [hmul]
  by_cases hca : Q c = a
  · have hfc : f c = 1 := by simp [f, rightScore, hc, t, headBonus, hca]
    linarith only [hUp c, hfc]
  have hfc : f c = 0 := by simp [f, rightScore, hc, t, headBonus, hca]
  have hac : ¬ G a c := fun he => hca (hall hzero c he)
  have hane : a ≠ c := fun he => hc (he ▸ (show a ∈ S by simp [S]))
  let z := (α c).parent a
  have haz : G a z := (α c).valid_edge a hane
  have hzc : z ≠ c := fun he => hac (he ▸ haz)
  have hzS : z ∉ S := (hG _ _ haz).mp (by simp)
  have hza : (α c).parent z ≠ a := no_two_cycle (α c) hane
  have hfz : f z = 1 := by simp [f, rightScore, hzS, t, headBonus, hall hzero z haz]
  let g (x : Fin N) := rightScore S t (x, (α c).parent x)
  have hgz : g z = 0 := by simp [g, rightScore, hzS, t, headBonus, hza]
  have hle : ∑ x ∈ (Finset.univ.erase c).erase z, g x ≤
      ∑ x ∈ (Finset.univ.erase c).erase z, f x := by
    apply Finset.sum_le_sum
    intro x hx
    have hxc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    by_cases hxs : x ∈ S
    · simp [g, f, rightScore, hxs]
    · simpa [g, f, rightScore, hxs] using point x _ hxs ((α c).valid_edge x hxc)
        (hSat c x hxc hxs)
  have hcSum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ c)
  have hzSum := Finset.sum_erase_add (Finset.univ.erase c) f
    (Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩)
  have hgSum := Finset.sum_erase_add (Finset.univ.erase c) g
    (Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩)
  change (∑ x ∈ Finset.univ.erase c, g x) ≤ total - 1
  linarith only [hle, hcSum, hzSum, hgSum, hfc, hfz, hgz]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
