module

public import FormalChemResearch.FancherHorowitz.Bipartite

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}

theorem separated_bridge {a b r : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a, b}) (hr : r = a ∨ G a r)
    (Q : Fin N → Fin N) (hPart : ∀ x y, x ∈ ({a, b} : Finset (Fin N)) → G x y → Q y = x)
    (T : Row G r) :
    let z := T.parent b
    z ∉ ({a, b} : Finset (Fin N)) ∧ z ≠ r ∧ Q z = b ∧ T.parent z = a := by
  have hbr : b ≠ r := by
    rcases hr with he | he
    · exact he.symm ▸ hab.symm
    · exact fun h => (hG a r he).mp (by simp) (by simp [← h])
  let z := T.parent b
  have hbz := T.valid_edge b hbr
  have hz := (hG b z hbz).mp (by simp)
  have hQz := hPart b z (by simp) hbz
  have hzr : z ≠ r := by
    rcases hr with he | he
    · exact fun h => hz (by simp [h, he])
    · intro h
      exact hab ((hPart a r (by simp) he).symm.trans (h ▸ hQz))
  have hze := T.valid_edge z hzr
  have h := not_not.mp (mt (hG z _ hze).mpr hz)
  refine ⟨hz, hzr, hQz, ?_⟩
  rcases Finset.mem_insert.mp h with h | h
  · exact h
  · exact (no_two_cycle T hbr (Finset.mem_singleton.mp h)).elim

theorem twoLeft_separated [DecidableRel G] (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) (shift : ℝ)
    (w : Fin N × Fin N → ℝ) (hw : ∀ x y, d (x, y) = w (x, y) + shift * headBonus a (x, y))
    (Q : Fin N → Fin N)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) →
      G x (Q x) ∧ ∀ y, G x y → y ≠ Q x → w (x, y) < w (x, Q x))
    (hPart : ∀ x y, x ∈ ({a, b} : Finset (Fin N)) → G x y → Q y = x) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let t := headBonus a
  let A := rightScore S w
  let B := leftCost S d
  let p (x : Fin N) := shift * t (x, x) - shift
  let f (x : Fin N) : ℝ := rightScore S t (x, Q x)
  let total := ∑ x, f x
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) A B (fun _ => 0)
  have hSwap : ({b, a} : Finset (Fin N)) = S := by ext x; simp [S, or_comm]
  have bridge (u v r : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hr : r = u ∨ G u r) :
      let z := (α r).parent v
      z ∉ S ∧ z ≠ r ∧ Q z = v ∧ (α r).parent z = u ∧
      (∀ x, x ∉ S → x ≠ r → x ≠ z → (α r).parent x = Q x) := by
    have hgu : PureBipartite G {u, v} := hSu.symm ▸ hG
    have hpart : ∀ x y, x ∈ ({u, v} : Finset (Fin N)) → G x y → Q y = x := hSu.symm ▸ hPart
    let T := α r
    let z := T.parent v
    have hbr : v ≠ r := by
      rcases hr with he | he
      · exact he.symm ▸ huv.symm
      · exact fun h => (hgu u r he).mp (by simp) (by simp [← h])
    have hvz := T.valid_edge v hbr
    obtain ⟨hz, hzr, hQz, hzu⟩ := separated_bridge huv hgu hr Q hpart T
    change z ∉ {u, v} at hz
    change z ≠ r at hzr
    change T.parent z = u at hzu
    have hzS : z ∉ S := hSu ▸ hz
    have hzuG : G z u := (congrArg (G z) hzu).mp (T.valid_edge z hzr)
    let F := update Q z u
    have hF (x : Fin N) (hx : x ∉ ({u, v} : Finset (Fin N))) (_ : x ≠ r) : G x (F x) := by
      by_cases he : x = z
      · subst x
        simpa [F] using hzuG
      · simpa [F, update_of_ne he] using (hq x (show x ∉ S from hSu ▸ hx)).1
    let U := twoSideTree huv hgu hr hvz F hF (Or.inr (update_self _ _ _))
    have hU (x : Fin N) (hx : x ∉ S) (hxr : x ≠ r) : U.parent x = F x :=
      twoSideTree_parent_right huv hgu hr hvz F hF _ (hSu.symm ▸ hx) hxr
    have hpoint (x : Fin N) (hx : x ∈ Finset.univ.erase r) :
        A (x, T.parent x) ≤ A (x, U.parent x) := by
      have hxr := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [A, rightScore, hxs]
      by_cases hxz : x = z
      · subst x
        simp [hU z hzS hzr, F, hzu]
      · by_cases he : T.parent x = Q x
        · simp [hU x hxs hxr, F, update_of_ne hxz, he]
        · simpa [A, rightScore, hxs, hU x hxs hxr, F, update_of_ne hxz] using
            ((hq x hxs).2 _ (T.valid_edge x hxr) he).le
    have hEq := (Finset.sum_eq_sum_iff_of_le hpoint).mp
      (le_antisymm (Finset.sum_le_sum hpoint) (hopt r U).1)
    refine ⟨hzS, hzr, hQz, hzu, fun x hx hxr hxz => ?_⟩
    by_contra he
    have hlt := (hq x hx).2 _ (T.valid_edge x hxr) he
    have h := hEq x (by simp [hxr])
    change A (x, T.parent x) = A (x, U.parent x) at h
    rw [hU x hx hxr, show F x = Q x from update_of_ne hxz _ _] at h
    exact hlt.ne (by simpa [A, rightScore, hx] using h)
  have hCount (u v r : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hr : r = u ∨ G u r) :
      score (α r) (rightScore S t) = total - f r + t (u, u) - t (v, v) := by
    let z := (α r).parent v
    obtain ⟨hz, hzr, hQz, hzu, hElse⟩ := bridge u v r huv hSu hr
    change z ∉ S at hz
    change z ≠ r at hzr
    change Q z = v at hQz
    change (α r).parent z = u at hzu
    let g (x : Fin N) := rightScore S t (x, (α r).parent x)
    have heq : ∑ x ∈ (Finset.univ.erase r).erase z, g x =
        ∑ x ∈ (Finset.univ.erase r).erase z, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxz, hxr, _⟩ := (Finset.mem_erase.mp hx).imp_right Finset.mem_erase.mp
      by_cases hxs : x ∈ S
      · simp [g, f, rightScore, hxs]
      · simp [g, f, hElse x hxs hxr hxz]
    have hrSum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ r)
    have hzSum := Finset.sum_erase_add (Finset.univ.erase r) f
      (Finset.mem_erase.mpr ⟨hzr, Finset.mem_univ z⟩)
    have hgSum := Finset.sum_erase_add (Finset.univ.erase r) g
      (Finset.mem_erase.mpr ⟨hzr, Finset.mem_univ z⟩)
    have hgz : g z = t (u, u) := by simp [g, rightScore, hz, hzu, t, headBonus]
    have hfz : f z = t (v, v) := by simp [f, rightScore, hz, hQz, t, headBonus]
    change (∑ x ∈ Finset.univ.erase r, g x) = total - f r + t (u, u) - t (v, v)
    linarith only [hrSum, hzSum, hgSum, hgz, hfz, heq]
  have hIn (c : Fin N) (hc : c ∉ S) :=
    incoming_nonempty hConn S ⟨a, by simp [S]⟩ hG hc
  refine ⟨α, hα, potential_of_two_step S hG hIn d α p ?_⟩
  intro u c y hu hc huc hcy
  have hn : u ≠ c := fun he => hc (he ▸ hu)
  obtain ⟨v, huv, hSu⟩ : ∃ v, u ≠ v ∧ ({u, v} : Finset (Fin N)) = S := by
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact ⟨b, hab, rfl⟩
    · have he' := Finset.mem_singleton.mp he
      subst u
      exact ⟨a, hab.symm, hSwap⟩
  have hQu := hPart u c hu huc
  let z := (α u).parent v
  obtain ⟨_, _, hQz, _, hElse⟩ := bridge u v u huv hSu (Or.inl rfl)
  have hcz : c ≠ z := fun he => huv (hQu.symm.trans (he ▸ hQz))
  have hPar : (α u).parent c = u := (hElse c hc hn.symm hcz).trans hQu
  have hcu : G c u := hQu ▸ (hq c hc).1
  let T := rerootAlong (α u) huc hn
  let U := rerootAlong (α c) hcu hn.symm
  have hFwd := right_sum_reroot hu hc (α u) huc hn w
  change score T A + w (c, (α u).parent c) = score (α u) A at hFwd
  rw [hPar] at hFwd
  have hBack := score_reroot (α c) hcu hn.symm A
  have hZero : A (u, (α c).parent u) = 0 := by simp [A, rightScore, hu]
  have hW : A (c, u) = w (c, u) := by simp [A, rightScore, hc]
  change score U A + _ = _ + _ at hBack
  rw [hZero, hW] at hBack
  have hA : score T A = score (α c) A := by
    have h₁ := (hopt c T).1
    have h₂ := (hopt u U).1
    change score T A ≤ score (α c) A at h₁
    change score U A ≤ score (α u) A at h₂
    linarith only [h₁, h₂, hFwd, hBack]
  have hB := (hopt c T).2.1 hA
  have hmax : w (c, y) ≤ w (c, (α u).parent c) := by
    rw [hPar, ← hQu]
    by_cases he : y = Q c
    · rw [he]
    · exact ((hq c hc).2 y hcy he).le
  apply lex_two_step hu hc huc hn p shift hw hA hB hmax
  rw [hCount u v c huv hSu (Or.inr huc), hCount u v u huv hSu (Or.inl rfl)]
  have hfu : f u = 0 := by simp [f, rightScore, hu]
  have hfc : f c = t (u, u) := by simp [f, rightScore, hc, hQu, t, headBonus]
  have hty : headBonus a (c, y) = t (y, y) := rfl
  simp only [p, hfu, hfc, hty]
  ring_nf
  rfl

def shiftedData (a : Fin N) (d : Fin N × Fin N → ℝ) (x : ℝ) :=
  fun e => d e - x * headBonus a e
def rightGap (H : Fin N → Fin N → Prop) [DecidableRel H] (a b : Fin N)
    (d : Fin N × Fin N → ℝ) (k : ℝ) :=
  fun i => if H i a then if H i b then d (i,a) - d (i,b) else k else -k
def Maximizing (H : Fin N → Fin N → Prop) (w : Fin N × Fin N → ℝ) :=
  fun a b => H a b ∧ ∀ i, H a i → w (a,i) ≤ w (a,b)

theorem maximizing_iff_gap [DecidableRel G] {a b x : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hx : x ∉ ({a, b} : Finset (Fin N)))
    (hOut : G x a ∨ G x b) (d : Fin N × Fin N → ℝ) {K shift : ℝ}
    (hlo : -K < shift) (hhi : shift < K) :
    (Maximizing G (shiftedData a d shift) x a ↔ shift ≤ rightGap G a b d K x) ∧
      (Maximizing G (shiftedData a d shift) x b ↔ rightGap G a b d K x ≤ shift) := by
  let w := shiftedData a d shift
  have hwa : w (x, a) = d (x, a) - shift := by simp [w, shiftedData, headBonus]
  have hwb : w (x, b) = d (x, b) := by simp [w, shiftedData, headBonus, hab.symm]
  have hy (y : Fin N) (he : G x y) : y = a ∨ y = b := by
    simpa using not_not.mp (mt (hG x y he).mpr hx)
  have hA : Maximizing G w x a ↔ G x a ∧ (G x b → w (x, b) ≤ w (x, a)) := by
    refine ⟨fun h => ⟨h.1, h.2 b⟩, fun h => ⟨h.1, fun y he => ?_⟩⟩
    rcases hy y he with hya | hyb
    · subst y
      rfl
    · subst y
      exact h.2 he
  have hB : Maximizing G w x b ↔ G x b ∧ (G x a → w (x, a) ≤ w (x, b)) := by
    refine ⟨fun h => ⟨h.1, h.2 a⟩, fun h => ⟨h.1, fun y he => ?_⟩⟩
    rcases hy y he with hya | hyb
    · subst y
      exact h.2 he
    · subst y
      rfl
  change (_ ↔ _) ∧ (_ ↔ _)
  rw [hA, hB, hwa, hwb]
  rcases hOut with ha | hb
  · by_cases hb : G x b
    · simp only [ha, hb, rightGap, ite_true, true_and, true_implies]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · simp [ha, hb, rightGap, hhi.le, hhi.not_ge]
  · by_cases ha : G x a
    · simp only [ha, hb, rightGap, ite_true, true_and, true_implies]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · simp [ha, hb, rightGap, hlo.le, hlo.not_ge]

theorem twoLeft_saturated_of_maximizers [DecidableRel G]
    (a b : Fin N) (hab : a ≠ b) (hG : PureBipartite G {a, b})
    (hConn : ∀ x y, ReflTransGen G x y) (d : Fin N × Fin N → ℝ)
    (shift : ℝ) (hShift : 0 ≤ shift)
    (hbridge : (∃ z, G a z ∧ Maximizing G (shiftedData a d shift) z b) ∧
      (∃ z, G b z ∧ Maximizing G (shiftedData a d shift) z a))
    (hall : shift ≠ 0 → ∀ z, G a z → Maximizing G (shiftedData a d shift) z a) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let w := shiftedData a d shift
  have hs : S.Nonempty := ⟨a, by simp [S]⟩
  have hex (x : Fin N) : ∃ y, x ∉ S → Maximizing G w x y := by
    by_cases hx : x ∉ S
    · by_cases ha : Maximizing G w x a
      · exact ⟨a, fun _ => ha⟩
      · obtain ⟨y, hy, hymax⟩ := best_successor G w x (by
          obtain ⟨y, _, he⟩ := outgoing_nonempty hConn S hs hG hx
          exact ⟨y, he⟩)
        exact ⟨y, fun _ => ⟨hy, hymax⟩⟩
    · exact ⟨x, fun he => (hx he).elim⟩
  let Q (x : Fin N) := if Maximizing G w x a then a else (hex x).choose
  have hq (x : Fin N) (hx : x ∉ S) : Maximizing G w x (Q x) := by
    by_cases ha : Maximizing G w x a
    · simp [Q, ha]
    · simpa [Q, ha] using (hex x).choose_spec hx
  let M (x : Fin N) := w (x, Q x)
  have eqMax (x y : Fin N) (hx : x ∉ S) (hy : Maximizing G w x y) : w (x, y) = M x :=
    le_antisymm ((hq x hx).2 y hy.1) (hy.2 (Q x) (hq x hx).1)
  have hw (x y : Fin N) : d (x, y) = w (x, y) + shift * headBonus a (x, y) := by
    simp [w, shiftedData]
  refine twoLeft_maximizing a b hab hG hConn d shift hShift w hw M Q ?_ ?_ ?_ ?_ ?_
  · exact fun x y hx he => (hq x hx).2 y he
  · exact fun x hx => ⟨(hq x hx).1, rfl⟩
  · intro x hx he hm
    have ha : Maximizing G w x a := ⟨he, fun y hy => ((hq x hx).2 y hy).trans_eq hm.symm⟩
    simp [Q, ha]
  · intro h z hz
    have he : Maximizing G w z a := hall h z hz
    simp [Q, he]
  · obtain ⟨⟨z, hz, hb⟩, ⟨z', hz', ha⟩⟩ := hbridge
    exact ⟨⟨z, hz, hb.1, eqMax z b ((hG a z hz).mp (by simp)) hb⟩,
      ⟨z', hz', ha.1, eqMax z' a ((hG b z' hz').mp (by simp)) ha⟩⟩

theorem twoLeft_four_cases [DecidableRel G] (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let nbr (x : Fin N) := Finset.univ.filter (G x)
  obtain ⟨j, hj, hj'⟩ := two_step_exists hab.symm (by simpa [S, Finset.pair_comm] using hG) hConn
  obtain ⟨k, hk, hk'⟩ := two_step_exists hab hG hConn
  have haN : (nbr a).Nonempty := ⟨j, by simp [nbr, hj]⟩
  have hbN : (nbr b).Nonempty := ⟨k, by simp [nbr, hk]⟩
  -- The finite endpoints represent the two missing-arc infinities. Every
  -- shift chosen below lies strictly between these endpoints.
  let K := 1 + ∑ x : Fin N, |d (x, a) - d (x, b)|
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have habs (x : Fin N) : |d (x, a) - d (x, b)| < K := by
    have h := Finset.single_le_sum (f := fun x => |d (x, a) - d (x, b)|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    linarith only [h]
  let gap := rightGap G a b d K
  have loK (x : Fin N) (h : G x a) : -K < gap x := by
    by_cases hb : G x b <;>
      simp [gap, rightGap, h, hb, (abs_lt.mp (habs x)).1, neg_lt_self hK]
  have hiK (x : Fin N) (h : G x b) : gap x < K := by
    by_cases ha : G x a <;>
      simp [gap, rightGap, h, ha, (abs_lt.mp (habs x)).2, neg_lt_self hK]
  obtain ⟨l, hlm, hlow⟩ := Finset.exists_min_image (nbr a) gap haN
  obtain ⟨u, hum, hhigh⟩ := Finset.exists_max_image (nbr b) gap hbN
  let lower := gap l
  let upper := gap u
  have hl : G a l := (Finset.mem_filter.mp hlm).2
  have hu : G b u := (Finset.mem_filter.mp hum).2
  have hLower (x : Fin N) (h : G a x) : lower ≤ gap x := hlow x (by simp [nbr, h])
  have hUpper (x : Fin N) (h : G b x) : gap x ≤ upper := hhigh x (by simp [nbr, h])
  have hlK : lower < K := (hLower j hj).trans_lt (hiK j hj')
  have huK : -K < upper := (loK k hk').trans_le (hUpper k hk)
  have hout (x : Fin N) (hx : x ∉ S) : G x a ∨ G x b := by
    obtain ⟨y, hy, he⟩ := outgoing_nonempty hConn S ⟨a, by simp [S]⟩ hG hx
    rcases Finset.mem_insert.mp hy with h | h
    · exact Or.inl (h ▸ he)
    · exact Or.inr (Finset.mem_singleton.mp h ▸ he)
  have best (shift : ℝ) (h1 : -K < shift) (h2 : shift < K)
      (x : Fin N) (hx : x ∉ S) :=
    maximizing_iff_gap hab hG hx (hout x hx) d h1 h2
  have haS (x : Fin N) (h : G a x) : x ∉ S := (hG a x h).mp (by simp)
  have hbS (x : Fin N) (h : G b x) : x ∉ S := (hG b x h).mp (by simp)
  by_cases hOverlap : lower ≤ upper
  · by_cases hpos : 0 < lower
    · -- The positive endpoint, with the first left vertex preferred at ties.
      have hm := best lower (by linarith only [hK, hpos]) hlK
      exact twoLeft_saturated_of_maximizers a b hab hG hConn d lower hpos.le
        ⟨⟨l, hl, (hm l (haS l hl)).2.mpr le_rfl⟩,
          ⟨u, hu, (hm u (hbS u hu)).1.mpr hOverlap⟩⟩
        (fun _ x hx => (hm x (haS x hx)).1.mpr (hLower x hx))
    · by_cases hneg : upper < 0
      · -- Relabel the two vertices to apply the positive-endpoint argument.
        have hSwap : ({b, a} : Finset (Fin N)) = S := Finset.pair_comm _ _
        have hGb : PureBipartite G {b, a} := hSwap.symm ▸ hG
        have hbK : -upper < K := by linarith only [huK]
        have hbK' : -K < -upper := by linarith only [hneg, hK]
        have hg (x : Fin N) (hx : x ∉ S) : rightGap G b a d K x = -gap x := by
          rcases hout x hx with ha | hb
          · by_cases hb : G x b <;> simp [gap, rightGap, ha, hb]
          · by_cases ha : G x a <;> simp [gap, rightGap, ha, hb]
        have hm (x : Fin N) (hx : x ∉ S) :=
          maximizing_iff_gap hab.symm hGb (hSwap.symm ▸ hx) ((hout x hx).symm) d hbK' hbK
        have h₁ : Maximizing G (shiftedData b d (-upper)) u a := by
          apply (hm u (hbS u hu)).2.mpr
          rw [hg u (hbS u hu)]
        have h₂ : Maximizing G (shiftedData b d (-upper)) l b := by
          apply (hm l (haS l hl)).1.mpr
          rw [hg l (haS l hl)]
          exact neg_le_neg hOverlap
        have hAll (x : Fin N) (hx : G b x) : Maximizing G (shiftedData b d (-upper)) x b := by
          apply (hm x (hbS x hx)).1.mpr
          rw [hg x (hbS x hx)]
          exact neg_le_neg (hUpper x hx)
        simpa only [hSwap] using twoLeft_saturated_of_maximizers b a hab.symm hGb hConn d
          (-upper) (by linarith only [hneg]) ⟨⟨u, hu, h₁⟩, ⟨l, hl, h₂⟩⟩
          (fun _ => hAll)
      · -- Zero shift. Both bridges attain the primary maximum.
        have hm := best 0 (by linarith only [hK]) hK
        exact twoLeft_saturated_of_maximizers a b hab hG hConn d 0 le_rfl
          ⟨⟨l, hl, (hm l (haS l hl)).2.mpr (le_of_not_gt hpos)⟩,
            ⟨u, hu, (hm u (hbS u hu)).1.mpr (le_of_not_gt hneg)⟩⟩
          (fun h => (h rfl).elim)
  · -- Between disjoint thresholds, each right vertex has a unique preferred side.
    let shift := (lower + upper) / 2
    have hMid₁ : upper < shift := by dsimp [shift]; linarith only [lt_of_not_ge hOverlap]
    have hMid₂ : shift < lower := by dsimp [shift]; linarith only [lt_of_not_ge hOverlap]
    have hm := best shift (huK.trans hMid₁) (hMid₂.trans hlK)
    let w := shiftedData a d shift
    let Q (x : Fin N) := if shift < gap x then a else b
    have hPa (x : Fin N) (hx : G a x) : shift < gap x := hMid₂.trans_le (hLower x hx)
    have hPb (x : Fin N) (hx : G b x) : gap x < shift := (hUpper x hx).trans_lt hMid₁
    have hw (x y : Fin N) : d (x, y) = w (x, y) + shift * headBonus a (x, y) := by
      simp [w, shiftedData]
    refine twoLeft_separated a b hab hG hConn d shift w hw Q ?_ ?_
    · intro x hx
      obtain ⟨y, hy, he⟩ := incoming_nonempty hConn S ⟨a, by simp [S]⟩ hG hx
      have hne : shift ≠ gap x := by
        rcases Finset.mem_insert.mp hy with h | h
        · subst y
          exact (hPa x he).ne
        · have he' := Finset.mem_singleton.mp h
          subst y
          exact (hPb x he).ne'
      have hmax : Maximizing G w x (Q x) := by
        by_cases H : shift < gap x
        · simpa [Q, H] using (hm x hx).1.mpr H.le
        · simpa [Q, H] using (hm x hx).2.mpr (le_of_not_gt H)
      refine ⟨hmax.1, fun y hy hyQ => lt_of_le_of_ne (hmax.2 y hy) ?_⟩
      intro he
      have hyMax : Maximizing G w x y := ⟨hy, fun z hz => he ▸ hmax.2 z hz⟩
      have hys : y = a ∨ y = b := by simpa using not_not.mp (mt (hG x y hy).mpr hx)
      rcases hys with rfl | rfl
      · have hgt := lt_of_le_of_ne ((hm x hx).1.mp hyMax) hne
        change shift < gap x at hgt
        exact hyQ (by simp [Q, hgt])
      · have hlt := lt_of_le_of_ne ((hm x hx).2.mp hyMax) hne.symm
        change gap x < shift at hlt
        exact hyQ (by simp [Q, hlt.not_gt])
    · intro x y hx he
      rcases Finset.mem_insert.mp hx with h | h
      · subst x
        simp [Q, hPa y he]
      · have he' := Finset.mem_singleton.mp h
        subst x
        simp [Q, (hPb y he).not_gt]

theorem pureBipartite_compl {S : Finset (Fin N)} (hG : PureBipartite G S) :
    PureBipartite G Sᶜ := by
  intro a b he
  simpa using (not_congr (hG a b he))

theorem potential_compl_neg {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ}
    {α : Profile G} {ψ : Fin N → ℝ}
    (h : BinaryCutPotential G Sᶜ (fun e => -d e) α ψ) :
    BinaryCutPotential G S d α ψ := by
  intro a b he
  have hneg : totalData (fun e => -d e) α a = -totalData d α a := by
    simp only [totalData, mul_neg, Finset.sum_neg_distrib]
  have h' := h a b he
  rw [hneg] at h'
  change ψ a - ψ b ≤ (cutIndicator S a - cutIndicator S b) * _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [cutIndicator, ha, hb] at h' ⊢ <;> linarith only [h']

theorem bipartite_minSideTwo_potential [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N))
    (hG : PureBipartite G S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  rcases hTwo with h | h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    exact twoLeft_four_cases a b hab hG hConn d
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    obtain ⟨α, hα, ψ, hψ⟩ := twoLeft_four_cases (G := G) a b hab
      (he ▸ pureBipartite_compl hG) hConn (fun e => -d e)
    exact ⟨α, hα, ψ, potential_compl_neg (he.symm ▸ hψ)⟩

/-- A pure bipartite cut with a two-vertex side has one dominant family and an
edgewise potential for every positive rate vector. -/
theorem bipartite_minSideTwo_conjectureC_all_N [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (_hS : S.Nonempty) (_hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧
      (∃ ψ, BinaryCutPotential G S d α ψ) ∧ BinaryCutBound G S d α := by
  obtain ⟨α, hα, ψ, hψ⟩ := bipartite_minSideTwo_potential hConn S hG hTwo d
  exact ⟨α, hα, ⟨ψ, hψ⟩, binaryCutBound_of_potential hα hψ⟩

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
