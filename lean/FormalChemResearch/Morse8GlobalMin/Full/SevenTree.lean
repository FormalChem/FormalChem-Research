module

public import FormalChemResearch.Morse8GlobalMin.Full.Seven
public import FormalChemResearch.Morse8GlobalMin.Full.ClusterChart

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
open scoped Classical
set_option maxHeartbeats 2200000

theorem seven_star31 (X : Septet) (h : SevenCase 31 X) : False := by
  have hi : indexedGraph 7 31 ⊆ incidentPairs {0} := by decide +kernel
  have hw : indexedGraph 7 31 ⊆ weakIncidentPairs (morsePair 3) X {0} (2/5) := by
    intro e he
    refine Finset.mem_filter.mpr ⟨hi he,?_⟩
    rw [← h.graph_eq] at he
    exact (Finset.mem_filter.mp he).2.2
  have hb := vertex_deletion_energy_lower_bound _ X {0} (2/5) _
    (fun r _ => morsePair_ge_neg_one 3 r) h.minimum.1 (by norm_num)
    (six_rank_floor.restrict X _ (by simp)) 5
    (le_trans (by decide +kernel) (Finset.card_le_card hw))
  rw [incident_pairs_card,Finset.card_singleton] at hb
  have hx := hb.trans h.cap
  norm_num [retainedFloor,Nat.choose] at hx

abbrev Edge7 := EdgePair 7
noncomputable def q7 (X : Septet) (e : Edge7) := sqDist X e.1 e.2

def SevenOrdered (X : Septet) :=
  q7 X (0,3) ≤ q7 X (0,4) ∧ q7 X (1,2) ≤ q7 X (0,4) ∧
  q7 X (1,4) ≤ q7 X (0,4) ∧ q7 X (2,3) ≤ q7 X (0,4) ∧
  q7 X (1,4) ≤ q7 X (0,3) ∧ q7 X (1,6) ≤ q7 X (1,5)

theorem seven_perm {m : ℕ} (p : Equiv.Perm (Fin 7)) (X : Septet) (h : SevenCase m X)
    (hp : (indexedGraph 7 m).image (rename p.symm) = indexedGraph 7 m) :
    SevenCase m (relabel p X) ∧ E7 (relabel p X) = E7 X := by
  have he : congruent X (relabel p X) := by
    refine ⟨p,⟨1,0⟩,?_⟩
    ext i j
    simp [RigidMotion.act,GeneralRigidityUniqueness.translate]
  have hm := (congruent_globalMinimizer (cluster_invariant 7) he).mp h.minimum
  have eq := (cluster_invariant 7 X _ he).symm
  refine ⟨⟨hm,global_minimizer_stationary hm (cluster_differentiable _ hm.1),
    eq.trans_le h.cap,?_⟩,eq⟩
  rw [← Equiv.symm_symm p,seven_relabel,h.graph_eq,hp]

def SevenMove (w v : ℕ) (e f : Edge7) (fixed : List Edge7) :=
  let p := vertex (N := 7) w
  let q := vertex (N := 7) v
  decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧
    (indexedGraph 7 2380).image (rename q) = indexedGraph 7 2380 ∧
    rename p e = f ∧ ∀ k ∈ fixed, rename p k = k)

theorem q7_move (p : Equiv.Perm (Fin 7)) (X : Septet) (e : Edge7) :
    q7 (relabel p X) e = q7 X (rename p e) := by
  rcases le_total (p e.1) (p e.2) with h|h
  · simp [q7,rename,min_eq_left h,max_eq_right h,sqDist,relabel]
  · simp only [q7,rename,min_eq_right h,max_eq_left h,sqDist,relabel,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem seven_ordered (X : Septet) (h : SevenCase 2380 X) :
    ∃ Y, SevenCase 2380 Y ∧ E7 Y = E7 X ∧ SevenOrdered Y := by
  let S := (Finset.univ.image fun p : Equiv.Perm (Fin 7) => relabel p X).filter
    fun Z => SevenCase 2380 Z ∧ E7 Z = E7 X
  have hx : X ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨Equiv.refl _,Finset.mem_univ _,rfl⟩,h,rfl⟩
  obtain ⟨A,ha,hmax⟩ := Finset.exists_max_image S (fun Z => q7 Z (0,4)) ⟨_,hx⟩
  let T := S.filter fun Z => q7 Z (0,4) = q7 A (0,4)
  obtain ⟨B,hb,hnext⟩ := Finset.exists_max_image T (fun Z => q7 Z (0,3))
    ⟨A,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  let U := T.filter fun Z => q7 Z (0,3) = q7 B (0,3)
  obtain ⟨Y,hy,hlast⟩ := Finset.exists_max_image U (fun Z => q7 Z (1,5))
    ⟨B,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨ht,hb'⟩ := Finset.mem_filter.mp hy
  obtain ⟨hs,ha'⟩ := Finset.mem_filter.mp ht
  obtain ⟨hp,hY,he⟩ := Finset.mem_filter.mp hs
  have move (w v : ℕ) (e f : Edge7) (fixed : List Edge7)
      (ok : SevenMove w v e f fixed = true) :
      ∃ Z ∈ S, q7 Z e = q7 Y f ∧ ∀ k ∈ fixed, q7 Z k = q7 Y k := by
    obtain ⟨hi,hg,hr,hk⟩ := of_decide_eq_true ok
    let p : Equiv.Perm (Fin 7) := ⟨vertex w,vertex v,fun i => (hi i).2,fun i => (hi i).1⟩
    obtain ⟨hz,heq⟩ := seven_perm p Y hY hg
    refine ⟨relabel p Y,Finset.mem_filter.mpr ⟨?_,hz,heq.trans he⟩,
      (q7_move p Y e).trans (congrArg _ hr),fun k h' => (q7_move p Y k).trans (congrArg _ (hk k h'))⟩
    obtain ⟨r,_,hr'⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨p.trans r,Finset.mem_univ _,by rw [← hr']; rfl⟩
  have top (w v : ℕ) (f : Edge7) (ok : SevenMove w v (0,4) f [] = true) :
      q7 Y f ≤ q7 Y (0,4) := by
    obtain ⟨Z,hz,hq,_⟩ := move _ _ _ _ _ ok
    exact hq.symm.trans_le ((hmax Z hz).trans_eq ha'.symm)
  refine ⟨Y,hY,he,top 1751120 1751120 _ (by decide +kernel),
    top 1746969 1749762 _ (by decide +kernel),top 1754305 1754305 _ (by decide +kernel),
    top 1749762 1746969 _ (by decide +kernel),?_,?_⟩
  · obtain ⟨Z,hz,hq,hf⟩ := move 1737372 1737372 (0,3) (1,4) [(0,4)] (by decide +kernel)
    have hm : Z ∈ T := Finset.mem_filter.mpr ⟨hz,(hf _ List.mem_cons_self).trans ha'⟩
    exact hq.symm.trans_le ((hnext Z hm).trans_eq hb'.symm)
  · obtain ⟨Z,hz,hq,hf⟩ := move 1525384 1525384 (1,5) (1,6) [(0,4),(0,3)] (by decide +kernel)
    have hm : Z ∈ T := Finset.mem_filter.mpr ⟨hz,(hf _ List.mem_cons_self).trans ha'⟩
    have hn : Z ∈ U := Finset.mem_filter.mpr ⟨hm,(hf _ (by decide)).trans hb'⟩
    exact hq.symm.trans_le (hlast Z hn)

/-- Terminal codes 0, 1 and 2 are Farkas, distance and localization. -/
abbrev SevenEnd := Fin 3
abbrev SevenTree := BinaryTree ((Edge7 × ℚ) ⊕ (ℕ × SevenEnd))

def SevenTree.leaf (i : ℕ) (k : SevenEnd) : SevenTree :=
  .node (.inr (i,k)) .nil .nil

def SevenTree.branch (e : Edge7) (c : ℚ) (l r : SevenTree) : SevenTree :=
  .node (.inl (e,c)) l r

noncomputable def SevenTree.complete : SevenTree → Bool
  | .nil => false
  | .node (.inr _) l r => decide (l = .nil ∧ r = .nil)
  | .node (.inl _) l r => SevenTree.complete l && SevenTree.complete r

inductive SevenRoute (X : Septet) : SevenTree → ℕ → SevenEnd → Prop
  | leaf (i k) : SevenRoute X (.leaf i k) i k
  | left {e} {c : ℚ} {l r i k} (h : q7 X e ≤ (c:ℝ)) (tail : SevenRoute X l i k) :
      SevenRoute X (.branch e c l r) i k
  | right {e} {c : ℚ} {l r i k} (h : (c:ℝ) ≤ q7 X e) (tail : SevenRoute X r i k) :
      SevenRoute X (.branch e c l r) i k

theorem seven_route (t : SevenTree) (ok : t.complete = true) (X : Septet) :
    ∃ i k, SevenRoute X t i k := by
  induction t with
  | nil => contradiction
  | node v l r il ir =>
    rcases v with ⟨e,c⟩|⟨i,k⟩
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
      rcases le_total (q7 X e) (c:ℝ) with h|h
      · obtain ⟨i,k,hi⟩ := il hl
        exact ⟨i,k,.left h hi⟩
      · obtain ⟨i,k,hi⟩ := ir hr
        exact ⟨i,k,.right h hi⟩
    · obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
      exact ⟨i,k,.leaf i k⟩

def SevenLeafGoal (b : SmallChart 7) (X : Septet) (k : SevenEnd) :=
  k = 2 ∧ ∃ Y, congruent X Y ∧ b.fits Y

def SevenLeaves (t : SevenTree) (b : SmallChart 7) :=
  ∀ X, SevenCase 2380 X → SevenOrdered X →
    ∀ i k, SevenRoute X t i k → SevenLeafGoal b X k

theorem seven_candidate {b : SmallChart 7} {t : SevenTree}
    (ok : t.complete = true) (hc : ∀ X, b.fits X → (retainedFloor 1:ℝ) ≤ E7 X) (leaves : SevenLeaves t b)
    (X : Septet) (h : SevenCase 2380 X) : (retainedFloor 1:ℝ) ≤ E7 X := by
  obtain ⟨Y,hY,he,ho⟩ := seven_ordered X h
  obtain ⟨i,k,hr⟩ := seven_route t ok Y
  obtain ⟨_,Z,hz,hb⟩ := leaves Y hY ho i k hr
  rw [← he]
  exact (hc Z hb).trans_eq (cluster_invariant 7 Y Z hz).symm

end Morse8
