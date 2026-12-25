module

public import FormalChemResearch.Morse8GlobalMin.Full.Stress
public import FormalChemResearch.Morse8GlobalMin.Full.Forces

@[expose] public section


/-! Physical witnesses for projected cells. The orbit choices depend on
the configuration. Every right branch retains its maximum comparisons
under all permutations fixing the chosen edge. Bounds from the parent
dual and numerical leaf inequalities still need separate certificates. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
open scoped Matrix
set_option maxHeartbeats 1000000

noncomputable def contrast (X : Shape) (o i j : Fin 8) :=
  sqDist X o i + sqDist X o j - sqDist X i j

theorem contrast_eq (X : Shape) (o i j : Fin 8) :
    contrast X o i j = ∑ a, 2*(X o a-X i a)*(X o a-X j a) := by
  simp only [contrast,sqDist,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mixed_minor_zero (X : Shape) (o : Fin 8) (r c : Fin 4 → Fin 8) (scale : ℝ) :
    (Matrix.of fun i j => scale*contrast X o (r i) (c j)).det = 0 := by
  let L := Matrix.of fun i a => scale*(2*(X o a-X (r i) a))
  let R := Matrix.of fun a j => X o a-X (c j) a
  have h : (Matrix.of fun i j => scale*contrast X o (r i) (c j)) = L*R := by
    ext i j
    simp only [L,R,Matrix.of_apply,Matrix.mul_apply,contrast_eq,Finset.mul_sum,mul_assoc]
  rw [h]
  by_contra hn
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hn] at hr
  norm_num at hr

theorem gram_psd_rank (X : Points 3 8) :
    (centeredGram X).PosSemidef ∧ (centeredGram X).rank ≤ 3 := by
  rw [← gram_center,gram]
  constructor
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (center X)
  · exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (center X).rank_le_card_width)

theorem projected_force (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    (i k : Fin 8) :
    ∑ j, gamma X i j * contrast X i j k = 0 := by
  have hz := (stationary_iff_loads X hf).mp hs
  have h (j : Fin 8) : gamma X i j * contrast X i j k =
      ∑ a, (gamma X i j*(X i a-X j a))*(2*(X i a-X k a)) := by
    rw [contrast_eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_mul]
  change loads X i a * _ = _
  rw [hz,zero_mul]

structure Physical (m : ℕ) (X : Shape) : Prop where
  free : CollisionFree X
  stationary : Stationary E X
  cap : E X ≤ target
  separated : Separated X
  graph_eq : weak X = graph m

abbrev Perm := Equiv.Perm (Fin 8)
def preserves (m : ℕ) (fixed : Finset Pair) (p : Perm) : Prop :=
  (graph m).image (rename p.symm) = graph m ∧
  ∀ e ∈ fixed, rename p e = rename id e

private theorem rename_comp (p q : Fin 8 → Fin 8) (e : Pair) :
    rename q (rename p e) = rename (q ∘ p) e := by
  rcases le_total (p e.1) (p e.2) with h|h
  · simp [rename,min_eq_left h,max_eq_right h]
  · simp [rename,min_eq_right h,max_eq_left h,min_comm,max_comm]

private theorem preserves_id (m : ℕ) (fixed : Finset Pair) : preserves m fixed (Equiv.refl _) := by
  refine ⟨Finset.image_congr ?_ |>.trans Finset.image_id,fun _ _ => rfl⟩
  intro e he
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.le
  simp [rename,min_eq_left h,max_eq_right h]

private theorem preserves_comp {m : ℕ} {fixed : Finset Pair} {p q : Perm}
    (hp : preserves m fixed p) (hq : preserves m fixed q) : preserves m fixed (q.trans p) := by
  constructor
  · have hh := congrArg (Finset.image (rename q.symm)) hp.1
    rw [Finset.image_image,hq.1] at hh
    simp only [Function.comp_def,rename_comp] at hh
    exact hh
  · intro e he
    change rename (p ∘ q) e = _
    rw [← rename_comp,hq.2 e he,rename_comp,Function.comp_id,hp.2 e he]

theorem physical_relabel {m : ℕ} {fixed : Finset Pair} {p : Perm}
    (hp : preserves m fixed p) {X : Shape} (h : Physical m X) :
    Physical m (relabel p X) ∧ E (relabel p X) = E X := by
  have hr : congruent X (relabel p X) := by
    refine ⟨p,⟨1,0⟩,?_⟩
    ext i j
    simp [RigidMotion.act,GeneralRigidityUniqueness.translate]
  have he := (invariant _ _ hr).symm
  have hf : CollisionFree (relabel p X) := fun _ _ hn => h.free _ _ (p.injective.ne hn)
  refine ⟨⟨hf,?_,he.trans_le h.cap,fun _ _ hn => h.separated _ _ (p.injective.ne hn),?_⟩,he⟩
  · apply (stationary_iff_loads _ hf).mpr
    intro i a
    exact (Equiv.sum_comp p (fun j => gamma X (p i) j * (X (p i) a-X j a))).trans
      ((stationary_iff_loads X h.free).mp h.stationary (p i) a)
  · exact (relabel_weak p.symm X).trans (by rw [h.graph_eq,hp.1])

noncomputable def edgeValue (X : Shape) (e : Pair) := sqDist X e.1 e.2

private theorem edge_action (X : Shape) (p : Perm) (e : Pair) :
    edgeValue (relabel p X) e = edgeValue X (rename p e) := by
  rcases le_total (p e.1) (p e.2) with h|h
  · simp [edgeValue,rename,min_eq_left h,max_eq_right h,sqDist,relabel]
  · simp only [edgeValue,rename,min_eq_right h,max_eq_left h,sqDist,relabel,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem physical_split {m : ℕ} {X : Shape} (h : Physical m X)
    (fixed : Finset Pair) (e : Pair) (c : ℝ) :
    (∀ p, preserves m fixed p → edgeValue (relabel p X) e ≤ c) ∨
    ∃ p, preserves m fixed p ∧ Physical m (relabel p X) ∧ E (relabel p X) = E X ∧
      (∀ f ∈ fixed, edgeValue (relabel p X) f = edgeValue X f) ∧
      c ≤ edgeValue (relabel p X) e ∧
      ∀ q, preserves m fixed q →
        edgeValue (relabel q (relabel p X)) e ≤ edgeValue (relabel p X) e := by
  classical
  let S := Finset.univ.filter (preserves m fixed)
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S (fun p => edgeValue (relabel p X) e)
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,preserves_id _ _⟩⟩
  have ha := (Finset.mem_filter.mp hp).2
  rcases le_total (edgeValue (relabel p X) e) c with hl|hr
  · exact Or.inl fun q hq => (hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)).trans hl
  obtain ⟨hy,he⟩ := physical_relabel ha h
  refine Or.inr ⟨p,ha,hy,he,?_,hr,fun q hq => ?_⟩
  · intro f hf
    rw [edge_action,ha.2 f hf]
    exact (edge_action X (Equiv.refl _) f).symm
  · exact hmax (q.trans p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,preserves_comp ha hq⟩)

end Morse8

namespace Morse8

def edgeList : Fin 28 → Pair :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
    (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),
    (3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

theorem edgeList_valid : ∀ i, edgeIndex (edgeList i) = i.val ∧
    edgeList i ∈ GeneralSoundnessKernel.unorderedPairs 8 := by decide +kernel

def axisEdge (w : Pivot) := edgeList (Fin.ofNat 28 (w.word%32))

theorem axisEdge_index (w : Pivot) (h : w.valid = true) : edgeIndex (axisEdge w) = w.word%32 :=
  (edgeList_valid _).1.trans (Nat.mod_eq_of_lt (of_decide_eq_true h).1)

abbrev Outcome := Option ℚ

/-- The heap index identifies a terminal in the archive. At a maximum
split the next physical configuration is recorded modulo the stabilizer. -/
inductive Route (m : ℕ) : Projected → Finset Pair → ℕ → Shape → ℕ → Shape → Outcome → Prop
  | empty (f i X) : Route m .nil f i X i X none
  | lower (f i X n d) : Route m (Projected.lower n d) f i X i X (some ((n:ℚ)/d))
  | left {f i X j Y v} {w : Pivot} {l r}
      (small : ∀ p, preserves m f p → edgeValue (GeneralRigidityUniqueness.relabel p X)
        (axisEdge w) ≤ cut w.word)
      (tail : Route m l f (2*i+1) X j Y v) : Route m (Projected.branch w l r) f i X j Y v
  | right {f i X j Y v} {w : Pivot} {l r} (p : Perm)
      (ok : preserves m f p)
      (large : (cut w.word:ℝ) ≤ edgeValue (GeneralRigidityUniqueness.relabel p X) (axisEdge w))
      (greatest : ∀ q, preserves m f q → edgeValue
        (GeneralRigidityUniqueness.relabel q (GeneralRigidityUniqueness.relabel p X)) (axisEdge w) ≤
        edgeValue (GeneralRigidityUniqueness.relabel p X) (axisEdge w))
      (tail : Route m r (insert (axisEdge w) f) (2*i+2)
        (GeneralRigidityUniqueness.relabel p X) j Y v) :
      Route m (Projected.branch w l r) f i X j Y v

def atLeaf (v : Outcome) : Prop := ∀ q, v = some q → target < q

theorem physical_route {m : ℕ} {X : Shape} (h : Physical m X) (t : Projected)
    (ok : t.check = true) (f : Finset Pair) (i : ℕ) :
    ∃ j Y v, Route m t f i X j Y v ∧ Physical m Y ∧ E Y = E X ∧ atLeaf v := by
  induction t generalizing X f i with
  | nil => exact ⟨_,_,_,.empty f i X,h,rfl,fun _ h => by contradiction⟩
  | node val l r il ir =>
    rcases val with w | ⟨n,d⟩
    · simp only [Projected.check,Bool.and_eq_true] at ok
      rcases physical_split h f (axisEdge w) (cut w.word) with le | ⟨p,hp,hy,he,_,hl,hm⟩
      · obtain ⟨j,Y,v,hr,hY,hE,hv⟩ := il h ok.1.2 f (2*i+1)
        exact ⟨j,Y,v,.left le hr,hY,hE,hv⟩
      · obtain ⟨j,Y,v,hr,hY,hE,hv⟩ := ir hy ok.2 (insert (axisEdge w) f) (2*i+2)
        exact ⟨j,Y,v,.right p hp hl hm hr,hY,hE.trans he,hv⟩
    · simp only [Projected.check,decide_eq_true_eq] at ok
      obtain ⟨rfl,rfl,_,ht⟩ := ok
      exact ⟨_,_,_,.lower f i X n d,h,rfl,fun q hq => (Option.some.inj hq) ▸ ht⟩

end Morse8

namespace Morse8
open GeneralRigidityUniqueness

/-- The terminal representative differs by a permutation in the stabilizer
of every fixed edge at the current node. -/
theorem Route.endpoint {m : ℕ} {t : Projected} {f : Finset Pair} {i j : ℕ}
    {X Y : Shape} {v : Outcome} (h : Route m t f i X j Y v) :
    ∃ p, preserves m f p ∧ Y = relabel p X := by
  induction h with
  | empty | lower => exact ⟨Equiv.refl _,preserves_id _ _,rfl⟩
  | left _ _ ih => exact ih
  | right p hp _ _ _ ih =>
    obtain ⟨q,hq,rfl⟩ := ih
    exact ⟨q.trans p,preserves_comp hp ⟨hq.1,fun e he =>
      hq.2 e (Finset.mem_insert_of_mem he)⟩,rfl⟩

def OrbitUpper (m : ℕ) (f : Finset Pair) (w : Pivot) (Y : Shape) :=
  ∀ p, preserves m f p → edgeValue (relabel p Y) (axisEdge w) ≤ (cut w.word:ℝ)

theorem OrbitUpper.transport {m : ℕ} {t : Projected} {f : Finset Pair} {i j : ℕ}
    {X Y : Shape} {v : Outcome} {w : Pivot} (small : OrbitUpper m f w X)
    (h : Route m t f i X j Y v) : OrbitUpper m f w Y := by
  obtain ⟨p,hp,rfl⟩ := h.endpoint
  exact fun q hq => small (q.trans p) (preserves_comp hp hq)

theorem Route.fixed_value {m : ℕ} {t : Projected} {f : Finset Pair} {i j : ℕ}
    {X Y : Shape} {v : Outcome} (h : Route m t f i X j Y v) (e : Pair) (he : e ∈ f) :
    edgeValue Y e = edgeValue X e := by
  obtain ⟨p,hp,rfl⟩ := h.endpoint
  rw [edge_action,hp.2 e he]
  exact (edge_action X (Equiv.refl _) e).symm

def orbitMove (m : ℕ) (f : Finset Pair) (w : Pivot) (e : Pair) (a b : ℕ) :=
  let p := vertex (N := 8) a
  let q := vertex (N := 8) b
  decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧ (graph m).image (rename q) = graph m ∧
    (∀ u ∈ f, rename p u = rename id u) ∧ rename p (axisEdge w) = e)

theorem OrbitUpper.get {m : ℕ} {f : Finset Pair} {w : Pivot} {Y : Shape}
    (small : OrbitUpper m f w Y) (e : Pair) (a b : ℕ)
    (ok : orbitMove m f w e a b = true) : edgeValue Y e ≤ (cut w.word:ℝ) := by
  obtain ⟨hi,hg,hf,he⟩ := of_decide_eq_true ok
  let p : Perm := ⟨vertex a,vertex b,fun i => (hi i).2,fun i => (hi i).1⟩
  have h := small p ⟨hg,hf⟩
  rwa [edge_action,show rename p (axisEdge w) = e from he] at h

end Morse8
