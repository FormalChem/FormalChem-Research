import Stage8Universal.Core.Partition
import Stage8Universal.Analytic.Residuals
import Stage8Universal.Analytic.Charts

noncomputable section
namespace Stage8Universal.Bernstein
open Stage8Universal.Core Profile
set_option maxHeartbeats 1500000

theorem grid_cover {xs : List Interval} {a : ℕ} (h : contiguous a xs = true)
    (hne : xs ≠ []) {x : ℝ} (hl : a ≤ x*Q) (hu : x*Q ≤ Q) :
    ∃ i ∈ xs, ∃ z ∈ Set.Icc (0:ℝ) 1, pos i.1 i.2 z = x := by
  induction xs generalizing a with
  | nil => contradiction
  | cons i xs ih =>
    rcases i with ⟨l,r⟩
    simp only [contiguous, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hr⟩,ht⟩ := h
    rcases le_or_gt (x*Q) (r:ℝ) with h|h
    · have hp : 0 < (r:ℝ)-a := sub_pos.mpr (by exact_mod_cast hr)
      refine ⟨(a,r),List.mem_cons_self,(x*Q-a)/(r-a),⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
        (div_le_one hp).mpr (by linarith)⟩,?_⟩
      have hq : (0:ℝ) < Q := by norm_num [Q]
      simp only [pos]
      field_simp
      ring
    have ne : xs ≠ [] := by
      intro e
      subst xs
      simp only [contiguous, beq_iff_eq] at ht
      rw [ht] at h
      exact h.not_ge hu
    obtain ⟨j,hj,hz⟩ := ih ht ne h.le
    exact ⟨j,List.mem_cons_of_mem _ hj,hz⟩

def Local (P : Bool → ℝ → ℝ → ℝ → Prop) (n : ℕ) (b : Box) (a : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    P b.inv (pos b.r b.t x) (pos b.u b.v y) (surface (n+2) (n+1) x y a)

def Leaves (P : Method → Bool → ℝ → ℝ → ℝ → Prop) (n : ℕ) :
    Tree → Box → Table → Prop
  | .leaf m, b, a => Local (P m) n b a
  | .fork v l r, b, a =>
    Leaves P n l (b.child v false) (Core.split n a v false) ∧
    Leaves P n r (b.child v true) (Core.split n a v true)

theorem tree_cover {P : Method → Bool → ℝ → ℝ → ℝ → Prop}
    {R : Bool → ℝ → ℝ → ℝ → Prop} {n : ℕ} {t : Tree} {b : Box} {a : Table}
    (hP : ∀ m v x y z, P m v x y z → R v x y z)
    (mono : ∀ v x y z z', z ≤ z' → R v x y z → R v x y z')
    (hv : t.valid b = true) (h : Leaves P n t b a) : Local R n b a := by
  induction t generalizing b a with
  | leaf m =>
    rw [Leaves] at h
    exact fun x hx y hy => hP m _ _ _ _ (h x hx y hy)
  | fork v l r il ir =>
    simp only [Tree.valid, Bool.and_eq_true, Box.even, beq_iff_eq] at hv
    rw [Leaves] at h
    have hc (s : Bool) : Local R n (b.child v s) (Core.split n a v s) := by
      cases s
      · exact il hv.1.2 h.1
      · exact ir hv.2 h.2
    intro x hx y hy
    cases v with
    | false =>
      obtain ⟨s,z,hz,rfl⟩ := half_cover hx
      have hs := hc s z hz y hy
      simp only [Box.child, Bool.false_eq_true, ↓reduceIte] at hs
      rw [midpoint_coordinate _ _ hv.1.1] at hs
      exact mono _ _ _ _ _ (split_table n a false s hz hy) hs
    | true =>
      obtain ⟨s,z,hz,rfl⟩ := half_cover hy
      have hs := hc s x hx z hz
      simp only [Box.child, ↓reduceIte] at hs
      rw [midpoint_coordinate _ _ hv.1.1] at hs
      exact mono _ _ _ _ _ (split_table n a true s hx hz) hs

def OnChart (T : ℕ) (inv : Bool) (r u : ℝ) :=
  r ∈ Set.Ico (0:ℝ) 1 ∧ u ∈ Set.Ioc (0:ℝ) 1 ∧
    (if inv then (1+r)*u else (1+r)/u) ≤ node T

def contribution (M : ℝ) (ps : List Piece) (r w : ℝ) :=
  (1-r^2)*((1-r)^3*H M 0 ps ((1+r)/w) + (1+r)^3*H M 0 ps ((1-r)/w))/(2*w^3)

def Paid (M : ℝ) (ps : List Piece) (T : ℕ) (inv : Bool) (r u z : ℝ) :=
  OnChart T inv r u →
    0 ≤ z + B*(if inv then u else 1)*contribution M ps r (if inv then u⁻¹ else u)

theorem paid_mono (M : ℝ) (ps : List Piece) (T : ℕ) (v : Bool) (r u z z' : ℝ)
    (hz : z ≤ z') (h : Paid M ps T v r u z) : Paid M ps T v r u z' :=
  fun hd => (h hd).trans (add_le_add_left hz _)

def KernelUpper (G : ℝ → ℝ → ℝ) (n err T : ℕ) (b : Box) (g : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    let r := pos b.r b.t x
    let u := pos b.u b.v y
    let w := if b.inv then u⁻¹ else u
    OnChart T b.inv r u →
      B * G (w/(3*(1-r))) (w/(3*(1+r))) ≤ surface n n x y g + err

theorem root_bound {G : ℝ → ℝ → ℝ} {M : ℝ} {ps : List Piece} {n err T : ℕ}
    {b : Box} {g : Table} (hG : KernelUpper G n err T b g)
    (hl : Local (Paid M ps T) n b (base n err b g))
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hd : OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y)) :
    let r := pos b.r b.t x
    let u := pos b.u b.v y
    0 ≤ (if b.inv then u else 1) * chart G M ps r (if b.inv then u⁻¹ else u) := by
  let r := pos b.r b.t x
  let u := pos b.u b.v y
  have hb : (0:ℝ) < B := by norm_num [B]
  have hu : 0 < u := hd.2.1.1
  have hr : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hd.1.1 hd.1.2.le)
  have hc : 0 ≤ (if b.inv then u else 1) * (1-r^2) :=
    mul_nonneg (by split <;> positivity) hr
  have hm := mul_le_mul_of_nonneg_left (hG x hx y hy hd) hc
  have hp := paid_mono M ps T _ _ _ _ _ (base_le n err b g hx hy) (hl x hx y hy) hd
  dsimp only
  apply nonneg_of_mul_nonneg_left _ hb
  change 0 ≤ ((if b.inv then u else 1) *
    (2*(if b.inv then u⁻¹ else u)/3 - (1-r^2) * (1 +
       G ((if b.inv then u⁻¹ else u)/(3*(1-r))) ((if b.inv then u⁻¹ else u)/(3*(1+r)))) +
       contribution M ps r (if b.inv then u⁻¹ else u))) * B
  change 0 ≤ 2*B/3*(if b.inv then 1 else u) -
    (if b.inv then u else 1)*(1-r^2)*(surface n n x y g + B + err) +
    B*(if b.inv then u else 1)*contribution M ps r (if b.inv then u⁻¹ else u) at hp
  have e : (if b.inv then u else 1)*(if b.inv then u⁻¹ else u) =
      if b.inv then 1 else u := by split <;> simp [hu.ne']
  rw [← e] at hp
  unfold r u at *
  linarith only [hp,hm]

theorem charts_of_partition {G : ℝ → ℝ → ℝ} {M : ℝ} {ps : List Piece} {n err T : ℕ}
    {xs ys : List Interval} {ts : List Tree}
    (hx : contiguous 0 xs = true) (hy : contiguous 0 ys = true)
    (ht : matched (roots xs ys) ts = true)
    (h : ∀ p ∈ (roots xs ys).zip ts, ∃ g : Table,
      KernelUpper G n err T p.1 g ∧
      Leaves (fun _ => Paid M ps T) n p.2 p.1 (base n err p.1 g)) :
    ChartsHold G M ps T := by
  have xne : xs ≠ [] := by intro e; subst xs; revert hx; decide +kernel
  have yne : ys ≠ [] := by intro e; subst ys; revert hy; decide +kernel
  intro r hr u hu
  have hq : (0:ℝ) < Q := by norm_num [Q]
  obtain ⟨i,hi,x,hx',rfl⟩ := grid_cover hx xne (x := r)
    (by simpa using mul_nonneg hr.1 hq.le) (mul_le_of_le_one_left hq.le hr.2.le)
  obtain ⟨j,hj,y,hy',rfl⟩ := grid_cover hy yne (x := u)
    (by simpa using mul_nonneg hu.1.le hq.le) (mul_le_of_le_one_left hq.le hu.2)
  have go (inv : Bool) (hd : OnChart T inv (pos i.1 i.2 x) (pos j.1 j.2 y)) :
      0 ≤ (if inv then pos j.1 j.2 y else 1) * chart G M ps (pos i.1 i.2 x)
        (if inv then (pos j.1 j.2 y)⁻¹ else pos j.1 j.2 y) := by
    have hm : rootBox i j inv ∈ roots xs ys := by
      refine List.mem_flatMap.mpr ⟨i,hi,?_⟩
      cases inv
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    obtain ⟨t,hp,hv⟩ := matched_mem ht hm
    obtain ⟨g,hg,hl⟩ := h _ hp
    exact root_bound hg (tree_cover (fun _ _ _ _ _ h => h) (paid_mono M ps T) hv hl) hx' hy' hd
  constructor
  · intro e
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using go false ⟨hr,hu,e⟩
  · intro e
    exact go true ⟨hr,hu,e⟩

end Stage8Universal.Bernstein
