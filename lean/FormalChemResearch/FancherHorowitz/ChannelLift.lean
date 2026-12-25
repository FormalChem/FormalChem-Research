module

public import FormalChemResearch.FancherHorowitz.RowBridge

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Chemlib.Foundations.MatrixTree
noncomputable section

structure Network (N : ℕ) (C : Type*) [Fintype C] [DecidableEq C] extends Graph (Fin N) C where
  loopless (e : C) : tail e ≠ head e

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
variable {M : Network N C} {r : Fin N}

namespace Network

abbrev src (M : Network N C) := M.tail
abbrev tgt (M : Network N C) := M.head
def underlying (M : Network N C) := fun a b => ∃ e, M.tail e = a ∧ M.head e = b
instance (M : Network N C) : DecidableRel M.underlying :=
  fun _ _ => by unfold underlying; infer_instance

theorem underlying_loopless (M : Network N C) (i : Fin N) : ¬ M.underlying i i :=
  fun ⟨e,h,k⟩ => M.loopless e (h.trans k.symm)

def channels (M : Network N C) (i j : Fin N) :=
  Finset.filter (fun e => M.src e = i ∧ M.tgt e = j) Finset.univ

@[simp] theorem mem_channels {u v : Fin N} {c : C} :
    c ∈ M.channels u v ↔ M.src c = u ∧ M.tgt c = v := by simp [channels]

abbrev Channel (M : Network N C) (i j : Fin N) := ↥(M.channels i j)

def aggRate (M : Network N C) (rate : C → ℝ) :=
  fun i j => Finset.sum (M.channels i j) rate

theorem aggRate_pos {W : C → ℝ} (hW : ∀ c, 0 < W c) {u v : Fin N}
    (h : M.underlying u v) : 0 < M.aggRate W u v := by
  obtain ⟨c, hs, ht⟩ := h
  exact Finset.sum_pos (fun c _ => hW c) ⟨c, mem_channels.mpr ⟨hs, ht⟩⟩

private theorem sum_channel {u v : Fin N} (W : C → ℝ) :
    (∑ c : M.Channel u v, W c) = M.aggRate W u v :=
  Finset.sum_coe_sort _ _

end Network

/-- A fibre over a parent row, with one independent channel per tail. -/
structure LabelledRow (M : Network N C) (root : Fin N) where
  toRootedTree : Row M.underlying root
  channel (i : {v : Fin N // v ≠ root}) : M.Channel i.1 (toRootedTree.parent i.1)

namespace LabelledRow

def outChan (T : LabelledRow M r) := fun i => (T.channel i).val

theorem src_outChan (T : LabelledRow M r) (v : {v : Fin N // v ≠ r}) :
    M.src (T.outChan v) = v :=
  (Network.mem_channels.mp (T.channel v).property).1

theorem tgt_outChan (T : LabelledRow M r) (v : {v : Fin N // v ≠ r}) :
    M.tgt (T.outChan v) = T.toRootedTree.parent v :=
  (Network.mem_channels.mp (T.channel v).property).2

@[ext] theorem ext {T U : LabelledRow M r} (h : ∀ v, T.outChan v = U.outChan v) : T = U := by
  have hp : T.toRootedTree = U.toRootedTree := by
    apply Row.ext
    funext v
    by_cases hv : v = r
    · subst v
      rw [T.toRootedTree.root_fixed, U.toRootedTree.root_fixed]
    · rw [← T.tgt_outChan ⟨v, hv⟩, ← U.tgt_outChan ⟨v, hv⟩, h]
  cases T with
  | mk T t =>
    cases U with
    | mk U u =>
      change T = U at hp
      subst U
      have htu : t = u := funext fun v => Subtype.ext (h v)
      cases htu
      rfl

instance : DecidableEq (LabelledRow M r) := fun T U =>
  decidable_of_iff (T.outChan = U.outChan) ⟨fun h => ext (congrFun h), congrArg outChan⟩

def equivSigma (M : Network N C) (r : Fin N) :
    LabelledRow M r ≃ Σ t : Row M.underlying r,
      (i : {v : Fin N // v ≠ r}) → M.Channel i.1 (t.parent i.1) :=
  ⟨fun t => ⟨t.toRootedTree,t.channel⟩,fun z => ⟨z.fst,z.snd⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (LabelledRow M r) := Fintype.ofEquiv _ (equivSigma M r).symm

def multiUsesChan (T : LabelledRow M r) := fun e =>
  if ok : M.src e ≠ r then decide (T.outChan ⟨_,ok⟩ = e) else false

@[simp] theorem multiUsesChan_root {c : C} (T : LabelledRow M (M.src c)) :
    T.multiUsesChan c = false := by
  simp [multiUsesChan]

@[simp] theorem multiUsesChan_outChan (T : LabelledRow M r)
    (v : {v : Fin N // v ≠ r}) : T.multiUsesChan (T.outChan v) = true := by
  obtain ⟨v, hv⟩ := v
  simp [multiUsesChan, T.src_outChan ⟨v, hv⟩, hv]

theorem multiUsesChan_iff {T : LabelledRow M r} {c : C} :
    T.multiUsesChan c = true ↔ ∃ v, T.outChan v = c := by
  constructor
  · intro h
    by_cases hr : M.src c ≠ r
    · exact ⟨⟨_, hr⟩, by simpa [multiUsesChan, hr] using h⟩
    · simp [multiUsesChan, hr] at h
  · rintro ⟨v, rfl⟩
    exact T.multiUsesChan_outChan v

end LabelledRow

abbrev LabelledProfile (M : Network N C) := (i : Fin N) → LabelledRow M i

def labelMass (rate : C → ℝ) (t : LabelledRow M r) :=
  Finset.prod Finset.univ (fun a => rate (t.outChan a))
def labelTotal (M : Network N C) (rate : C → ℝ) (i : Fin N) :=
  Finset.sum Finset.univ (fun t : LabelledRow M i => labelMass rate t)
def labelProb (M : Network N C) (rate : C → ℝ) (i : Fin N) (a : C) :=
  (∑ t : LabelledRow M i, if t.multiUsesChan a then labelMass rate t else 0) / labelTotal M rate i
def labelEntry (A : LabelledProfile M) (i : Fin N) (a : C) : ℝ :=
  if (A i).multiUsesChan a then 1 else 0

def StrictLabels (M : Network N C) (A : LabelledProfile M) :=
  ∃ rate : C → ℝ, (∀ e, 0 < rate e) ∧ ∀ i (t : LabelledRow M i), t ≠ A i →
    labelMass rate t < labelMass rate (A i)
def LabelHull (M : Network N C) (rate : C → ℝ) :=
  ∃ p : LabelledProfile M → ℝ, (∀ t, 0 ≤ p t) ∧ (∀ t, ¬ StrictLabels M t → p t = 0) ∧
    (∑ t, p t) = 1 ∧ ∀ i e, labelProb M rate i e = ∑ t, p t * labelEntry t i e

private theorem treeWeight_eq_prod_subtype {V : Fin N → Fin N → ℝ}
    (T : Row M.underlying r) :
    rowMass V T = ∏ v : {v : Fin N // v ≠ r}, V v (T.parent v) :=
  by unfold rowMass Exchange.productScore; exact Finset.prod_subtype _ (by simp) _

/-- Summing the independent channel choices recovers the simple tree sum. -/
theorem multiTreeSum_eq_agg (M : Network N C) (W : C → ℝ) (r : Fin N) :
    labelTotal M W r = partition M.underlying (M.aggRate W) r := by
  unfold labelTotal partition
  rw [← (LabelledRow.equivSigma M r).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro T _
  change (∑ s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val),
    ∏ v, W (s v)) = rowMass (M.aggRate W) T
  rw [← Fintype.prod_sum (fun (v : {v : Fin N // v ≠ r})
    (c : M.Channel v.val (T.parent v.val)) => W c), treeWeight_eq_prod_subtype]
  simp only [Network.sum_channel]

/-- In a product of finite weights, fixing one coordinate replaces its sum by
the weight of the fixed value. -/
private theorem sum_pi_eq_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] (w : ∀ i, K i → ℝ) (a : ι) (c : K a)
    [DecidableEq (K a)] :
    (∑ s : ∀ i, K i, if s a = c then ∏ i, w i (s i) else 0) =
      w a c * ∏ i ∈ Finset.univ.erase a, ∑ x, w i x := by
  classical
  let f (i : ι) (x : K i) : ℝ :=
    if h : i = a then if (h ▸ x : K a) = c then w i x else 0 else w i x
  have hrest (s : ∀ i, K i) :
      (∏ i ∈ Finset.univ.erase a, f i (s i)) =
        ∏ i ∈ Finset.univ.erase a, w i (s i) :=
    Finset.prod_congr rfl fun i hi => dite_eq_right (Finset.mem_erase.mp hi).1
  have hs (s : ∀ i, K i) : (if s a = c then ∏ i, w i (s i) else 0) = ∏ i, f i (s i) := by
    rw [← Finset.mul_prod_erase _ (fun i => w i (s i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ (fun i => f i (s i)) (Finset.mem_univ a), hrest]
    by_cases h : s a = c <;> simp [f, h]
  simp_rw [hs]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have ha : (∑ x, f a x) = w a c := by simp [f]
  rw [ha]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_erase.mp hi).1]

theorem multiP_mat_eq_agg (M : Network N C) (W : C → ℝ) (hW : ∀ c, 0 < W c)
    (r : Fin N) (c : C) :
    labelProb M W r c = (W c / M.aggRate W (M.src c) (M.tgt c)) *
      prob M.underlying (M.aggRate W) r (M.src c, M.tgt c) := by
  classical
  by_cases hr : M.src c = r
  · subst r
    simp [labelProb, prob]
  let a : {v : Fin N // v ≠ r} := ⟨M.src c, hr⟩
  let q := W c / M.aggRate W (M.src c) (M.tgt c)
  have hq : q * M.aggRate W (M.src c) (M.tgt c) = W c :=
    div_mul_cancel₀ _ (M.aggRate_pos hW ⟨c, rfl, rfl⟩).ne'
  unfold labelProb prob
  rw [multiTreeSum_eq_agg, ← mul_div_assoc, Finset.mul_sum,
    ← (LabelledRow.equivSigma M r).symm.sum_comp, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : T.parent (M.src c) = M.tgt c
  · let d : M.Channel a.val (T.parent a.val) :=
      ⟨c, Network.mem_channels.mpr ⟨rfl, ht.symm⟩⟩
    have indicator (s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val)) :
        (LabelledRow.mk T s).multiUsesChan c = decide (s a = d) := by
      simp [LabelledRow.multiUsesChan, LabelledRow.outChan, hr, a, d, Subtype.ext_iff]
      rfl
    simp only [LabelledRow.equivSigma, Equiv.coe_fn_symm_mk, indicator,
      decide_eq_true_eq, labelMass, LabelledRow.outChan,
      Row.usesEdge, ht]
    rw [sum_pi_eq_coordinate (fun (v : {v : Fin N // v ≠ r})
      (x : M.Channel v.val (T.parent v.val)) => W x.val) a d, treeWeight_eq_prod_subtype,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    simp only [Network.sum_channel, and_true, ite_eq_left hr]
    change W c * _ = q * (M.aggRate W (M.src c) (T.parent (M.src c)) * _)
    rw [ht, ← mul_assoc, hq]
  · have hfalse (s : ∀ v : {v : Fin N // v ≠ r}, M.Channel v.val (T.parent v.val)) :
        (LabelledRow.mk T s).multiUsesChan c = false := by
      have hc := (Network.mem_channels.mp (s a).property).2
      have hn : (s a).val ≠ c := fun h => ht (hc.symm.trans (congrArg M.tgt h))
      simp only [LabelledRow.multiUsesChan, dite_eq_left hr, decide_eq_false_iff_not]
      exact hn
    simp [LabelledRow.equivSigma, hfalse, Row.usesEdge, ht]

namespace Network
abbrev Arc (M : Network N C) := Subtype (fun e : Fin N × Fin N => M.underlying e.1 e.2)
def channelArc (M : Network N C) : C → M.Arc :=
  fun e => ⟨(M.tail e,M.head e),e,rfl,rfl⟩
abbrev ChannelSelection (M : Network N C) := (a : M.Arc) → M.Channel a.val.1 a.val.2
end Network

def channelArc (t : Row M.underlying r) : {i : Fin N // i ≠ r} → M.Arc :=
  fun a => ⟨(a.val,t.parent a.val),t.valid_edge a.val a.property⟩
def liftTree (t : Row M.underlying r) (s : M.ChannelSelection) : LabelledRow M r :=
  ⟨t,fun i => s (channelArc t i)⟩
def liftFamily (A : Profile M.underlying) (s : M.ChannelSelection) : LabelledProfile M :=
  fun i => liftTree (A i) s

private theorem channelArc_outChan (T : LabelledRow M r) (v : {v : Fin N // v ≠ r}) :
    M.channelArc (T.outChan v) = channelArc T.toRootedTree v :=
  Subtype.ext (Prod.ext (T.src_outChan v) (T.tgt_outChan v))

private theorem selected_liftTree (T : Row M.underlying r) (sel : M.ChannelSelection)
    (v : {v : Fin N // v ≠ r}) :
    (sel (M.channelArc ((liftTree T sel).outChan v))).val = (liftTree T sel).outChan v := by
  rw [channelArc_outChan]
  rfl

private theorem usesChan_liftTree_iff (T : Row M.underlying r) (sel : M.ChannelSelection)
    (c : C) : (liftTree T sel).multiUsesChan c = true ↔
      T.usesEdge (M.src c, M.tgt c) = true ∧ (sel (M.channelArc c)).val = c := by
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := LabelledRow.multiUsesChan_iff.mp hc
    constructor
    · have ha := channelArc_outChan (liftTree T sel) v
      rw [hv] at ha
      have hs : M.src c = v.val := congrArg (fun e : M.Arc => e.val.1) ha
      have ht : M.tgt c = T.parent v := congrArg (fun e : M.Arc => e.val.2) ha
      simp [Row.usesEdge, hs, ht, v.property]
    · have he : (liftTree T sel).outChan v = c := hv
      calc
        _ = (sel (M.channelArc ((liftTree T sel).outChan v))).val :=
          congrArg (fun c => (sel (M.channelArc c)).val) he.symm
        _ = (liftTree T sel).outChan v := selected_liftTree T sel v
        _ = c := he
  · rintro ⟨he, hc⟩
    have h : M.src c ≠ r ∧ T.parent (M.src c) = M.tgt c := by
      simpa [Row.usesEdge] using he
    let v : {v : Fin N // v ≠ r} := ⟨M.src c, h.1⟩
    have ha : channelArc T v = M.channelArc c := Subtype.ext (Prod.ext rfl h.2)
    refine LabelledRow.multiUsesChan_iff.mpr ⟨v, ?_⟩
    change (sel (channelArc T v)).val = c
    rw [ha, hc]

theorem liftFamily_isDominant {α : Profile M.underlying} (hα : Strict M.underlying α)
    (sel : M.ChannelSelection) : StrictLabels M (liftFamily α sel) := by
  classical
  obtain ⟨V, hV, hmax⟩ := hα
  let W (c : C) : ℝ :=
    if (sel (M.channelArc c)).val = c then V (M.src c) (M.tgt c) else V (M.src c) (M.tgt c) / 2
  have hp (c : C) : 0 < V (M.src c) (M.tgt c) := hV _ _ ⟨c, rfl, rfl⟩
  have hw (c : C) : 0 < W c := by
    unfold W
    split
    · exact hp c
    · exact half_pos (hp c)
  have le_arc (c : C) : W c ≤ V (M.src c) (M.tgt c) := by
    unfold W
    split
    · exact le_rfl
    · exact (half_lt_self (hp c)).le
  have lift_weight {r : Fin N} (T : Row M.underlying r) :
      labelMass W (liftTree T sel) = rowMass V T := by
    rw [treeWeight_eq_prod_subtype]
    apply Finset.prod_congr rfl
    intro v _
    let U := liftTree T sel
    change W (U.outChan v) = V v (T.parent v)
    dsimp only [W]
    rw [ite_eq_left (selected_liftTree T sel v), U.src_outChan v, U.tgt_outChan v]
    rfl
  refine ⟨W, hw, fun r T hT => ?_⟩
  change T ≠ liftTree (α r) sel at hT
  change labelMass W T < labelMass W (liftTree (α r) sel)
  rw [lift_weight]
  have hle (v : {v : Fin N // v ≠ r}) : W (T.outChan v) ≤ V v (T.toRootedTree.parent v) := by
    simpa only [T.src_outChan, T.tgt_outChan] using le_arc (T.outChan v)
  by_cases hproj : T.toRootedTree = α r
  · have hv : ∃ v, T.outChan v ≠ (liftTree (α r) sel).outChan v := by
      by_contra! h
      exact hT (LabelledRow.ext h)
    obtain ⟨v, hv⟩ := hv
    have ht : (sel (M.channelArc (T.outChan v))).val ≠ T.outChan v := by
      rw [channelArc_outChan, hproj]
      exact Ne.symm hv
    rw [← hproj, treeWeight_eq_prod_subtype]
    refine Finset.prod_lt_prod₀ (fun v _ => hw _) (fun v _ => hle v) ⟨v, Finset.mem_univ _, ?_⟩
    dsimp only [W]
    rw [ite_eq_right ht, T.src_outChan v, T.tgt_outChan v]
    exact half_lt_self (hV _ _ (T.toRootedTree.valid_edge v v.property))
  · refine lt_of_le_of_lt ?_ (hmax r _ hproj)
    rw [treeWeight_eq_prod_subtype]
    exact Finset.prod_le_prod₀ (fun v _ => (hw _).le) (fun v _ => hle v)

private def channelMass (w : C → ℝ) (a : M.Arc) :=
  fun e : M.Channel a.val.1 a.val.2 => w e.val / M.aggRate w a.val.1 a.val.2

private theorem sum_channelMass {W : C → ℝ} (hW : ∀ c, 0 < W c) (a : M.Arc) :
    (∑ c, channelMass W a c) = 1 := by
  simp only [channelMass, ← Finset.sum_div, Network.sum_channel]
  exact div_self (M.aggRate_pos hW a.property).ne'

private def selectionMass (w : C → ℝ) (s : M.ChannelSelection) :=
  Finset.prod Finset.univ (fun a => channelMass w a (s a))

private theorem selectionMass_nonneg {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (sel : M.ChannelSelection) : 0 ≤ selectionMass W sel :=
  Finset.prod_nonneg fun a _ => div_nonneg (hW _).le (M.aggRate_pos hW a.property).le

private theorem sum_selectionMass {W : C → ℝ} (hW : ∀ c, 0 < W c) :
    (∑ sel : M.ChannelSelection, selectionMass W sel) = 1 := by
  classical
  simp only [selectionMass, ← Fintype.prod_sum (channelMass W), sum_channelMass hW,
    Finset.prod_const_one]

private theorem selectionMass_marginal {W : C → ℝ} (hW : ∀ c, 0 < W c) (c : C) :
    (∑ sel : M.ChannelSelection, if (sel (M.channelArc c)).val = c then selectionMass W sel else 0) =
      W c / M.aggRate W (M.src c) (M.tgt c) := by
  classical
  let a := M.channelArc c
  let x : M.Channel a.val.1 a.val.2 := ⟨c, Network.mem_channels.mpr ⟨rfl, rfl⟩⟩
  have h (sel : M.ChannelSelection) : (sel a).val = c ↔ sel a = x := by
    change (sel a).val = x.val ↔ sel a = x
    exact Subtype.ext_iff.symm
  calc
    _ = ∑ sel : M.ChannelSelection, if sel a = x then ∏ i, channelMass W i (sel i) else 0 := by
      apply Finset.sum_congr rfl
      intro sel _
      change (if (sel a).val = c then selectionMass W sel else 0) = _
      simp only [h sel, selectionMass]
    _ = _ := by
      rw [sum_pi_eq_coordinate (channelMass W) a x]
      simp only [sum_channelMass hW, Finset.prod_const_one, mul_one]
      rfl

private theorem selectionMass_lift_marginal {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (α : Profile M.underlying) (r : Fin N) (c : C) :
    (∑ sel : M.ChannelSelection, selectionMass W sel * labelEntry (liftFamily α sel) r c) =
      (W c / M.aggRate W (M.src c) (M.tgt c)) * entry α r (M.src c, M.tgt c) := by
  by_cases h : (α r).usesEdge (M.src c, M.tgt c) = true
  · simpa only [labelEntry, liftFamily, usesChan_liftTree_iff, h, true_and, mul_ite, mul_one,
      mul_zero, entry, ite_true] using (selectionMass_marginal hW c)
  · simp [labelEntry, liftFamily, usesChan_liftTree_iff, h, entry]

/-- Push a simple-tree mixture and independent channel selections through the family lift. -/
private theorem lift_mixture {W : C → ℝ} (hW : ∀ c, 0 < W c)
    (S : LabelledProfile M → Prop) (θ : Profile M.underlying → ℝ)
    (hn : ∀ α, 0 ≤ θ α) (ht : ∑ α, θ α = 1)
    (hs : ∀ α, θ α ≠ 0 → ∀ sel, S (liftFamily α sel))
    (hm : ∀ r e, prob M.underlying (M.aggRate W) r e = ∑ α, θ α * entry α r e) :
    ∃ Θ : LabelledProfile M → ℝ, (∀ σ, 0 ≤ Θ σ) ∧
      (∀ σ, ¬ S σ → Θ σ = 0) ∧ (∑ σ, Θ σ = 1) ∧
      ∀ r c, labelProb M W r c = ∑ σ, Θ σ * labelEntry σ r c := by
  classical
  let I := Profile M.underlying × M.ChannelSelection
  let F (i : I) := liftFamily i.1 i.2
  let w (i : I) := θ i.1 * selectionMass W i.2
  let Θ (σ : LabelledProfile M) := ∑ i : I, if F i = σ then w i else 0
  have push (f : LabelledProfile M → ℝ) : (∑ σ, Θ σ * f σ) = ∑ i : I, w i * f (F i) := by
    simp only [Θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨Θ, fun σ => Finset.sum_nonneg fun i _ => ?_, fun σ hσ => ?_, ?_, fun r c => ?_⟩
  · split
    · exact mul_nonneg (hn i.1) (selectionMass_nonneg hW _)
    · exact le_rfl
  · apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he
      have hz : θ i.1 = 0 := by
        by_contra hne
        exact hσ (he ▸ hs i.1 hne i.2)
      simp [w, hz]
    · rfl
  · have hmass := push (fun _ => 1)
    simp only [mul_one] at hmass
    rw [hmass, Fintype.sum_prod_type]
    simpa only [w, ← Finset.mul_sum, sum_selectionMass hW, mul_one] using ht
  · rw [push, Fintype.sum_prod_type, multiP_mat_eq_agg M W hW, hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    simp only [F, w, mul_assoc, ← Finset.mul_sum, selectionMass_lift_marginal hW]
    ring

theorem multiConjectureADom_of_underlying (M : Network N C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (h : StrictHull M.underlying (M.aggRate W)) :
    LabelHull M W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  exact lift_mixture hW (StrictLabels M) θ hn ht (fun α hα sel =>
    liftFamily_isDominant (by
      by_contra hd
      exact hα (hs α hd)) sel) hm

end

end FormalChemResearch.FancherHorowitz.FiniteGraph
