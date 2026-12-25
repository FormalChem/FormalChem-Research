module

public import FormalChemResearch.ZZUnimodality.Analysis.Window
public import FormalChemResearch.ZZUnimodality.Blocks.Identity

@[expose] public section
namespace FormalChemResearch.ZZ.Tilt

abbrev chooseFast := Nat.fast_choose

/-- Coefficient of (1+x)^j (2+x)^m. -/
def fiberCount (j m k : Nat) : Nat :=
  ((List.range (min j k + 1)).map fun i => chooseFast j i * chooseFast m (k-i) * 2^(m-(k-i))).sum

theorem choose_fast_eq (n k : ℕ) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

end FormalChemResearch.ZZ.Tilt

namespace FormalChemResearch.ZZ.Tilt
open Polynomial
noncomputable section

def weightedGap (k w : ℕ) (f : ℕ → ℕ) : ℤ :=
  64*(f k : ℤ)-w*(f (k-1) : ℤ)-(64-w : ℕ)*(f (k+1) : ℤ)

def fiberGap (k w j m : ℕ) := weightedGap k w (fiberCount j m)

/-- The empty choice gives zero; a present outside set contributes at least this minimum. -/
def fiberMinimum (d k w j : ℕ) : ℤ :=
  if d < j then 0 else (List.range (d-j+1)).foldl (fun v m => min v (fiberGap k w j m)) 0

def aggregateBound (d k w : ℕ) : ℤ :=
  fiberGap k w 0 d + ((List.range (24-d)).map fun i =>
    (Nat.fast_choose (24-d) (i+1) : ℤ)*fiberMinimum d k w (i+1)).sum

private def mixingWeights : List (List Nat) := [
  [],
  [],
  [],
  [0],
  [64],
  [64, 0],
  [64, 23],
  [64, 32, 0],
  [64, 64, 22],
  [64, 64, 30, 0],
  [64, 64, 35, 21],
  [64, 64, 58, 26, 0],
  [64, 64, 64, 30, 0],
  [64, 64, 64, 36, 14, 0],
  [64, 64, 64, 64, 18, 0],
  [64, 64, 64, 64, 24, 0, 0],
  [64, 64, 64, 64, 48, 0, 0],
  [64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 11, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 0, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0, 0],
  [64, 64, 64, 64, 64, 64, 64, 0, 0, 0, 0]]

private def witness (d k : ℕ) := ((mixingWeights[d]?.getD [])[k-1]?).getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bounds_table : ∀ d : Fin 25, ∀ k : Fin 13, 0 < k.val → 2*k.val+1 < d.val →
    witness d.val k.val ≤ 64 ∧ 0 < aggregateBound d.val k.val (witness d.val k.val) := by
  decide +kernel

theorem uniform_fiber_witness {d k : ℕ} (hd : d ≤ 24) (hk : 0 < k) (hu : 2*k+1 < d) :
    ∃ w ≤ 64, 0 < aggregateBound d k w :=
  ⟨_,bounds_table ⟨d,by omega⟩ ⟨k,by omega⟩ hk hu⟩

private theorem fold_min_le (f : ℕ → ℤ) (l : List ℕ) (v : ℤ) :
    l.foldl (fun u m => min u (f m)) v ≤ v ∧
      ∀ i ∈ l, l.foldl (fun u m => min u (f m)) v ≤ f i := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨le,all⟩ := ih (min v (f a))
    refine ⟨le.trans (min_le_left ..),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact le.trans (min_le_right ..)
    · exact all i e

theorem worst_nonpos (d k w j : ℕ) : fiberMinimum d k w j ≤ 0 := by
  unfold fiberMinimum; split
  · exact le_rfl
  · exact (fold_min_le _ _ _).1

theorem worst_le {j m d : ℕ} (k w : ℕ) (hm : j+m ≤ d) : fiberMinimum d k w j ≤ fiberGap k w j m := by
  unfold fiberMinimum; split
  · omega
  · exact (fold_min_le _ _ _).2 _ (List.mem_range.mpr (by omega))

def fiberWeight (j m : ℕ) : ℕ[X] := (X+1)^j*(X+2)^m

theorem list_range_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem fiber_coefficient (j m k : ℕ) : (fiberWeight j m).coeff k = fiberCount j m k := by
  unfold fiberWeight fiberCount
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_X_add_one_pow, show (2:ℕ[X]) = C 2 from rfl, coeff_X_add_C_pow, Nat.cast_id]
  rw [list_range_sum]
  simp only [choose_fast_eq]
  calc
    _ = ∑ i ∈ Finset.range (min j k+1), j.choose i*(2^(m-(k-i))*m.choose (k-i)) := by
      apply (Finset.sum_subset (Finset.range_mono (by omega)) _).symm
      intro i hi ho; simp only [Finset.mem_range] at hi ho
      rw [Nat.choose_eq_zero_of_lt (by omega : j < i)]; simp
    _ = _ := by apply Finset.sum_congr rfl; intros; ring


end
end FormalChemResearch.ZZ.Tilt
namespace FormalChemResearch.ZZ.Tilt
open Polynomial FormalChemResearch.ZZ
noncomputable section
variable {V : Type*} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem mem_ind (G : SimpleGraph V) (S : Finset V) : S ∈ independentSets G ↔
    (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by classical simp [independentSets]

def compatible (G : SimpleGraph V) (I J : Finset V) : Finset V := by
  classical exact I.filter (fun i => ∀ j ∈ J, ¬G.Adj i j)

private theorem independent_sub {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (hj : J ⊆ I) : J ∈ independentSets G :=
  (mem_ind _ _).2 ((mem_ind _ _).1 hi |>.mono hj)

theorem free_union_independent {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (hj : J ∈ independentSets G) :
    J ∪ compatible G I J ∈ independentSets G := by
  classical
  apply (mem_ind _ _).2
  intro a ha b hb ne
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact (mem_ind _ _).1 hj ha hb ne
  · exact fun adj => (Finset.mem_filter.mp hb).2 a ha adj.symm
  · exact (Finset.mem_filter.mp ha).2 b hb
  · exact (mem_ind _ _).1 hi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ne

private theorem fiber_identity {G : SimpleGraph V} {I J : Finset V}
    (hi : I ∈ independentSets G) (dis : Disjoint J I) :
    ∑ S ∈ (independentSets G).filter (fun S => S \ I = J), (X+1 : ℕ[X])^S.card =
      if J ∈ independentSets G then (X+1 : ℕ[X])^J.card*(X+2)^(compatible G I J).card else 0 := by
  classical
  by_cases hj : J ∈ independentSets G
  · simp only [hj, ↓reduceIte]
    let U := compatible G I J
    have sub : U ⊆ I := Finset.filter_subset _ _
    have du : Disjoint J U := dis.mono_right sub
    have sums : ∑ S ∈ (independentSets G).filter (fun S => S \ I = J), (X+1 : ℕ[X])^S.card =
        ∑ B ∈ U.powerset, (X+1 : ℕ[X])^J.card*(X+1)^B.card := by
      symm
      apply Finset.sum_bij (fun B _ => J∪B)
      · intro B hb
        have bu := Finset.mem_powerset.mp hb
        refine Finset.mem_filter.mpr ⟨independent_sub (free_union_independent hi hj) (Finset.union_subset_union_right bu), ?_⟩
        ext a
        simp only [Finset.mem_sdiff,Finset.mem_union]
        constructor
        · rintro ⟨aj|ab,nh⟩
          · exact aj
          · exact (nh (sub (bu ab))).elim
        · intro aj; exact ⟨Or.inl aj, Finset.disjoint_left.mp dis aj⟩
      · intro B hb C hc e
        have db := du.mono_right (Finset.mem_powerset.mp hb)
        have dc := du.mono_right (Finset.mem_powerset.mp hc)
        ext a
        constructor
        · intro ha
          have hu : a ∈ J∪C := e ▸ Finset.mem_union_right _ ha
          exact (Finset.mem_union.mp hu).resolve_left (fun H => Finset.disjoint_left.mp db H ha)
        · intro ha
          have hu : a ∈ J∪B := e.symm ▸ Finset.mem_union_right _ ha
          exact (Finset.mem_union.mp hu).resolve_left (fun H => Finset.disjoint_left.mp dc H ha)
      · intro S hs
        obtain ⟨si,eq⟩ := Finset.mem_filter.mp hs
        refine ⟨S∩I, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro a ha
          obtain ⟨ha,hI⟩ := Finset.mem_inter.mp ha
          apply Finset.mem_filter.mpr
          refine ⟨hI, ?_⟩
          intro j hJ
          rw [← eq] at hJ
          obtain ⟨hS,nI⟩ := Finset.mem_sdiff.mp hJ
          exact (mem_ind _ _).1 si ha hS (fun e => nI (e ▸ hI))
        · rw [← eq]; ext a; simp
      · intro B hb
        rw [Finset.card_union_of_disjoint (du.mono_right (Finset.mem_powerset.mp hb)),pow_add]
    rw [sums,← Finset.mul_sum]
    congr 1
    have e := Finset.sum_pow_mul_eq_add_pow (X+1 : ℕ[X]) 1 U
    simpa [show (X+1:ℕ[X])+1=X+2 by ring] using e
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro S hs
    obtain ⟨si,eq⟩ := Finset.mem_filter.mp hs
    exact (hj (eq ▸ independent_sub si Finset.sdiff_subset)).elim

theorem graph_fiber_expansion (G : SimpleGraph V) {I : Finset V} (hi : I ∈ independentSets G) :
    (FormalChemResearch.ZZ.independencePoly G).comp (X+1) =
    ∑ J ∈ (Finset.univ \ I).powerset,
      if J ∈ independentSets G then (X+1 : ℕ[X])^J.card*(X+2)^(compatible G I J).card else 0 := by
  classical
  rw [FormalChemResearch.ZZ.independencePoly,sum_comp]
  simp only [X_pow_comp]
  let O : Finset V := Finset.univ \ I
  have maps (S : Finset V) (_ : S ∈ independentSets G) : S \ I ∈ O.powerset :=
    Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left I (Finset.subset_univ _))
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro J hJ
  apply fiber_identity hi
  exact Finset.disjoint_left.mpr (fun j hj => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hj)).2)

end
end FormalChemResearch.ZZ.Tilt
namespace FormalChemResearch.ZZ.Tilt
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem gap_sum {α : Type*} (s : Finset α) (f : α → ℕ[X]) (k w : ℕ) :
    weightedGap k w (∑ a ∈ s, f a).coeff = ∑ a ∈ s, weightedGap k w (f a).coeff := by
  simp only [weightedGap,finsetSum_coeff,Nat.cast_sum,Finset.sum_sub_distrib,Finset.mul_sum]

private theorem gap_fiber (k w j m : ℕ) : weightedGap k w (fiberWeight j m).coeff = fiberGap k w j m := by
  simp only [weightedGap,fiberGap,fiber_coefficient]

private theorem uniform_lower {V : Type*} (O : Finset V) {d k w : ℕ} (ho : O.card ≤ 24-d) :
    aggregateBound d k w ≤ ∑ J ∈ O.powerset, (if J.card=0 then fiberGap k w 0 d else fiberMinimum d k w J.card) := by
  let f (j : ℕ) : ℤ := if j=0 then fiberGap k w 0 d else fiberMinimum d k w j
  change _ ≤ ∑ J ∈ O.powerset, f J.card
  rw [Finset.sum_powerset]
  simp_rw [Finset.sum_powersetCard _ _ f]
  rw [Finset.sum_range_succ', aggregateBound, list_range_sum]
  simp [f,add_comm,← Nat.choose_eq_fast_choose]
  have neg j : (O.card.choose (j+1) : ℤ)*fiberMinimum d k w (j+1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (worst_nonpos ..)
  calc
    _ ≤ ∑ i ∈ Finset.range (24-d), (O.card.choose (i+1) : ℤ)*fiberMinimum d k w (i+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.choose_le_choose (i+1) ho) (worst_nonpos ..)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono ho) (fun i _ _ => neg i)

/-- All finite simple graphs of order at most 24 satisfy the shifted conclusion. -/
theorem small_graph_unimodal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 24) : Unimodal ((FormalChemResearch.ZZ.independencePoly G).comp (X+1)) := by
  classical
  let fam := FormalChemResearch.ZZ.independentSets G
  have empty : ∅ ∈ fam := by simp [fam,FormalChemResearch.ZZ.independentSets]
  obtain ⟨I,hi,maxI⟩ := Finset.exists_max_image fam Finset.card ⟨∅,empty⟩
  let d := I.card
  let O : Finset V := Finset.univ \ I
  have hd : d ≤ 24 := (Finset.card_le_univ I).trans hn
  have ho : O.card ≤ 24-d := by
    dsimp [O,d]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  let P := FormalChemResearch.ZZ.independencePoly G
  have deg : P.natDegree ≤ d := by
    unfold P FormalChemResearch.ZZ.independencePoly
    exact natDegree_sum_le_of_forall_le _ _ (fun J hJ => (natDegree_X_pow_le _).trans (maxI J hJ))
  let part (J : Finset V) : ℕ[X] :=
    if J ∈ fam then fiberWeight J.card (compatible G I J).card else 0
  have expan : P.comp (X+1) = ∑ J ∈ O.powerset, part J := graph_fiber_expansion G hi
  apply FormalChemResearch.ZZ.Analysis.of_falls
  intro i hdec
  by_cases tail : d ≤ 2*(i+1)+1
  · exact FormalChemResearch.ZZ.right_half P (deg.trans tail)
  obtain ⟨w, hw, pos⟩ := uniform_fiber_witness hd (k := i+1) (by omega) (by omega)
  have e : 0 < weightedGap (i+1) w (P.comp (X+1)).coeff := by
    rw [expan,gap_sum]
    apply pos.trans_le ((uniform_lower O ho).trans _)
    apply Finset.sum_le_sum
    intro J hJ
    have jO := Finset.mem_powerset.mp hJ
    by_cases je : J = ∅
    · subst J
      have free : compatible G I ∅ = I := by simp [compatible]
      simp [part,empty,free,d,gap_fiber]
    · have hjn : J.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr je)
      simp only [hjn, ↓reduceIte, part]
      split
      next ji =>
        rw [gap_fiber]
        apply worst_le
        have bound := maxI _ (free_union_independent hi ji)
        have dis : Disjoint J (compatible G I J) := Finset.disjoint_left.mpr
          (fun j hj hj' => (Finset.mem_sdiff.mp (jO hj)).2 (Finset.mem_filter.mp hj').1)
        rw [Finset.card_union_of_disjoint dis] at bound
        exact bound
      next _ => simpa [weightedGap] using worst_nonpos d (i+1) w J.card
  let b := (P.comp (X+1)).coeff
  change b (i+1) ≤ b i at hdec
  change b (i+2) ≤ b (i+1)
  by_contra! bad
  change 0 < 64*(b (i+1) : ℤ)-w*(b i : ℤ)-(64-w : ℕ)*(b (i+2) : ℤ) at e
  have lower : (b (i+1) : ℤ) ≤ b i := by exact_mod_cast hdec
  have upper : (b (i+1) : ℤ) ≤ b (i+2) := by exact_mod_cast bad.le
  rw [Nat.cast_sub hw] at e
  norm_num at e
  linarith only [e, mul_le_mul_of_nonneg_left lower (by positivity : (0:ℤ) ≤ w),
    mul_le_mul_of_nonneg_left upper (show (0:ℤ) ≤ 64-(w:ℤ) by omega)]

end
end FormalChemResearch.ZZ.Tilt

namespace FormalChemResearch.ZZ.Analysis
open Tilt Polynomial Blocks


theorem catacondensed_small_unimodal {H : Finset Cell} (tree : Catacondensed H)
    (size : H.card ≤ 24) : Unimodal (zzPoly H) := by
  obtain ⟨V, inst, G, card, _, eqn⟩ := catacondensed_zzPoly_eq_blockGraph_indepPoly_shift tree
  exact eqn ▸ small_graph_unimodal G (card.trans_le size)

theorem catacondensed_small_no_valley {H : Finset Cell} (tree : Catacondensed H)
    (size : H.card ≤ 24) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min ((zzPoly H).coeff i) ((zzPoly H).coeff k) ≤ (zzPoly H).coeff j := by
  obtain ⟨m, inc, dec⟩ := catacondensed_small_unimodal tree size
  rcases le_total j m with left | right
  · apply (min_le_left ..).trans
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ a _ ih => exact (ih (by omega) (by omega)).trans (inc a (by omega))
  · apply (min_le_right ..).trans
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ a ha ih => exact (dec a (right.trans ha)).trans ih


theorem acene_unimodal (n : ℕ) : Unimodal (zzPoly (acene n)) := by
  rw [acene_zzPoly]
  refine ⟨0,by simp,fun i _ => ?_⟩
  cases i with
  | zero => simp [coeff_mul_X,coeff_one]
  | succ i => simp [coeff_mul_X,coeff_one]

theorem anthracene : zzPoly (acene 3) = 4 + 3*X := by
  rw [acene_zzPoly]
  norm_num

end FormalChemResearch.ZZ.Analysis
