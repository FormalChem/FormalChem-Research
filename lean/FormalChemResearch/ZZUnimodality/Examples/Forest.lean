module

public import FormalChemResearch.ZZUnimodality.Blocks.Identity

@[expose] public section
namespace FormalChemResearch.ZZ.Blocks
open FormalChemResearch.ZZ Polynomial

/-- The six lattice coordinates of the weighted-forest obstruction. -/
def forkSix : Finset Cell :=
  {(1,1), (0,1), (0,0), (1,-2), (-1,-1), (0,-1)}

private instance (a b : Cell) : Decidable (Adj a b) := by unfold Adj; infer_instance

private theorem attachAt {H : Finset Cell} (tree : Catacondensed H) (b a : Cell)
    (fresh : b ∉ H) (mem : a ∈ H) (adj : Adj b a)
    (only : ∀ c ∈ H, Adj b c → c = a) : Catacondensed (insert b H) :=
  tree.attach fresh ⟨a, ⟨mem, adj⟩, fun c h => only c h.1 h.2⟩

theorem hex6_catacondensed : Catacondensed forkSix := by
  unfold forkSix
  apply attachAt _ _ (0,1) <;> try decide
  apply attachAt _ _ (0,0) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  exact .start _

theorem hex6_benzenoid : IsBenzenoid forkSix :=
  benzenoid hex6_catacondensed

noncomputable def weightedPolynomial {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ+) : ℕ[X] :=
  ∑ s ∈ independentSets G, monomial s.card (∏ v ∈ s, (w v : ℕ))

private noncomputable def independentLevel {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : Finset (Finset V) := by
  classical exact (Finset.univ.powersetCard k).filter fun s => G.IsIndepSet s

private theorem mem_setsOfSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : Finset V} {k : ℕ} : s ∈ independentLevel G k ↔ s.card = k ∧ G.IsIndepSet s := by
  classical simp [independentLevel]

private theorem coeff_weighted {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ+)
    (k : ℕ) : (weightedPolynomial G w).coeff k =
      ∑ s ∈ independentLevel G k, ∏ v ∈ s, (w v : ℕ) := by
  classical
  rw [weightedPolynomial, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [independentSets, mem_setsOfSize, SimpleGraph.IsIndepSet, and_comm, eq_comm]

theorem coeff_one_weightedIndepPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ+) : (weightedPolynomial G w).coeff 1 = ∑ v, (w v : ℕ) := by
  classical
  rw [coeff_weighted]
  have eq : independentLevel G 1 = Finset.univ.powersetCard 1 := by
    ext s
    simp only [mem_setsOfSize, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
    simp [SimpleGraph.IsIndepSet]
  rw [eq, Finset.powersetCard_one]
  simp

noncomputable def forkSixBase : ℕ[X] := 1 + 6*X + 9*X^2 + 5*X^3 + X^4

theorem hex6Raw_shift : forkSixBase.comp (X+1) = 22 + 43*X + 30*X^2 + 9*X^3 + X^4 := by
  simp [forkSixBase, add_comp, mul_comp, pow_comp]
  ring

private theorem forest_pairs {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (forest : G.IsAcyclic) :
    (Fintype.card V).choose 2 + 1 ≤ (independentLevel G 2).card + Fintype.card V := by
  classical
  obtain ⟨T,hgt,_,ht⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) forest
  have ec := ht.card_edgeFinset
  have le := Finset.card_le_card (SimpleGraph.edgeFinset_mono hgt)
  have sub : (Finset.univ : Finset V).powersetCard 2 ⊆
      independentLevel G 2 ∪ G.edgeFinset.image Sym2.toFinset := by
    intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    by_cases hi : G.IsIndepSet s
    · exact Finset.mem_union_left _ (mem_setsOfSize.mpr ⟨hc,hi⟩)
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ab : G.Adj a b := by
      by_contra hn
      apply hi
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind [G.adj_symm]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(a,b),
      SimpleGraph.mem_edgeFinset.mpr ab, Sym2.toFinset_mk_eq⟩)
  have total := Finset.card_le_card sub
  rw [Finset.card_powersetCard, Finset.card_univ] at total
  have unionBound := Finset.card_union_le (independentLevel G 2) (G.edgeFinset.image Sym2.toFinset)
  have imageBound := Finset.card_image_le (s := G.edgeFinset) (f := Sym2.toFinset)
  omega

/-- Positive integer activities on any finite forest cannot realize the six-cell polynomial. -/
theorem no_positive_weighted_forest_for_hex6 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (forest : G.IsAcyclic) (w : V → ℕ+) : weightedPolynomial G w ≠ forkSixBase := by
  classical
  intro eq
  have coeffs (k : ℕ) := congrArg (fun p : ℕ[X] => p.coeff k) eq
  have hc1 := coeffs 1
  have hc2 := coeffs 2
  have hc4 := coeffs 4
  change (weightedPolynomial G w).coeff 1 = _ at hc1
  change (weightedPolynomial G w).coeff 2 = _ at hc2
  change (weightedPolynomial G w).coeff 4 = _ at hc4
  rw [coeff_one_weightedIndepPoly] at hc1
  rw [coeff_weighted] at hc2 hc4
  norm_num [forkSixBase, coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul] at hc1 hc2 hc4
  let tileWeight (s : Finset V) := ∏ v ∈ s, (w v : ℕ)
  have pos (s : Finset V) : 0 < tileWeight s := Finset.prod_pos fun v _ => (w v).property
  obtain ⟨s, hs⟩ : (independentLevel G 4).Nonempty := by
    by_contra! he
    simp [he] at hc4
  have hle : tileWeight s ≤ 1 := hc4 ▸ Finset.single_le_sum (f := tileWeight) (fun _ _ => Nat.zero_le _) hs
  have hone : tileWeight s = 1 := by have := pos s; omega
  have unit := (Finset.prod_eq_one_iff_of_one_le (s := s) (f := fun v => (w v : ℕ))
    (fun v _ => (w v).property)).mp hone
  obtain ⟨size, ind⟩ := mem_setsOfSize.mp hs
  have inside : ∑ v ∈ s, (w v : ℕ) = 4 := by
    calc
      _ = ∑ _v ∈ s, 1 := Finset.sum_congr rfl unit
      _ = 4 := by simp [size]
  have outside : ∑ v ∈ sᶜ, (w v : ℕ) = 2 := by
    have := Finset.sum_add_sum_compl s (fun v => (w v : ℕ))
    omega
  by_cases allUnit : ∀ v, (w v : ℕ) = 1
  · simp [allUnit] at hc1 hc2
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have b := forest_pairs G forest
    rw [hc1, hc2] at b
    exact (by decide : ¬(Nat.choose 6 2 + 1 ≤ 9 + 6)) b
  · obtain ⟨a,ha⟩ := not_forall.mp allUnit
    have hac : a ∈ sᶜ := Finset.mem_compl.mpr fun h => ha (unit a h)
    have split := Finset.add_sum_erase sᶜ (fun v => (w v : ℕ)) hac
    have aw := (w a).property
    have aBound : (w a : ℕ) ≤ 2 := outside ▸ Finset.single_le_sum (f := fun v => (w v : ℕ)) (fun _ _ => Nat.zero_le _) hac
    have weightA : (w a : ℕ) = 2 := le_antisymm aBound (lt_of_le_of_ne aw (Ne.symm ha))
    have rest : ∑ v ∈ sᶜ.erase a, (w v : ℕ) = 0 := by omega
    have other {v : V} (h : v ≠ a) : v ∈ s := by
      by_contra hv
      have hv' : v ∈ sᶜ.erase a := Finset.mem_erase.mpr ⟨h, Finset.mem_compl.mpr hv⟩
      have bound := Finset.single_le_sum (f := fun v => (w v : ℕ)) (fun _ _ => Nat.zero_le _) hv'
      have p := (w v).property
      rw [rest] at bound
      exact (Nat.not_lt_zero _) (lt_of_lt_of_le p bound)
    let pairs := independentLevel G 2
    have excl : pairs.filter (fun t => a ∉ t) = s.powersetCard 2 := by
      ext t
      simp only [pairs, Finset.mem_filter, mem_setsOfSize, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hcard,_⟩,h⟩
        exact ⟨fun v hv => other fun e => h (e ▸ hv), hcard⟩
      · rintro ⟨hsub,hcard⟩
        exact ⟨⟨hcard,ind.mono (by exact_mod_cast hsub)⟩,
          fun h => (Finset.mem_compl.mp hac) (hsub h)⟩
    have exclSum : ∑ t ∈ s.powersetCard 2, tileWeight t = 6 := by
      calc
        _ = ∑ _t ∈ s.powersetCard 2, 1 := Finset.sum_congr rfl fun t ht =>
          Finset.prod_eq_one fun v hv => unit v ((Finset.mem_powersetCard.mp ht).1 hv)
        _ = 6 := by simp [Finset.card_powersetCard, size]; decide
    have dvd : 2 ∣ ∑ t ∈ pairs.filter (fun t => ¬a ∉ t), tileWeight t :=
      Finset.dvd_sum fun t ht => by
        have hat : a ∈ t := not_not.mp (Finset.mem_filter.mp ht).2
        exact weightA ▸ Finset.dvd_prod_of_mem (fun v => (w v : ℕ)) hat
    have splitPairs := Finset.sum_filter_add_sum_filter_not pairs (fun t => a ∉ t) tileWeight
    rw [excl, exclSum] at splitPairs
    change ∑ t ∈ pairs, tileWeight t = 9 at hc2
    omega



private theorem fork_profile_eval :
    usingSide {(0,-1),(-1,-1),(1,-2)} (side (0,-1) 1) = (1+(1+X))^2 ∧
    avoidingSide {(0,-1),(-1,-1),(1,-2)} (side (0,-1) 1) = 1+X := by
  let L : System := {(0,-1)+dir (1+2)}
  let R : System := {(0,-1)+dir (1+4)}
  have hl : Growth ((0,-1)+dir (1+2)) (1+2+3) L := .leaf
  have hr : Growth ((0,-1)+dir (1+4)) (1+4+3) R := .leaf
  have eq : insert (0,-1) (L ∪ R) = ({(0,-1),(-1,-1),(1,-2)} : System) := by decide
  have t : Catacondensed (insert (0,-1) (L ∪ R)) :=
    (Growth.fork (a := (0,-1)) (i := 1) hl hr).catacondensed_of_subset hex6_catacondensed (by decide)
  have h := fork_profile (a := (0,-1)) (i := 1) hl hr t
  obtain ⟨l,m⟩ := leaf_profile ((0,-1)+dir (1+2)) (1+2+3)
  obtain ⟨r,n⟩ := leaf_profile ((0,-1)+dir (1+4)) (1+4+3)
  rw [side_add_opposite] at l m r n
  rw [← eq]
  rw [l,m,r,n,mul_one,mul_one] at h
  simpa only [pow_two] using h

theorem hex6_zzPoly : zzPoly forkSix = 22 + 43*X + 30*X^2 + 9*X^3 + X^4 := by
  let B : System := {(0,-1),(-1,-1),(1,-2)}
  let C := insert (0,0) B
  let D := insert (0,1) C
  have e : forkSix = insert (1,1) D := by decide
  have b : Growth (0,-1) 1 B := by
    have f : B = insert (0,-1) (({(-1,-1)} : System) ∪ {(1,-2)}) := by decide
    rw [f]
    exact .fork .leaf .leaf
  have c : Growth (0,0) 1 C := .straight b
  have d : Growth (0,1) 0 D := .right c
  have t := hex6_catacondensed
  obtain ⟨bc,bd⟩ := fork_profile_eval
  obtain ⟨cu,cv⟩ := straight_profile (a := (0,0)) (i := 1) (B := B) b
    (c.catacondensed_of_subset t (by decide))
  obtain ⟨du,dv⟩ := angular_profile (a := (0,1)) (i := 0) (B := C) (k := 4)
    (Or.inr rfl) c (d.catacondensed_of_subset t (by decide))
  rw [e] at t ⊢
  obtain ⟨u,v⟩ := angular_profile (a := (1,1)) (i := 1) (B := D) (k := 2)
    (Or.inl rfl) d t
  rw [split_on_edge _ (side (1,1) 1),u,v]
  have e₁ : side (1,1) (1+2) = side (0,1) 0 := by decide
  have e₂ : side (0,1) (0+4) = side (0,0) 1 := by decide
  have e₃ : side (0,0) (1+3) = side (0,-1) 1 := by decide
  rw [e₁,du,dv,e₂,cu,cv,e₃,bc,bd]
  ring

end FormalChemResearch.ZZ.Blocks
