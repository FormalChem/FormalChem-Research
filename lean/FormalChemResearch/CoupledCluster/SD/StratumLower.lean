module

public import FormalChemResearch.CoupledCluster.SD.StratumUpper
public import FormalChemResearch.CoupledCluster.SD.FibreRanks

@[expose] public section


noncomputable section
open Matrix MvPolynomial Module

namespace FormalChemResearch.CCSD

variable {K : Type} [Field K] {d v r k : ℕ}

theorem eval_residual (x : Var d v → K) (p : Pivot (Occ d 1) (Occ v 1) r) (i : Occ d 1)
    (j : Occ v 1) :
    eval x (p.residual (singleMatrix (S K)) i j) =
      p.residual (singleMatrix (x ∘ Sum.inl)) i j := by
  have he : (eval x).mapMatrix (p.block (singleMatrix (S K))) =
      p.block (singleMatrix (x ∘ Sum.inl)) := by
    ext; simp [Pivot.block,singleMatrix,S]
  unfold Pivot.residual
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply, map_sub,
    map_mul,map_sum,RingHom.map_det,he]
  have ha := (eval x).map_adjugate (p.block (singleMatrix (S K)))
  rw [he] at ha
  have hh (a b) : eval x ((p.block (singleMatrix (S K))).adjugate a b) =
      (p.block (singleMatrix (x ∘ Sum.inl))).adjugate a b :=
    congrArg (fun M => M a b) ha
  simp only [hh,Matrix.submatrix_apply]
  simp [singleMatrix,S]

def polyInc (K : Type) [Field K] (d v : ℕ) :
    Matrix (Exc d v 3) (Exc d v 2) (Poly K d v) :=
  Matrix.of fun (z : Exc d v 3) b => if h : inside b z then
    (-1)^crossings b (rest b z h (show 3=2+1 from rfl)) * S K (rest b z h rfl) else 0

theorem eval_inc_det (x : Var d v → K) (q : Pivot (Exc d v 3) (Exc d v 2) k) :
    eval x (q.block (polyInc K d v)).det = (q.block (incMatrix (x ∘ Sum.inl))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,Pivot.block,Pivot.block,submatrix_apply,
    submatrix_apply,inc_entry,polyInc,Matrix.of_apply]
  split <;> simp [S]

theorem rank_inc (s : Exc d v 1 → K) :
    (incMatrix s).rank + finrank K (multiplySingle s).ker = d.choose 2 * v.choose 2 := by
  rw [Matrix.rank,← Matrix.toLin'_apply',incMatrix,Matrix.toLin'_toMatrix',
    LinearMap.finrank_range_add_finrank_ker,finrank_pi,card_exc]

variable [CharZero K]

theorem ev_inc (x : Var d v → K) (z : Exc d v 3) :
    eval x (exterior K d v 3 z) = (incMatrix (x ∘ Sum.inl)).mulVec (eval x ∘ centered K) z := by
  rw [incMatrix,LinearMap.toMatrix'_mulVec, exterior_three,map_wedge]
  have he : eval x ∘ S K = x ∘ Sum.inl := by funext; simp [S]
  rw [he]
  rfl

variable [IsAlgClosed K]

theorem rank_patch_lower {m : ℕ} (x : Var d v → K) (hx : x ∈ rankStratum K d v r)
    (hr : (incMatrix (x ∘ Sum.inl)).rank = k)
    (hk : ∀ s : Exc d v 1 → K, (singleMatrix s).rank = r → (incMatrix s).rank ≤ k)
    (extra : Fin m → Poly K d v) (he : ∀ i, eval x (extra i) = 0)
    (hc : ∀ y : Var d v → K, (∀ z, eval y (exterior K d v 3 z) = 0) →
      (∀ i, eval y (extra i) = 0) → y ∈ ccsdZeroLocus K d v) :
    ccsdVars d v ≤ krullDim (rankStratum K d v r) + ((d-r)*(v-r) + (k+m)) := by
  classical
  obtain ⟨p,hp⟩ := Pivot.exists_of_rank _ hx.2
  obtain ⟨q,hq⟩ := Pivot.exists_of_rank _ hr
  let f : p.Omitted ⊕ (Fin k ⊕ Fin m) → Poly K d v :=
    Sum.elim (fun a => p.residual (singleMatrix (S K)) a.1.val a.2.val)
      (Sum.elim (fun i => exterior K d v 3 (q.row i)) extra)
  let g := sMinor K p * (q.block (polyInc K d v)).det
  have hg (y : Var d v → K) : eval y g ≠ 0 ↔
      (p.block (singleMatrix (y ∘ Sum.inl))).det ≠ 0 ∧
      (q.block (incMatrix (y ∘ Sum.inl))).det ≠ 0 := by
    rw [show g = _ from rfl,map_mul,eval_inc_det,← aeval_eq_eval,eval_sMinor,mul_ne_zero_iff]
  have hfx : ∀ i, eval x (f i) = 0 := by
    rintro (a | i | i)
    · unfold f
      rw [Sum.elim_inl,eval_residual,
        p.residual_zero _ hp hx.2.le]
      rfl
    · exact (mem_iff_exterior K x).mp hx.1 3 le_rfl _
    · exact he i
  have hu (y : Var d v → K) (hy : ∀ i, eval y (f i) = 0) (hgy : eval y g ≠ 0) :
      y ∈ rankStratum K d v r := by
    obtain ⟨h₁,h₂⟩ := (hg y).mp hgy
    have hs : (singleMatrix (y ∘ Sum.inl)).rank = r := by
      apply p.residual_rank _ h₁
      intro a
      rw [← eval_residual]
      exact hy (.inl a)
    refine ⟨hc y ?_ (fun i => hy (.inr (.inr i))),hs⟩
    have hL : (incMatrix (y ∘ Sum.inl)).mulVec (eval y ∘ centered K) = 0 := by
      apply q.kill _ h₂ (hk _ hs)
      intro i
      rw [← ev_inc]
      exact hy (.inr (.inl i))
    intro z
    rw [ev_inc,hL]
    rfl
  have hb := patch_lower f (rankStratum K d v r) x g hfx ((hg x).mpr ⟨hp,hq⟩) hu
  rw [card_var,Fintype.card_sum,Fintype.card_sum,p.omitted_card,Fintype.card_fin,
    Fintype.card_fin] at hb
  simpa only [Occ,Fintype.card_finset_len,Fintype.card_fin,Nat.choose_one_right] using hb

theorem stratum3_dim (x : Var 3 v → K) (hx : x ∈ rankStratum K 3 v r) :
    krullDim (rankStratum K 3 v r) = stratumBound3 v r := by
  let s := x ∘ Sum.inl
  have hr : r ≤ 3 := by
    rw [← hx.2]
    simpa [Occ,Fintype.card_finset_len] using (singleMatrix s).rank_le_card_height
  have hv : r ≤ v := by
    rw [← hx.2]
    simpa [Occ,Fintype.card_finset_len] using (singleMatrix s).rank_le_card_width
  have hl (t : Exc 3 v 1 → K) (h : (singleMatrix t).rank = r) :
      (incMatrix t).rank + (v-r).choose 3 = v.choose 3 := by
    have he := ccsd_three_fibre_ranks t
    rw [h] at he
    have hb := rank_inc t
    rw [show Nat.choose 3 2 = 3 by decide] at hb
    omega
  have hlx := hl s hx.2
  have hk (t : Exc 3 v 1 → K) (h : (singleMatrix t).rank = r) :
      (incMatrix t).rank ≤ (incMatrix s).rank := by have := hl t h; omega
  have h := rank_patch_lower x hx rfl hk (m := 0) Fin.elim0 (fun i => Fin.elim0 i) (by
    intro y hy _
    rw [mem_iff_exterior]
    intro k hk z
    have hh := Finset.card_le_univ z.1.val
    rw [z.1.property,Fintype.card_fin] at hh
    obtain rfl : k = 3 := by omega
    exact hy z)
  refine le_antisymm (three_stratum_upper K v r) ?_
  unfold ccsdVars at h
  rw [show Nat.choose 3 2 = 3 by decide] at h
  have hbase : 3*v = (3-r)*(v-r) + (r*v+(3-r)*r) := by
    rw [show (3-r)*(v-r) + (r*v+(3-r)*r) = (3-r)*((v-r)+r) + r*v by ring,
      Nat.sub_add_cancel hv,← add_mul,Nat.sub_add_cancel hr]
  have hsize := ccsd_three_fibre_ranks s
  rw [show (singleMatrix s).rank = r from hx.2] at hsize
  unfold stratumBound3
  unfold s at hlx
  omega

theorem stratum4_dim (x : Var 4 4 → K) (hx : x ∈ rankStratum K 4 4 r) :
    krullDim (rankStratum K 4 4 r) = stratumBound4 r := by
  let s := x ∘ Sum.inl
  have hr : r ≤ 4 := by
    rw [← hx.2]
    simpa [Occ,Fintype.card_finset_len] using (singleMatrix s).rank_le_card_height
  have hl (t : Four.Singles K) (h : (singleMatrix t).rank = r) :
      (incMatrix t).rank + (20 + Four.dualBound r) = 36 := by
    have he := rank_inc t
    rw [(ccsd_44_fibre_ranks t).1,h] at he
    exact he
  have hlx := hl s hx.2
  have hk (t : Four.Singles K) (h : (singleMatrix t).rank = r) :
      (incMatrix t).rank ≤ (incMatrix s).rank := by have := hl t h; omega
  have h := rank_patch_lower x hx rfl hk (m := 1) (fun _ => exterior K 4 4 4 Four.top4)
    (fun _ => (mem_iff_exterior K x).mp hx.1 4 (by decide) _) (fun y h3 h4 => Four.mem44 y h3 (h4 0))
  refine le_antisymm (four_stratum_upper K r) ?_
  rw [show ccsdVars 4 4 = 52 by decide] at h
  unfold stratumBound4
  unfold s at hlx
  interval_cases r <;> omega

end FormalChemResearch.CCSD
