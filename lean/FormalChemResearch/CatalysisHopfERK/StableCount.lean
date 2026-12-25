module

public import FormalChemResearch.CatalysisHopfERK.Cross
public import FormalChemResearch.CatalysisHopfERK.Interlace
public import FormalChemResearch.CatalysisHopfERK.Counts

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open RatesCurve

theorem stable_count {k : Rates (Fin 18)} {m : ℕ} (hk : Active k) (reg : (curve k).Regular m)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ y ∈ S, IsPos y ∧ Balance k y ∧ totals y = totals c ∧ (entries k y).det < 0) :
    S.card ≤ m+1 := by
  classical
  let s := (totals c).1
  let f := (totals c).2.2
  let r := (totals c).2.1
  let x := Branch.state k s f
  let R := fun y : State => y 1/y 2
  have hs : 0 < s := by
    unfold s totals
    have hp : ∀ i, 0 < c i := hc
    exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos
      (add_pos (hp 0) (hp 3)) (hp 4)) (hp 5)) (hp 6)) (hp 7)) (hp 8)) (hp 9)) (hp 10)) (hp 11)
  have hf : 0 < f := add_pos (add_pos (add_pos (hc 2) (hc 3)) (hc 4)) (hc 5)
  have path : Slope.Path k s f x :=
    ⟨fun _ hu => Branch.continuous_state reg hs hf hu,
     fun _ hu => Branch.properties hk reg hs hf hu⟩
  have recov (u : ℝ) (hu : 0 < u) : R (x u) = u :=
    (div_eq_iff (show x u 2 ≠ 0 from ((path.spec u hu).1 2).ne')).mpr
      (path.spec u hu).2.2.2.2
  have repr (y : State) (hy : y ∈ S) : 0 < R y ∧ y = x (R y) := by
    obtain ⟨p,b,t,_⟩ := hyp y hy
    have hr : 0 < R y := div_pos (p 1) (p 2)
    exact ⟨hr,path.unique hk hr p b (by rw [t]) (by rw [t]) rfl⟩
  have inj : Set.InjOn R (↑S) := by
    intro a ha b hb e
    exact (repr a ha).2.trans ((congrArg x e).trans (repr b hb).2.symm)
  have pts (u : ℝ) (hu : u ∈ S.image R) :
      0 < u ∧ (totals (x u)).2.1 = r ∧ (entries k (x u)).det < 0 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    rw [← (repr y hy).2]
    exact ⟨(repr y hy).1,by rw [(hyp y hy).2.2.1],(hyp y hy).2.2.2⟩
  obtain ⟨T,ct,ht⟩ := interlace (fun u => 0 < u ∧ (totals (x u)).2.1 = r) (S.image R)
    (fun u hu => ⟨(pts u hu).1,(pts u hu).2.1⟩) (by
      intro a ha b hb hab
      obtain ⟨pa,ea,da⟩ := pts a ha
      obtain ⟨_,eb,db⟩ := pts b hb
      obtain ⟨t,it,et⟩ := path.gap hk pa hab ea da eb db
      exact ⟨t,it,pa.trans it.1,et⟩)
  have ix : Set.InjOn x (↑T) := by
    intro a ha b hb eq
    rw [← recov a (ht a ha).1.1, ← recov b (ht b hb).1.1,eq]
  have bound := class_count hk reg hc (T.image x) (by
    intro y hy
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p,b,a,d,_⟩ := path.spec t (ht t h).1.1
    exact ⟨p,b,Prod.ext a (Prod.ext (ht t h).1.2 d)⟩)
  rw [Finset.card_image_of_injOn ix] at bound
  rw [Finset.card_image_of_injOn inj] at ct
  omega

open Polynomial

theorem erkFull_atMost_three_stable_posEquilibria {k : Rates (Fin 18)} (hk : PosRates k)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ x ∈ S, erkFullNet.PosCompatClass c x ∧ IsHurwitzStable erkFullNet k x) :
    S.card ≤ 3 := by
  have ha : Active k := ⟨(hk 4).le,fun i _ => hk i⟩
  have ht : TopTerm (A k) 1 :=
    ((TopTerm.const (mul_pos (hk 4) (add_pos (hk 16) (hk 17)))).mul TopTerm.var).plus
      (by rw [natDegree_C]; decide)
  apply stable_count ha (regular ha ht) hc S
  intro x hx
  obtain ⟨h,he,hs⟩ := hyp x hx
  rw [reduced_full] at hs
  exact ⟨he.1,(stationary_iff k x).mp he.2,(classFull x c).mp h.2,Slope.hurwitz_det _ hs⟩

theorem erkKonZero_atMost_two_stable_posEquilibria {k : Rates (Fin 17)} (hk : PosRates k)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ x ∈ S, erkKonZeroNet.PosCompatClass c x ∧ IsHurwitzStable erkKonZeroNet k x) :
    S.card ≤ 2 := by
  have ha := active_insertZero hk
  have ht : TopTerm (A (insertZero k)) 0 := by
    unfold A
    rw [show insertZero k 4 = 0 by rfl, zero_mul, map_zero, zero_mul, zero_add]
    exact TopTerm.const (mul_pos (hk 16) (hk 14))
  apply stable_count ha (regular ha ht) hc S
  intro x hx
  obtain ⟨h,he,hs⟩ := hyp x hx
  rw [reduced_deleted] at hs
  exact ⟨he.1,(stationary_iff_deleted k x).mp he.2,(classKonZero x c).mp h.2,Slope.hurwitz_det _ hs⟩

end CatalysisHopfERK.ERK
