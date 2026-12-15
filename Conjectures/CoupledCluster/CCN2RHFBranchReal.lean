import Conjectures.CoupledCluster.CCN2RHFBranchTransform
import Conjectures.CoupledCluster.CCN2Integrals

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (zero_mem one_mem)
open scoped Matrix.Norms.Elementwise
noncomputable section

def hX (R : ℝ) (i j : AO) :=
  ∑ a, n2CholeskyInvT R a i * ∑ b, n2CholeskyInvT R b j * n2SAOCoreH R a b

def gX (R : ℝ) (i j k l : AO) :=
  ∑ a, n2CholeskyInvT R a i * ∑ b, n2CholeskyInvT R b j *
    ∑ c, n2CholeskyInvT R c k * ∑ d, n2CholeskyInvT R d l * n2SAOERI R a b c d

def den (z : V) := 1 + z 0 * z 0 + z 1 * z 1

theorem den_ge (z : V) : 1 ≤ den z :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_self_nonneg _)) (mul_self_nonneg _)

def Expr.val (R : ℝ) (z : Pair → V) : Expr → ℝ
  | .unit => 1
  | .zero => 0
  | .x i j => n2CholeskyInvT R i j
  | .h i j => hX R i j
  | .g i j k l => gX R i j k l
  | .var b i => z b i
  | .add p q => val R z p + val R z q
  | .sub p q => val R z p - val R z q
  | .mul p q => val R z p * val R z q
  | .keep p => val R z p
  | .recip b => (den (z b))⁻¹

theorem Expr.smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {r : Y → ℝ} {z : Y → Pair → V}
    (hr : ContDiffOn ℝ 1 r S) (hm : Set.MapsTo r S n2Neighborhood)
    (hz : ∀ b, ContDiffOn ℝ 1 (fun x => z x b) S) (p : Expr) :
    ContDiffOn ℝ 1 (fun x => p.val (r x) (z x)) S := by
  have hi (i j : AO) := (contDiffOn_pi.mp (contDiffOn_pi.mp
    (n2CholeskyInvT_smooth.comp hr hm) i) j)
  have hv (b i : Pair) := (contDiffOn_piLp 2).mp (hz b) i
  induction p with
  | unit | zero => exact contDiffOn_const
  | var b i => exact hv b i
  | x i j => exact hi i j
  | h i j =>
    exact ContDiffOn.sum (s := Finset.univ) fun a _ => (hi a i).mul (ContDiffOn.sum (s := Finset.univ) fun b _ =>
      (hi b j).mul (((Sym.coreF a b).smooth.contDiffOn).comp hr hm))
  | g i j k l =>
    exact ContDiffOn.sum (s := Finset.univ) fun a _ => (hi a i).mul (ContDiffOn.sum (s := Finset.univ) fun b _ =>
      (hi b j).mul (ContDiffOn.sum (s := Finset.univ) fun c _ => (hi c k).mul (ContDiffOn.sum (s := Finset.univ) fun d _ =>
        (hi d l).mul ((Sym.saoERIF a b c d).smooth.contDiffOn.comp hr hm))))
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb
  | keep _ h => exact h
  | recip b =>
    have h : ContDiffOn ℝ 1 (fun x => den (z x b)) S :=
      (contDiffOn_const.add ((hv b 0).mul (hv b 0))).add ((hv b 1).mul (hv b 1))
    exact h.inv fun x _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (den_ge _))

namespace Jet

def Valid (x : ℝ) (p : Jet) (f : ℝ → ℝ) :=
  p.val.Mem x (f 0) ∧ ∃ d, HasDerivAt f d 0 ∧ p.slope.Mem x d

variable {x : ℝ} {p q : Jet} {f g : ℝ → ℝ}

theorem constant {u : TM} {v : ℝ} (h : u.Mem x v) :
    Valid x (fixed u) (fun _ => v) := ⟨h,0,hasDerivAt_const _ _,zero_mem _⟩

theorem Valid.add (a : Valid x p f) (b : Valid x q g) :
    Valid x (p.add q) (fun t => f t + g t) := by
  obtain ⟨ha,_,da,sa⟩ := a
  obtain ⟨hb,_,db,sb⟩ := b
  exact ⟨TM.mem_add ha hb,_,da.add db,TM.mem_add sa sb⟩

theorem Valid.sub (a : Valid x p f) (b : Valid x q g) :
    Valid x (p.sub q) (fun t => f t - g t) := by
  obtain ⟨ha,_,da,sa⟩ := a
  obtain ⟨hb,_,db,sb⟩ := b
  exact ⟨TM.mem_sub ha hb,_,da.sub db,TM.mem_sub sa sb⟩

theorem Valid.mul (a : Valid x p f) (b : Valid x q g) (hx : |x| ≤ 1) :
    Valid x (p.mul q) (fun t => f t * g t) := by
  obtain ⟨ha,_,da,sa⟩ := a
  obtain ⟨hb,_,db,sb⟩ := b
  exact ⟨TM.mem_mul hx ha hb,_,da.fun_mul db,
    TM.mem_add (TM.mem_mul hx sa hb) (TM.mem_mul hx ha sb)⟩

theorem Valid.keep (a : Valid x p f) : Valid x p.keep f := by
  obtain ⟨h,_,d,s⟩ := a
  exact ⟨stored h,_,d,stored s⟩

theorem Valid.recip (a : Valid x p f) (hx : |x| ≤ 1) (h : 1 ≤ f 0) (l : List ℤ) :
    Valid x (p.recip l) (fun t => (f t)⁻¹) := by
  obtain ⟨ha,d,da,sa⟩ := a
  have hv := stored (N2TM.invTM1_sound (l := l) hx ha h)
  refine ⟨hv,_,da.inv (by linarith : f 0 ≠ 0),?_⟩
  have ht := stored (TM.mem_neg (TM.mem_mul hx sa (TM.mem_mul hx hv hv)))
  rw [show -d / f 0 ^ 2 = -(d * ((f 0)⁻¹ * (f 0)⁻¹)) by rw [div_eq_mul_inv,← inv_pow,sq,neg_mul]]
  exact ht

end Jet

structure Models (s : SubInt) (R : ℝ) : Prop where
  inv : ∀ i j, (invW s i j).model.Mem (coordSub s R) (n2CholeskyInvT R i j)
  h : ∀ i j, (ht s i j).Mem (coordSub s R) (hX R i j)
  g : ∀ i j k l, (gt s i j k l).Mem (coordSub s R) (gX R i j k l)

attribute [local irreducible] gX hX gt ht invW n2CholeskyInvT in
theorem Expr.valid {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s)
    (hm : Models s R) {z : ℝ → Pair → V} {u : Pair → Pair → Jet}
    (hz : ∀ b i, Jet.Valid (coordSub s R) (u b i) (fun t => z t b i))
    (hint : Pair → List ℤ) (p : Expr) :
    Jet.Valid (coordSub s R) (p.jet s u hint) (fun t => p.val R (z t)) := by
  have hx := coordSub_bound hR
  induction p with
  | unit => exact Jet.constant (one_mem _)
  | zero => exact Jet.constant (zero_mem _)
  | var b i => exact hz b i
  | x i j => exact Jet.constant (hm.inv i j)
  | h i j => exact Jet.constant (hm.h i j)
  | g i j k l =>
    simp only [Expr.jet, Expr.val]
    exact Jet.constant (hm.g i j k l)
  | add _ _ ha hb => exact ha.add hb
  | sub _ _ ha hb => exact ha.sub hb
  | mul _ _ ha hb => exact ha.mul hb hx
  | keep _ h => exact h.keep
  | recip b =>
    have h : Jet.Valid (coordSub s R) (denJet (u b 0) (u b 1)) (fun t => den (z t b)) :=
      ((Jet.constant (one_mem _)).add ((hz b 0).mul (hz b 0) hx)).add ((hz b 1).mul (hz b 1) hx)
    exact h.recip hx (den_ge _) (hint b)

end
end W4_CoupledCluster.CCN2RHFBranch
