module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.PairHessian
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete.Stiffness

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel GeneralRigidityUniqueness LJ2DSeparationAndWitness Set
namespace MorseAnd2DLJ.Slice
open Rhombus
noncomputable section

def along (Y D : Config 2 4) (t : ℝ) : Config 2 4 := fun i j => Y i j + t*D i j

def total (f : ℝ → ℝ → ℝ → ℝ → ℝ) (Y D : Config 2 4) (t : ℝ) :=
  ∑ e ∈ unorderedPairs 4, f (sqDist Y e.1 e.2) (proj Y D e.1 e.2) (sqDist D e.1 e.2) t

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_cs (Y D : Config 2 4) (i j : Fin 4) :
    (proj Y D i j)^2 ≤ sqDist Y i j * sqDist D i j := by
  simp only [sqDist,proj,Fin.sum_univ_two]
  linarith only [sq_nonneg ((Y i 0-Y j 0)*(D i 1-D j 1)-(Y i 1-Y j 1)*(D i 0-D j 0))]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_path (Y D : Config 2 4) (i j : Fin 4) (t : ℝ) :
    sqDist (along Y D t) i j = q (sqDist Y i j) (proj Y D i j) (sqDist D i j) t := by
  simp only [sqDist,proj,along,q,Fin.sum_univ_two]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_line (Y D : Config 2 4) {t : ℝ} (hf : CollisionFree (along Y D t)) :
    HasDerivAt (fun x => ljEnergy 2 4 (along Y D x)) (total slope Y D t) t ∧
    HasDerivAt (total slope Y D) (total hess Y D t) t := by
  have e (p : Fin 4 × Fin 4) (hp : p ∈ unorderedPairs 4) :=
    derivatives (show 0 < q (sqDist Y p.1 p.2) (proj Y D p.1 p.2) (sqDist D p.1 p.2) t by
      rw [← _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_path]; exact hf _ _ (Finset.mem_filter.mp hp).2.ne)
  constructor
  · simp only [ljEnergy,_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_path,total]
    exact HasDerivAt.fun_sum (u:=unorderedPairs 4) (fun p hp => (e p hp).1)
  · exact HasDerivAt.fun_sum (u:=unorderedPairs 4) (fun p hp => (e p hp).2)

def box (a b : ℝ) : Prop :=
  a ∈ Icc (297/100:ℝ) (299/100) ∧ b ∈ Icc (1:ℝ) (1005/1000) ∧
  (a+b)/4 ∈ Icc (995/1000:ℝ) 1

set_option maxHeartbeats 1500000 in
theorem lower {a b : ℝ} (h : box a b) (D : Points 2 4)
    (hs : rigidSlice (diamond a b) D) (hr : frobSq D ≤ 1/10^8)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    CollisionFree (along (diamond a b) D t) ∧
    2*frobSq D ≤ total hess (diamond a b) D t := by
  let Y := diamond a b
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,s₁,s₂⟩ := h
  obtain ⟨d01,d23,d02,d03,d12,d13⟩ := distances (show 0 < a by linarith) (show 0 < b by linarith)
  have small (i j : Fin 4) (hne : i ≠ j) : sqDist D i j ∈ Icc (0:ℝ) (2/10^8) :=
    ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,by linarith [edgeBound D i j hne]⟩
  have side (i j : Fin 4) (hne : i ≠ j) (lo : 995/1000 ≤ sqDist Y i j)
      (hi : sqDist Y i j ≤ 1005/1000) :
      0 < sqDist (along Y D t) i j ∧
      28*(proj Y D i j)^2-6/5*frobSq D ≤ hess (sqDist Y i j) (proj Y D i j) (sqDist D i j) t := by
    have d := shift (by linarith : sqDist Y i j ≤ 3) (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_cs Y D i j) (small i j hne) ht
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_path Y D i j t]
    refine ⟨by linarith [d.1], le_trans ?_ (shortH (a:=sqDist Y i j) (p:=proj Y D i j)
      ⟨by linarith [d.1],by linarith [d.2]⟩ (small i j hne) ht)⟩
    linarith only [edgeBound D i j hne]
  have e02 := side 0 2 (by decide) (d02.symm ▸ s₁) (by change sqDist (diamond a b) _ _ ≤ _; linarith)
  have e03 := side 0 3 (by decide) (d03.symm ▸ s₁) (by change sqDist (diamond a b) _ _ ≤ _; linarith)
  have e12 := side 1 2 (by decide) (d12.symm ▸ s₁) (by change sqDist (diamond a b) _ _ ≤ _; linarith)
  have e13 := side 1 3 (by decide) (d13.symm ▸ s₁) (by change sqDist (diamond a b) _ _ ≤ _; linarith)
  have e23 := side 2 3 (by decide) (by change _ ≤ sqDist (diamond a b) _ _; linarith) (d23.symm ▸ b₂)
  have d := shift (show sqDist Y 0 1 ≤ 3 by rw [show Y = _ from rfl,d01]; linarith)
    (_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_cs Y D 0 1) (small 0 1 (by decide)) ht
  have z : sqDist Y 0 1 = a := d01
  have l := longH (a:=sqDist Y 0 1) (p:=proj Y D 0 1) (d:=sqDist D 0 1) (t:=t)
    ⟨by linarith [d.1],by linarith [d.2]⟩ (by
      unfold q
      linarith only [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_cs Y D 0 1]) (small 0 1 (by decide)).1
  have e01 : 0 < sqDist (along Y D t) 0 1 := by rw [_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_path Y D 0 1 t]; linarith [d.1]
  constructor
  · have pos (i j : Fin 4) (hij : i < j) : 0 < sqDist (along Y D t) i j := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;>
        first | exact e01 | exact e02.1 | exact e03.1 | exact e12.1 | exact e13.1 | exact e23.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with e|e
    · exact pos i j e
    · rw [show sqDist (along (diamond a b) D t) i j = sqDist (along Y D t) j i by
        simp only [Y,sqDist,Fin.sum_univ_two]; ring]
      exact pos j i e
  · have st := stiffness D (show 2 ≤ a by linarith) (show 4/5 ≤ b by linarith) hs
    change 2*frobSq D ≤ total hess Y D t
    norm_num [total,Pilot.pairs4]
    dsimp only at st
    linarith only [st,l,edgeBound D 0 1 (by decide),e02.2,e03.2,e12.2,e13.2,e23.2,
      (small 0 1 (by decide)).1]

theorem radial_hessian {a b : ℝ} (h : box a b) (D : Points 2 4)
    (hs : rigidSlice (diamond a b) D) (hr : frobSq D ≤ 1/10^8)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let Y := diamond a b
    HasDerivAt (fun x => ljEnergy 2 4 (along Y D x)) (total slope Y D t) t ∧
    HasDerivAt (total slope Y D) (total hess Y D t) t ∧
    2*frobSq D ≤ total hess Y D t := by
  obtain ⟨hf,hq⟩ := lower h D hs hr t ht
  exact ⟨(_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_line _ _ hf).1,(_ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_line _ _ hf).2,hq⟩

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_rise (f v w : ℝ → ℝ) (zero : v 0 = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t ∧ HasDerivAt v (w t) t ∧ 0 < w t) :
    f 0 < f 1 := by
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope f v zero_lt_one
    (fun t ht => (h t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).1)
  have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2.le
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope v w hx.1
    (fun t ht => (h t (sub ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (sub (Ioo_subset_Icc_self ht))).2.1)
  rw [zero,sub_zero,sub_zero,eq_div_iff hx.1.ne'] at ey
  rw [sub_zero,div_one] at ex
  linarith [mul_pos (h y (sub (Ioo_subset_Icc_self hy))).2.2 hx.1]

theorem strict {a b : ℝ} (h : box a b)
    (u : Curvature.g ((a+b)/4) = -Curvature.g a) (v : Curvature.g b = Curvature.g a)
    (D : Points 2 4) (hs : rigidSlice (diamond a b) D)
    (hp : 0 < frobSq D) (hr : frobSq D ≤ 1/10^8) :
    ljEnergy 2 4 (diamond a b) < ljEnergy 2 4 (along (diamond a b) D 1) := by
  have z : total slope (diamond a b) D 0 = 0 := by
    obtain ⟨d01,d23,d02,d03,d12,d13⟩ := distances (show 0 < a by linarith [h.1.1])
      (show 0 < b by linarith [h.2.1.1])
    norm_num [total,Pilot.pairs4,slope,q,d01,d23,d02,d03,d12,d13,u,v]
    norm_num [proj,diamond]
    ring
  have r := _ljp_Conjectures_MorseAnd2DLJ_LJ4Complete_Hessian_rise (fun t => ljEnergy 2 4 (along (diamond a b) D t)) _ (total hess (diamond a b) D) z
    (fun t ht => by
      obtain ⟨f,g,k⟩ := radial_hessian h D hs hr t ht
      exact ⟨f,g,by linarith⟩)
  rwa [show along (diamond a b) D 0 = diamond a b by funext i j; simp [along]] at r
end
end MorseAnd2DLJ.Slice
