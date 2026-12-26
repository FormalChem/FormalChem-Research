module

public import FormalChemResearch.LowerEndotacticPersistence.Classical

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter MeasureTheory LowerEndotacticPersistence.Affine
open scoped Classical

variable {n : ℕ} {R L : Type*}

/-- Stoichiometric network, class map and the affine kinetic data.
The kinetic order is determined by these data in Regime 2A. -/
structure Regime (N : Network (Fin n) R) (cl : R → L) where
  D : Vec n
  α : L → ℝ
  c : L → Vec n
  pos : ∀ i, 0 < D i
  scale : ∀ l, 0 < α l

def Classwise (N : Network (Fin n) R) (cl : R → L) :=
  ∀ w : Vec n, 0 ≤ w → ∀ e, w ⬝ᵥ N.change e < 0 →
    ∃ j, cl j = cl e ∧ 0 < w ⬝ᵥ N.change j ∧ w ⬝ᵥ N.src j < w ⬝ᵥ N.src e

variable {N : Network (Fin n) R} {cl : R → L}

theorem single_class [Fintype R] : Classwise N (fun _ => ()) ↔ N.IsLowerEndotactic := by
  simp only [Classwise,Network.isLowerEndotactic_iff_witness,true_and]

namespace Regime
variable (G : Regime N cl)

def transform (e : R) (v : Vec n) : Vec n :=
  fun i => G.α (cl e) * (G.D i * v i) + G.c (cl e) i

def order (e : R) := G.transform e (N.src e)

/-- Translate both endpoints by the same amount to encode generalized kinetics. -/
def kinetic : Network (Fin n) R :=
  ⟨G.order,fun e => G.order e + N.change e⟩

def edge (e : R) := (G.order e,G.transform e (N.dst e))

abbrev Image := ↥(Set.range G.edge)

def φ (e : R) : G.Image := ⟨G.edge e,e,rfl⟩

def imageNetwork : Network (Fin n) G.Image := ⟨fun q => q.val.1,fun q => q.val.2⟩

theorem onto (q : G.Image) : ∃ e, G.φ e = q := by
  obtain ⟨e,he⟩ := q.property
  exact ⟨e,Subtype.ext he⟩

theorem change_image (e : R) (i : Fin n) :
    G.imageNetwork.change (G.φ e) i = G.α (cl e) * (G.D i * N.change e i) := by
  simp [Network.change,imageNetwork,φ,edge,order,transform,mul_sub]

theorem dot_transform (r v : Vec n) (e : R) :
    r ⬝ᵥ G.transform e v = G.α (cl e) * ((G.D * r) ⬝ᵥ v) + r ⬝ᵥ G.c (cl e) := by
  simp only [transform,dotProduct,Pi.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_change (r : Vec n) (e : R) :
    r ⬝ᵥ G.imageNetwork.change (G.φ e) = G.α (cl e) * ((G.D * r) ⬝ᵥ N.change e) := by
  simp only [dotProduct,G.change_image,Pi.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype R]

theorem lowerEndotactic (hc : Classwise N cl) : G.imageNetwork.IsLowerEndotactic := by
  apply G.imageNetwork.isLowerEndotactic_iff_witness.mpr
  intro r hr q hq
  obtain ⟨e,rfl⟩ := G.onto q
  rw [G.dot_change] at hq
  obtain ⟨j,hj,hp,hs⟩ := hc (G.D * r) (fun i => mul_nonneg (G.pos i).le (hr i)) e
    (neg_of_mul_neg_right hq (G.scale _).le)
  refine ⟨G.φ j,by rw [G.dot_change]; exact mul_pos (G.scale _) hp,?_⟩
  change r ⬝ᵥ G.transform j (N.src j) < r ⬝ᵥ G.transform e (N.src e)
  rw [G.dot_transform,G.dot_transform,hj]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hs (G.scale _)) _

def fiber (q : G.Image) := Finset.univ.filter fun e => G.φ e = q

def weight (e : R) : ℝ := (G.α (cl e) * mon G.D (G.order e))⁻¹

def mergedRate (k : R → ℝ) (q : G.Image) := ∑ e ∈ G.fiber q, k e * G.weight e

theorem fiber_sum (k : R → ℝ) {x : Vec n} (hx : ∀ i, 0 < x i) :
    G.imageNetwork.field (G.mergedRate k) (G.D * x) = G.D * G.kinetic.field k x := by
  ext i
  simp only [Network.field, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ G.φ
    (fun e => G.D i * (k e * mon x (G.kinetic.src e) * G.kinetic.change e i))]
  apply Finset.sum_congr rfl
  intro q _
  unfold mergedRate fiber
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  obtain rfl := (Finset.mem_filter.mp he).2.symm
  have mm : mon (G.D * x) (G.order e) = mon G.D (G.order e) * mon x (G.order e) := by
    simp only [mon,Pi.mul_apply,Real.mul_rpow (G.pos _).le (hx _).le,Finset.prod_mul_distrib]
  rw [G.change_image]
  change k e * G.weight e * mon (G.D * x) (G.order e) * _ =
    G.D i * (k e * mon x (G.order e) * ((G.order e + N.change e) - G.order e) i)
  rw [mm,add_sub_cancel_left,weight]
  have hα := (G.scale (cl e)).ne'
  have hm := (mon_pos G.pos (G.order e)).ne'
  field_simp

theorem rate_transfer {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ ∀ k, RateBox a b k →
      RateBox u v (fun t => G.mergedRate (k t)) := by
  let W (q : G.Image) := ∑ e ∈ G.fiber q, G.weight e
  have wp (e) : 0 < G.weight e := inv_pos.mpr (mul_pos (G.scale _) (mon_pos G.pos _))
  have pos (q) : 0 < W q := by
    obtain ⟨e,he⟩ := G.onto q
    exact Finset.sum_pos (fun i _ => wp i) ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨l,u,hl,hlu,hW⟩ := finite_box W pos
  refine ⟨a*l,b*u,mul_pos ha hl,mul_le_mul hab hlu hl.le (ha.le.trans hab),fun k hk => ⟨?_,?_⟩⟩
  · exact fun q => Finset.aemeasurable_fun_sum _ fun e _ => (hk.1 e).mul_const _
  filter_upwards [hk.2] with t ht ht0 q
  constructor
  · refine (mul_le_mul_of_nonneg_left (hW q).1 ha.le).trans ?_
    unfold W mergedRate
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (ht ht0 e).1 (wp e).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hW q).2 (ha.le.trans hab))
    unfold W mergedRate
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (ht ht0 e).2 (wp e).le

end Regime
end LowerEndotacticPersistence
