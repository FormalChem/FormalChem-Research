module

public import FormalChemResearch.EnzymeCRNT.Blocks
public import FormalChemResearch.EnzymeCRNT.Singular

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Triple
open Chemlib.Dynamics.LaSalle Matrix
open scoped Fin.CommRing

variable {m r n : ℕ} [NeZero m] {σ : Assignment m r} (d : Triple σ)

def formMatrix (q : Coordinates σ n) : Square n :=
  let S := LinearMap.toMatrix' (d.slowMap.comp q.lift.toLinearMap)
  let X := LinearMap.toMatrix' (d.xMap.comp q.lift.toLinearMap)
  let C := LinearMap.toMatrix' (d.cMap.comp q.lift.toLinearMap)
  Sᵀ * baseP * S - Xᵀ * X - Cᵀ * C

theorem symmetric (q : Coordinates σ n) : (d.formMatrix q)ᵀ = d.formMatrix q := by
  simp [formMatrix,base_m3_isLyapunovWitness.1,Matrix.mul_assoc]

theorem form_eval (q : Coordinates σ n) (x y : Vec n) :
    x ⬝ᵥ (d.formMatrix q *ᵥ y) =
    d.slow (q.lift x) ⬝ᵥ (baseP *ᵥ d.slow (q.lift y)) -
      d.fastX (q.lift x) ⬝ᵥ d.fastX (q.lift y) -
      d.fastC (q.lift x) ⬝ᵥ d.fastC (q.lift y) := by
  simp only [formMatrix,Matrix.sub_mulVec,dotProduct_sub,← Matrix.mulVec_mulVec,
    dotProduct_mulVec x (Matrix.transpose _),vecMul_transpose]
  simp [slowMap,xMap,cMap]

theorem form_direction (q : Coordinates σ n) :
    ∃ v, 0 < v ⬝ᵥ (d.formMatrix q *ᵥ v) := by
  obtain ⟨z,hz,hx,hc,hs⟩ := d.seed
  refine ⟨q.read z,?_⟩
  rw [d.form_eval,q.right _ hz,hx,hc,hs]
  norm_num [baseP,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

def slowRate (p : KineticChoice m r) (z : Concentration m r) : Vec 5 :=
  let g := fun j => p.dc z (d.site j)
  let b := fun j => p.db σ z (d.site j)
  ![g 2-b 0,g 0-b 1,b 0-g 0,b 1-g 1,b 2-g 2]

def rate (p : KineticChoice m r) (z : Concentration m r) : ℝ :=
  let B := p.db σ z
  let G := p.dc z
  pairing baseP (d.slow z) (d.slowRate p z) -
    2 * ∑ i, (d.fastX z i * (G (i-1) - B i) + d.fastC z i * (B i - G i))

theorem projected_rate (q : Coordinates σ n) (p : KineticChoice m r) (hp : p.Positive)
    (v : Vec n) :
    d.slow (q.lift (p.J q *ᵥ v)) = d.slowRate p (q.lift v) := by
  have h := p.linearization q hp v
  have e (j) := d.pool_change (q.lift (p.J q *ᵥ v)) (p.dc (q.lift v))
    (fun i => by rw [(h i).1,(h i).2]; ring) j
  funext j
  fin_cases j <;> norm_num [slow,slowRate,e,fun i => (h i).2]
  rfl

theorem rate_identity (q : Coordinates σ n) (p : KineticChoice m r) (hp : p.Positive)
    (v : Vec n) :
    quadratic (symPart (p.J q) (d.formMatrix q)) v = d.rate p (q.lift v) := by
  let w := p.J q *ᵥ v
  have eq (i) :=
    p.linearization q hp v i
  have hx (i) : d.fastX (q.lift v) i * d.fastX (q.lift w) i =
      d.fastX (q.lift v) i * (p.dc (q.lift v) (i-1) - p.db σ (q.lift v) i) := by
    unfold fastX w
    split
    · simp
    · rw [(eq i).1]
  have hc (i) : d.fastC (q.lift v) i * d.fastC (q.lift w) i =
      d.fastC (q.lift v) i * (p.db σ (q.lift v) i - p.dc (q.lift v) i) := by
    unfold fastC w
    split
    · simp
    · rw [(eq i).2]
  rw [quadratic,symPart,Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_mulVec v (p.J q)ᵀ,vecMul_transpose,d.form_eval,d.form_eval,
    d.projected_rate q p hp v]
  rw [dotProduct_comm (d.fastX (q.lift w)),dotProduct_comm (d.fastC (q.lift w))]
  unfold w at hx hc ⊢
  simp only [rate,pairing,Finset.sum_add_distrib,dotProduct,hx,hc]
  ring
