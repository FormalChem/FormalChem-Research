module

public import FormalChemResearch.CatalysisHopfERK.Reweight

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

variable {C R : Type*} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]
  {N : ReactionNetwork (Fin 2) C R} {f r o : R} {a b : ℕ}

theorem two_species_containment (h : Motif N f r o a b) {k : Rates R} {x : V2}
    (hk : PosRates k) (he : N.IsPosEquilibrium k x) :
    ∃ k' y, PosRates k' ∧ (omitChannel N r).IsPosEquilibrium k' y ∧
      (massActionJac (omitChannel N r) k' y).charpoly = (massActionJac N k x).charpoly := by
  let g := flow N k x
  let G := strip g f r
  let d := elasticity N G 0 0
  have hg : ∀ i, 0 < g i := flow_pos N hk he.1
  obtain ⟨bal,j1,j2,j3⟩ := h.components g
  have e0 : ∑ i, g i*N.rxnVec i 1 = 0 :=
    (N.massActionVF_apply k x 1).symm.trans (congrFun he.2 1)
  have ef : g f = g o + g r := by linarith
  have df : G f = g o := by simp [G,strip,h.fr,ef]
  have dr : G r = 0 := by simp [G,strip,h.fr.symm]
  have do' : G o = g o := by simp [G,strip,h.fo.symm,h.ro.symm]
  have ed : elasticity N g 0 0 = d - a^2*g r := by
    unfold d G
    rw [strip_elasticity h]
    ring
  let u := (x 0)⁻¹
  let w := (x 1)⁻¹
  have hu := inv_pos.mpr (he.1 0)
  have hw := inv_pos.mpr (he.1 1)
  obtain ⟨U,W,p,q,matchP⟩ := planar_charpoly_containment a b d u w (g o) (g r) hu hw (hg o) (hg r)
  let y : V2 := ![U⁻¹,W⁻¹]
  have py : IsPos y := by intro i; fin_cases i <;> norm_num [y] <;> assumption
  obtain ⟨k',hp,hy,floweq⟩ := h.reweight hk he py
  refine ⟨k',y,hp,hy,?_⟩
  have j (i l : Fin 2) : massActionJac N k x i l = elasticity N g i l * (x l)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff (he.1 l).ne').mpr (planar_entry N k x i l)
  have j' (i l : Fin 2) : massActionJac (omitChannel N r) k' y i l = elasticity N G i l * (y l)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (py l).ne').mpr
    rw [deleted_entry,floweq]
  obtain ⟨_,e1,e2,e3⟩ := h.components G
  have eq : massActionJac N k x =
      !![(d-a^2*g r)*u,(a*g r+b*g o)*w; a*(g o+g r)*u,-(g o+g r)*w] := by
    ext i l
    rw [j]
    fin_cases i <;> fin_cases l <;> norm_num [ed,j1,j2,j3,ef,u,w,add_comm]
  have eq' : massActionJac (omitChannel N r) k' y =
      !![d*U,b*g o*W;a*g o*U,-g o*W] := by
    ext i l
    rw [j']
    fin_cases i <;> fin_cases l <;> norm_num [y,d,e1,e2,e3,df,dr,do']
  rw [eq,eq']
  exact matchP

def RealizesReduced (N : ReactionNetwork (Fin 2) C R) (p : ℝ[X]) :=
  ∃ k x, PosRates k ∧ N.IsPosEquilibrium k x ∧
    (massActionJac N k x).charpoly = X^(2-Module.finrank ℝ N.stoichSubspace)*p

theorem planar_reduced_containment (h : Motif N f r o a b) {p : ℝ[X]}
    (hp : RealizesReduced N p) : RealizesReduced (omitChannel N r) p := by
  obtain ⟨k,x,hk,hx,eq⟩ := hp
  obtain ⟨k',y,hk',hy,cp⟩ := two_species_containment h hk hx
  exact ⟨k',y,hk',hy,by rw [cp,removal_preserves_stoich h.fr h.reverse_vector,eq]⟩

end CatalysisHopfERK.FeliuKaihnsa
