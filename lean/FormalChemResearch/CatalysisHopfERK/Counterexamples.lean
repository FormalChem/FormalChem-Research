module

public import FormalChemResearch.CatalysisHopfERK.Imaginary
public import FormalChemResearch.CatalysisHopfERK.Hopf4
public import FormalChemResearch.CatalysisHopfERK.Hopf5

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open Filter Topology

theorem unit_pair : Pair (X^2+1) := by
  refine ⟨1,one_pos,?_⟩
  norm_num [IsRoot,Complex.I_sq]

theorem net5_unit :
    (massActionJac net5 (rates5 1) (species5 1)).charpoly = (X+10)*(X^2+1) := by
  rw [(net5_branch one_pos).2.2]
  norm_num [mono3]
  rw [show C (10:ℝ) = (10:ℝ[X]) by exact map_ofNat C 10]
  ring

theorem lvUnit_charpoly :
    (massActionJac (truncate netLV) (fun _ => 1) (fun _ => 1)).charpoly = (X+1)*(X^2+1) := by
  rw [truncate_matrix,jacLV,cubic]
  have h : withReverse (fun _ : Fin 4 => 1) 0 = ![1,1,1,1,0] := by
    funext i; fin_cases i <;> rfl
  norm_num [h,det_fin_three,mono3]
  ring

theorem net4Deleted_no_pair {x : V} {k : Rates (Fin 3)} (hk : PosRates k)
    (he : (truncate net4).IsPosEquilibrium k x) :
    ¬ Pair (leaf (massActionJac (truncate net4) k x)).charpoly := by
  intro hp
  have h := net4Deleted_coefficients he
  rw [h] at hp
  obtain ⟨ha,hb⟩ := pair_quadratic hp
  have neg := net4Deleted_trace_zero hk he (by rw [h]; simp [mono2,coeff_X_pow,ha])
  rw [h] at neg
  simp [mono2] at neg
  linarith

theorem net5Deleted_no_pair {x : V} {k : Rates (Fin 4)} (hk : PosRates k)
    (he : (truncate net5).IsPosEquilibrium k x) :
    ¬ Pair (massActionJac (truncate net5) k x).charpoly := by
  have pos := net5Deleted_hurwitz hk he
  rw [net5Deleted_coefficients he,cubic_hurwitz] at pos
  rw [net5Deleted_coefficients he]
  exact fun h => pos.ne' (pair_cubic h)

theorem netLVFull_no_pair {x : V} {k : Rates (Fin 5)} (hk : PosRates k)
    (he : netLV.IsPosEquilibrium k x) : ¬ Pair (massActionJac netLV k x).charpoly := by
  have pos := netLVFull_hurwitz hk he
  rw [netLVFull_coefficients he,cubic_hurwitz] at pos
  rw [netLVFull_coefficients he]
  exact fun h => pos.ne' (pair_cubic h)

theorem Crossing.pair {r n : ℕ} {N : ReactionNetwork (Fin 3) (Fin n) (Fin r)}
    {reduce : M3 → ℝ[X]} {k : ℝ → Rates (Fin r)} {x : ℝ → V}
    {a b : ℝ → ℝ} {speed : ℝ} (h : Crossing N reduce k x a b speed) :
    Pair (reduce (massActionJac N (k 1) (x 1))) := by
  obtain ⟨_,_,_,q,_,e⟩ := h.family.self_of_nhds
  rw [e,h.base,h.unit]
  refine ⟨1,one_pos,?_⟩
  norm_num [IsRoot,mono2,Complex.I_sq]

def AdmitsImaginaryPair {r n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin r))
    (reduce : M3 → ℝ[X]) : Prop :=
  ∃ k x, PosRates k ∧ N.IsPosEquilibrium k x ∧ Pair (reduce (massActionJac N k x))

def Realizes {r n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin r))
    (reduce : M3 → ℝ[X]) (p : ℝ[X]) :=
  ∃ k x, PosRates k ∧ N.IsPosEquilibrium k x ∧ reduce (massActionJac N k x) = p

def HasCrossing {r n : ℕ} (N : ReactionNetwork (Fin 3) (Fin n) (Fin r))
    (reduce : M3 → ℝ[X]) :=
  ∃ k x a b speed, Crossing N reduce k x a b speed

theorem no_crossing {r n : ℕ} {N : ReactionNetwork (Fin 3) (Fin n) (Fin r)}
    {reduce : M3 → ℝ[X]}
    (h : ∀ {x k}, PosRates k → N.IsPosEquilibrium k x → ¬ Pair (reduce (massActionJac N k x))) :
    ¬ HasCrossing N reduce := by
  rintro ⟨k,x,a,b,s,hc⟩
  obtain ⟨hp,he,_⟩ := hc.family.self_of_nhds
  exact h hp he hc.pair

theorem four_reaction_counterexamples :
    let red := fun J => (leaf J).charpoly
    HasCrossing net4 red ∧ ¬ HasCrossing (truncate net4) red ∧
    AdmitsImaginaryPair net4 red ∧ ¬ AdmitsImaginaryPair (truncate net4) red ∧
    Realizes net4 red (X^2+1) ∧ ¬ Realizes (truncate net4) red (X^2+1) := by
  obtain ⟨x,a,b,h,_,_⟩ := net4_crossing_family
  have e := net4_branch (s := 1) one_pos (by norm_num) (by norm_num)
  norm_num [rate4] at e
  refine ⟨⟨_,_,_,_,_,h⟩,no_crossing net4Deleted_no_pair,
    ⟨_,_,e.1,e.2.1,by dsimp only; rw [net4_reduced_charpoly]; exact unit_pair⟩,
    fun ⟨_,_,hk,hy,hp⟩ => net4Deleted_no_pair hk hy hp,
    ⟨_,_,e.1,e.2.1,net4_reduced_charpoly⟩,?_⟩
  rintro ⟨k,y,hk,hy,eq⟩
  apply net4Deleted_no_pair hk hy
  dsimp only at eq
  rw [eq]
  exact unit_pair

theorem five_reaction_counterexamples :
    HasCrossing net5 Matrix.charpoly ∧ ¬ HasCrossing (truncate net5) Matrix.charpoly ∧
    AdmitsImaginaryPair net5 Matrix.charpoly ∧
    ¬ AdmitsImaginaryPair (truncate net5) Matrix.charpoly ∧
    Realizes net5 Matrix.charpoly ((X+10)*(X^2+1)) ∧
    ¬ Realizes (truncate net5) Matrix.charpoly ((X+10)*(X^2+1)) := by
  obtain ⟨a,b,h⟩ := net5_crossing_family
  have e := net5_branch one_pos
  refine ⟨⟨_,_,_,_,_,h⟩,no_crossing net5Deleted_no_pair,
    ⟨_,_,e.1,e.2.1,by rw [net5_unit,← net5_unit]; exact h.pair⟩,
    fun ⟨_,_,hk,hy,hp⟩ => net5Deleted_no_pair hk hy hp,
    ⟨_,_,e.1,e.2.1,net5_unit⟩,?_⟩
  rintro ⟨k,y,hk,hy,eq⟩
  apply net5Deleted_no_pair hk hy
  rw [eq,← net5_unit]
  exact h.pair

theorem bimolecular_counterexamples :
    Realizes netLV Matrix.charpoly (mono3 3 1 2) ∧
    ¬ Realizes (truncate netLV) Matrix.charpoly (mono3 3 1 2) ∧
    Realizes (truncate netLV) Matrix.charpoly ((X+1)*(X^2+1)) ∧
    Pair ((X+1)*(X^2+1)) ∧ ¬ HasCrossing netLV Matrix.charpoly ∧
    (∀ k x, PosRates k → netLV.IsPosEquilibrium k x → ¬ Pair (massActionJac netLV k x).charpoly) := by
  refine ⟨?_,?_,?_,?_,no_crossing netLVFull_no_pair,fun _ _ => netLVFull_no_pair⟩
  · refine ⟨![1,1,1,2,1],fun _ => 1,?_,⟨fun _ => one_pos,?_⟩,?_⟩
    · intro i; fin_cases i <;> norm_num
    · rw [fieldLV]; funext i; fin_cases i <;> norm_num
    · rw [jacLV,cubic]; norm_num [det_fin_three]
  · rintro ⟨k,x,_,h,e⟩
    have hd := netLVDeleted_hurwitz h
    rw [e,cubic_hurwitz] at hd
    norm_num at hd
  · refine ⟨fun _ => 1,fun _ => 1,fun _ => one_pos,⟨fun _ => one_pos,?_⟩,lvUnit_charpoly⟩
    have h : withReverse (fun _ : Fin 4 => 1) 0 = ![1,1,1,1,0] := by
      funext i; fin_cases i <;> rfl
    rw [truncate_field,fieldLV,h]
    funext i; fin_cases i <;> norm_num
  · refine ⟨1,one_pos,?_⟩
    norm_num [IsRoot,Complex.I_sq]

end CatalysisHopfERK.FeliuKaihnsa
