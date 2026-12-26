module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Contraction

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000


def archivedBox (X : Point) : Prop :=
  Gauge X ∧ ∀ (i : Fin 8) (k : Fin 3), |X i k - V2.reference i k| ≤ 1/268435456

/-- Outward dyadic intervals recorded after the two 160-bit refinements. -/
def criticalLower : Point := ![
  ![0, 0, 0],
  ![(1464958077840574610306916702506761998869744680541/1461501637330902918203684832716283019655932542976), 0, 0],
  ![(119793958792355846758285390308542071839458988275/91343852333181432387730302044767688728495783936), (1389470535882271350473317088274231115448459485687/1461501637330902918203684832716283019655932542976), 0],
  ![(732479038920287305153458351229588628681688375907/1461501637330902918203684832716283019655932542976), (2252947390621494885665438379618037982665759733929/1461501637330902918203684832716283019655932542976), (-5973206059380466286978328763055857426007839201/730750818665451459101842416358141509827966271488)],
  ![(-451745262837118937825649542465785272902550900391/1461501637330902918203684832716283019655932542976), (1389470535882271350473317088272817570023430840329/1461501637330902918203684832716283019655932542976), (-51208945983604032079/730750818665451459101842416358141509827966271488)],
  ![(183119759730071826288364587807059030575610585597/365375409332725729550921208179070754913983135744), (254057278172660163937853927874778998486591593919/365375409332725729550921208179070754913983135744), (371824377081013629543960153658475846656826934777/730750818665451459101842416358141509827966271488)],
  ![(183119759730071826288364587805796436082187619693/365375409332725729550921208179070754913983135744), (250571669750630398671739556585944882850870862403/365375409332725729550921208179070754913983135744), (-186742055739242881162958609926531771645393190489/365375409332725729550921208179070754913983135744)],
  ![(732479038920287305153458351246650636961246666999/1461501637330902918203684832716283019655932542976), (-356768941844929545725225703076572955211417771657/1461501637330902918203684832716283019655932542976), (1206833581743422707535598448918382260644019880799/1461501637330902918203684832716283019655932542976)]]
def criticalUpper : Point := ![
  ![0, 0, 0],
  ![(732479038920287305153458351259503533258842440093/730750818665451459101842416358141509827966271488), 0, 0],
  ![(1916703340677693548132566244976517520497032667833/1461501637330902918203684832716283019655932542976), (86841908492641959404582318018398409561779871453/91343852333181432387730302044767688728495783936), 0],
  ![(183119759730071826288364587820823884218408988735/365375409332725729550921208179070754913983135744), (2252947390621494885665438379664514700590211167189/1461501637330902918203684832716283019655932542976), (-5973206059380466286978328652005349986000587321/730750818665451459101842416358141509827966271488)],
  ![(-225872631418559468912824771210818266250387641037/730750818665451459101842416358141509827966271488), (694735267941135675236658544147893957967507518207/730750818665451459101842416358141509827966271488), (51208781856413283753/730750818665451459101842416358141509827966271488)],
  ![(366239519460143652576729175642324143524275744663/730750818665451459101842416358141509827966271488), (1016229112690640655751415711581572556450680042695/1461501637330902918203684832716283019655932542976), (743648754162027259087920307409592632564360894757/1461501637330902918203684832716283019655932542976)],
  ![(732479038920287305153458351289698979999307973441/1461501637330902918203684832716283019655932542976), (1002286679002521594686958226430672891005910466173/1461501637330902918203684832716283019655932542976), (-746968222956971524651834439606477919572098243885/1461501637330902918203684832716283019655932542976)],
  ![(732479038920287305153458351266232675323211872089/1461501637330902918203684832716283019655932542976), (-89192235461232386431306425719788401834875320427/365375409332725729550921208179070754913983135744), (1206833581743422707535598448990741343473891209041/1461501637330902918203684832716283019655932542976)]]

theorem tiny_coord {X : Point} (h : Tiny X) (i : Fin 8) (k : Fin 3) :
    |X i k-seed i k| ≤ 1/10^51 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact ((coordinate (X-seed) i k).trans h.2).trans (by norm_num)

theorem ref_bounds (i : Fin 8) (k : Fin 3) :
    |seed i k-V2.reference i k| ≤ 1/10^9 := by
  fin_cases i <;> fin_cases k <;> norm_num [seed,V2.reference,abs_le]

theorem tiny_archived {X : Point} (h : Tiny X) : archivedBox X := by
  refine ⟨h.1,fun i k => ?_⟩
  exact (abs_sub_le _ (seed i k) _).trans (by linarith only [tiny_coord h i k,ref_bounds i k])

theorem tiny_critical {X : Point} (h : Tiny X) : criticalLower ≤ X ∧ X ≤ criticalUpper := by
  have aux (i : Fin 8) (k : Fin 3) :
      criticalLower i k ≤ X i k ∧ X i k ≤ criticalUpper i k := by
    by_cases hi : i.val ≤ k.val
    · have hz := (gauge_iff X).mp h.1 i k hi
      rw [hz]
      fin_cases i <;> fin_cases k <;> norm_num [criticalLower,criticalUpper] at *
    have hc : criticalLower i k + 1/10^51 ≤ seed i k ∧
        seed i k + 1/10^51 ≤ criticalUpper i k := by
      fin_cases i <;> fin_cases k <;> norm_num [criticalLower,criticalUpper,seed] at *
    have hb := abs_le.mp (tiny_coord h i k)
    constructor <;> linarith only [hc.1,hc.2,hb.1,hb.2]
  exact ⟨fun i k => (aux i k).1,fun i k => (aux i k).2⟩

theorem archived_wide {X : Point} (h : archivedBox X) : Wide X := by
  have b (i : Fin 8) (k : Fin 3) : ((X-seed) i k)^2 ≤ (1/10^8:ℝ)^2 := by
    have hv := abs_sub_le (X i k) (V2.reference i k) (seed i k)
    rw [abs_sub_comm (V2.reference i k)] at hv
    have ha : |X i k - seed i k| ≤ 1/10^8 := by linarith only [h.2 i k,hv,ref_bounds i k]
    simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  exact ⟨h.1,(sum_le_sum fun i _ => sum_le_sum fun k _ => b i k).trans (by norm_num)⟩

theorem stationary_of_fixed {X : Point} (hx : Tiny X) (h : newton X = X) : Stationary X := by
  have hz : reduced X = 0 := by
    have ht : stepSize • reduced X = 0 := sub_eq_self.mp h
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num [stepSize])
  have h1 : X 1 0 ≠ 0 := by
    have a := abs_le.mp (tiny_coord hx 1 0)
    norm_num [seed] at a
    linarith
  have h2 : X 2 1 ≠ 0 := by
    have a := abs_le.mp (tiny_coord hx 2 1)
    norm_num [seed] at a
    linarith
  intro D
  obtain ⟨V,hV,he⟩ := chart_direction hx.1 h1 h2 D
  have hd := derivative (near_free hx.wide.near) D
  rw [← he,reduced_work hV,hz,show innerD 0 V = 0 by simp [innerD]] at hd
  exact hd

theorem fixed_of_stationary {X : Point} (hx : archivedBox X) (h : Stationary X) :
    newton X = X := by
  have hg : Gauge (reduced X) := by
    rw [gauge_iff]
    intro i k hi
    simp [reduced,not_lt.mpr hi]
  have e := (derivative (near_free (archived_wide hx).near) (reduced X)).unique (h _)
  rw [reduced_work hg,show innerD (reduced X) (reduced X) = frobSq (reduced X)
      by simp [innerD,frobSq,sq]] at e
  apply fixed_of_zero
  by_contra hn
  exact (length_pos hn).ne' e

theorem unique_stationary : ∃! X : Point, archivedBox X ∧ Stationary X := by
  obtain ⟨X,hX,e⟩ := exists_fixed
  exact ⟨X,⟨tiny_archived hX,stationary_of_fixed hX e⟩,fun Y hY =>
    unique (archived_wide hY.1) hX.wide (fixed_of_stationary hY.1 hY.2) e⟩

end
end Pure3DLJ8.Rigidity

namespace Pure3DLJ8
noncomputable section
open Rigidity

def exactEnergyLower : ℝ := -19821489192154760636229140601244399040831505628955 / 10^48
def exactEnergyUpper : ℝ := -19821489192154760636229140601244399040831505628953 / 10^48

theorem energy_width :
    exactEnergyUpper - exactEnergyLower = 2/10^48 ∧ exactEnergyUpper < U8 := by
  norm_num [exactEnergyLower,exactEnergyUpper,U8]

theorem stationary_energy {X : Point} (hx : Tiny X) (hs : Stationary X) :
    exactEnergyLower ≤ ljEnergy X ∧ ljEnergy X ≤ exactEnergyUpper := by
  have h := strong hx.wide.near hx.1 seed_gauge (small_diff hx.wide seed_tiny.wide)
  have e := (derivative (near_free hx.wide.near) (seed-X)).unique (hs _)
  rw [reduced_work (seed_gauge.sub hx.1)] at e
  have g := strong seed_near seed_gauge hx.1 (small_diff seed_tiny.wide hx.wide)
  have c : -1/10^48 ≤ innerD (reduced seed) (X-seed) := by
    have aux (i : Fin 8) (k : Fin 3) :
        -(1/10^125:ℝ) ≤ reduced seed i k * ((X-seed) i k) := by
      have ht : |reduced seed i k| ≤ 1/10^74 := by
        unfold reduced
        split_ifs
        · exact grad_seed i k
        · norm_num
      apply (abs_le.mp ?_).1
      rw [abs_mul]
      exact (mul_le_mul ht (tiny_coord hx i k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact le_trans (by norm_num) (sum_le_sum fun i _ => sum_le_sum fun k _ => aux i k)
  constructor
  · have t : exactEnergyLower = seedLower - 1/10^48 := by norm_num [exactEnergyLower,seedLower]
    linarith only [g,c,t,energy_seed.1,length_nonneg (X-seed)]
  · change ljEnergy X ≤ seedUpper
    linarith only [h,e,energy_seed.2,length_nonneg (seed-X)]

end
end Pure3DLJ8
