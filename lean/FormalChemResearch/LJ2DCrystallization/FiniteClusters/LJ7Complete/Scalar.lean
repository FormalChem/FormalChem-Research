module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ.Seven
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 16384

/-- Squared distances in units of the equilibrium squared radius. -/
def unitDist (X : Config 2 7) (i j : Fin 7) := sqDist X i j / radiusSq

def potential (x : ℝ) :=
  (12211776/11952857)^2/x^6-2*(12211776/11952857)/x^3

theorem potential_eq (x : ℝ) : potential (x/radiusSq) = ljPair x := by
  unfold potential ljPair
  rw [div_pow x radiusSq 6,div_pow x radiusSq 3,show radiusSq^6 = (radiusSq^3)^2 by ring,radius_spec.2]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow]
  ring

theorem at_multiple (x : ℝ) : potential x = ljPair (x*radiusSq) := by
  rw [← potential_eq,mul_div_cancel_right₀ _ radius_pos.ne']

def grad1 : ℝ := -18971164980864/142870790462449

theorem support1 {x : ℝ} (hx : 0 < x) (b : x ≤ 117/100) :
    potential 1 + grad1*(x-1) + (9/2)*(x-1)^2 ≤ potential x := by
  have z : 0 ≤ (x⁻¹-100/117) := by
    rw [← one_div,sub_nonneg,le_div_iff₀ hx]; linarith
  have t : potential x - (potential 1 + grad1*(x-1) + (9/2)*(x-1)^2) =
      (x-1)^2 * (149127473074176/142870790462449*(x⁻¹-100/117)^6 +
      13819145838206976/1857320276011837*(x⁻¹-100/117)^5 +
      567175966019039232/24145163588153881*(x⁻¹-100/117)^4 +
      12907594869683281280/313887126646000453*(x⁻¹-100/117)^3 +
      510636723204234703616/12241597939194017667*(x⁻¹-100/117)^2 +
      4703497352290752889472/204609565555100009577*(x⁻¹-100/117)^1 +
      806239452612986367046199/1005451405137761447061378) := by
    unfold potential grad1
    field_simp
    ring
  rw [← sub_nonneg,t]
  positivity

def grad3 : ℝ := 10403138703744/142870790462449

theorem support3 {x : ℝ} (hx : 0 < x) (b : 268/100 ≤ x) :
    potential 3 + grad3*(x-3) + (-2/25)*(x-3)^2 ≤ potential x := by
  have z : 0 ≤ (x-268/100) := by
    linarith
  have t : potential x - (potential 3 + grad3*(x-3) + (-2/25)*(x-3)^2) =
      (x-3)^2 * ((2/25*(x-268/100)^6 +
      108366153841968996/89294244039030625*(x-268/100)^5 +
      3348070084057121366/446471220195153125*(x-268/100)^4 +
      265791087694161268696/11161780504878828125*(x-268/100)^3 +
      11168896100253415891974/279044512621970703125*(x-268/100)^2 +
      1124550348767681332084516/34880564077746337890625*(x-268/100)^1 +
      7584075498878928092463762/872014101943658447265625) / x^6) := by
    unfold potential grad3
    field_simp
    ring
  rw [← sub_nonneg,t]
  positivity

def grad4 : ℝ := 3366456925248/142870790462449

theorem support4 {x : ℝ} (hx : 0 < x) (b : 268/100 ≤ x) :
    potential 4 + grad4*(x-4) + (-1/25)*(x-4)^2 ≤ potential x := by
  have z : 0 ≤ (x-268/100) := by
    linarith
  have t : potential x - (potential 4 + grad4*(x-4) + (-1/25)*(x-4)^2) =
      (x-4)^2 * ((1/25*(x-268/100)^6 +
      55330022187624498/89294244039030625*(x-268/100)^5 +
      1755130518935393808/446471220195153125*(x-268/100)^4 +
      144123094742653616848/11161780504878828125*(x-268/100)^3 +
      6344897071759720429737/279044512621970703125*(x-268/100)^2 +
      687807398625481009804758/34880564077746337890625*(x-268/100)^1 +
      5402594541700522445852506/872014101943658447265625) / x^6) := by
    unfold potential grad4
    field_simp
    ring
  rw [← sub_nonneg,t]
  positivity

theorem projected3 {x a b c d e r : ℝ} (l : 268/100 ≤ x)
    (u : 0 ≤ r) (t : a+b+c+d-e = x+r) :
    potential 3 + grad3*(x-3) -
      2/5*((a-1)^2+(b-1)^2+(c-1)^2+(d-1)^2+(e-1)^2) - 6/100*r ≤ potential x := by
  have v := support3 (by linarith) l
  have w : (x-3)^2 ≤ (a+b+c+d-e-3)^2+64/100*r := by
    rw [t]
    linarith only [mul_le_mul_of_nonneg_right l u,sq_nonneg r]
  linarith only [v,w,u,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d),sq_nonneg (a+e-2),
    sq_nonneg (b+e-2),sq_nonneg (c+e-2),sq_nonneg (d+e-2)]

theorem projected4 {x a b r : ℝ} (l : 268/100 ≤ x)
    (u : 0 ≤ r) (t : 2*a+2*b = x+r) :
    potential 4 + grad4*(x-4) -
      32/100*((a-1)^2+(b-1)^2) - 11/100*r ≤ potential x := by
  have v := support4 (by linarith) l
  have w : (x-4)^2 ≤ (2*a+2*b-4)^2+264/100*r := by
    rw [t]
    linarith only [mul_le_mul_of_nonneg_right l u,sq_nonneg r]
  linarith only [v,w,u,sq_nonneg (a-b)]

end
end MorseAnd2DLJ.Seven
