import AxisKernel

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 2500000

section
variable {R : Type} [CommRing R] {t h p q : R} {k : ℕ}

theorem Divisible.of_dvd (h : R) (hp : t^k ∣ p) : Divisible t h k p := by
  obtain ⟨a,ha⟩ := hp
  exact ⟨6*a,0,by rw [ha]; ring⟩

theorem Divisible.mul (hp : Divisible t h k p) (a : R) : Divisible t h k (p*a) := by
  obtain ⟨u,v,he⟩ := hp
  exact ⟨u*a,v*a,by rw [← mul_assoc,he]; ring⟩

theorem Divisible.left (a : R) (hp : Divisible t h k p) : Divisible t h k (a*p) := by
  rw [mul_comm]; exact hp.mul a

theorem Divisible.add (hp : Divisible t h k p) (hq : Divisible t h k q) :
    Divisible t h k (p+q) := by
  obtain ⟨u,v,he⟩ := hp
  obtain ⟨a,b,hf⟩ := hq
  exact ⟨u+a,v+b,by rw [mul_add,he,hf]; ring⟩

theorem Divisible.sub (hp : Divisible t h k p) (hq : Divisible t h k q) :
    Divisible t h k (p-q) := by
  obtain ⟨u,v,he⟩ := hp
  obtain ⟨a,b,hf⟩ := hq
  exact ⟨u-a,v-b,by rw [mul_sub,he,hf]; ring⟩

theorem Divisible.step (ha : t ∣ q) (hp : Divisible t h k p) : Divisible t h (k+1) (q*p) := by
  obtain ⟨u,v,he⟩ := hp
  obtain ⟨a,rfl⟩ := ha
  refine ⟨a*u,t*a*v,?_⟩
  rw [mul_left_comm, he, pow_succ]
  ring

end

/- Univariate confluent divided differences after removing the factors
independent of the colliding pair of nodes. -/
namespace Collision
variable {R : Type} [CommRing R] (n t x : R)

def f0 (_n _t _x : R) : R := 24

def f1 (_n t x : R) := 24*x^5*(t + 1)^4

def f00 (n t _x : R) := t*(24*n + 96)

def f01 (n t x : R) := f1 n t x - f0 n t x

def f11 (n t x : R) := t*x^5*(24*n + 96)*(t + 1)^3

def f000 (n t _x : R) := 12*t^2*(n + 3)*(n + 4)

def f001 (n t x : R) := f01 n t x - f00 n t x

def f011 (n t x : R) := f11 n t x - f01 n t x

def f111 (n t x : R) := 12*t^2*x^5*(n + 3)*(n + 4)*(t + 1)^2

def f0000 (n t _x : R) := 4*t^3*(n + 2)*(n + 3)*(n + 4)

def f0001 (n t x : R) := f001 n t x - f000 n t x

def f0011 (n t x : R) := f011 n t x - f001 n t x

def f0111 (n t x : R) := f111 n t x - f011 n t x

def f1111 (n t x : R) := 4*t^3*x^5*(n + 2)*(n + 3)*(n + 4)*(t + 1)

def f00001 (n t x : R) := f0001 n t x - f0000 n t x

def f00011 (n t x : R) := f0011 n t x - f0001 n t x

def f00111 (n t x : R) := f0111 n t x - f0011 n t x

def f01111 (n t x : R) := f1111 n t x - f0111 n t x

theorem div01 : Divisible t (truncation n t x) 1 (f01 n t x) := by
  refine ⟨24*n^3*t^6 + 96*n^3*t^5 + 144*n^3*t^4 + 96*n^3*t^3 + 24*n^3*t^2 - 72*n^2*t^6 - 216*n^2*t^5 - 144*n^2*t^4 + 144*n^2*t^3 + 216*n^2*t^2 + 72*n^2*t + 48*n*t^6 + 120*n*t^5 + 144*n*t^4 + 336*n*t^3 + 624*n*t^2 + 504*n*t + 144*n + 144*t^3 + 576*t^2 + 864*t + 576,
    24*(t + 1)^4, ?_⟩
  simp only [f0, f1, f01, truncation]
  ring

theorem div001 : Divisible t (truncation n t x) 2 (f001 n t x) := by
  refine ⟨24*n^3*t^5 + 96*n^3*t^4 + 144*n^3*t^3 + 96*n^3*t^2 + 24*n^3*t - 72*n^2*t^5 - 216*n^2*t^4 - 144*n^2*t^3 + 144*n^2*t^2 + 216*n^2*t + 72*n^2 + 48*n*t^5 + 120*n*t^4 + 144*n*t^3 + 336*n*t^2 + 624*n*t + 504*n + 144*t^2 + 576*t + 864,
    24*(t + 1)^4, ?_⟩
  simp only [f0, f1, f00, f01, f001, truncation]
  ring

theorem div011 : Divisible t (truncation n t x) 2 (f011 n t x) := by
  refine ⟨24*n^4*t^5 + 72*n^4*t^4 + 72*n^4*t^3 + 24*n^4*t^2 + 48*n^3*t^4 + 144*n^3*t^3 + 144*n^3*t^2 + 48*n^3*t - 168*n^2*t^5 - 288*n^2*t^4 + 216*n^2*t^3 + 696*n^2*t^2 + 432*n^2*t + 72*n^2 + 144*n*t^5 + 168*n*t^4 + 144*n*t^3 + 864*n*t^2 + 1248*n*t + 504*n + 432*t^2 + 1152*t + 864,
    24*(t + 1)^3*(n*t + 3*t - 1), ?_⟩
  simp only [f0, f1, f01, f11, f011, truncation]
  ring

theorem div0001 : Divisible t (truncation n t x) 3 (f0001 n t x) := by
  refine ⟨24*n^3*t^4 + 96*n^3*t^3 + 144*n^3*t^2 + 96*n^3*t + 24*n^3 - 72*n^2*t^4 - 216*n^2*t^3 - 144*n^2*t^2 + 144*n^2*t + 216*n^2 + 48*n*t^4 + 120*n*t^3 + 144*n*t^2 + 336*n*t + 624*n + 144*t + 576,
    24*(t + 1)^4, ?_⟩
  simp only [f0, f1, f00, f01, f000, f001, f0001, truncation]
  ring

theorem div0011 : Divisible t (truncation n t x) 3 (f0011 n t x) := by
  refine ⟨24*n^4*t^4 + 72*n^4*t^3 + 72*n^4*t^2 + 24*n^4*t - 24*n^3*t^4 - 48*n^3*t^3 + 48*n^3*t + 24*n^3 - 96*n^2*t^4 - 72*n^2*t^3 + 360*n^2*t^2 + 552*n^2*t + 216*n^2 + 96*n*t^4 + 48*n*t^3 + 528*n*t + 624*n + 288*t + 576,
    24*(t + 1)^3*(n*t + 2*t - 2), ?_⟩
  simp only [f0, f1, f00, f01, f11, f001, f011, f0011, truncation]
  ring

theorem div0111 : Divisible t (truncation n t x) 3 (f0111 n t x) := by
  refine ⟨12*n^5*t^4 + 24*n^5*t^3 + 12*n^5*t^2 + 24*n^4*t^4 + 60*n^4*t^3 + 48*n^4*t^2 + 12*n^4*t - 84*n^3*t^4 + 276*n^3*t^2 + 216*n^3*t + 24*n^3 - 96*n^2*t^4 - 60*n^2*t^3 + 384*n^2*t^2 + 564*n^2*t + 216*n^2 + 144*n*t^4 - 24*n*t^3 + 144*n*t^2 + 936*n*t + 624*n + 432*t + 576,
    12*(t + 1)^2*(n^2*t^2 + 5*n*t^2 - 2*n*t + 6*t^2 - 4*t + 2), ?_⟩
  simp only [f0, f1, f01, f11, f011, f111, f0111, truncation]
  ring

theorem div00001 : Divisible t (truncation n t x) 4 (f00001 n t x) := by
  refine ⟨24*n^3*t^3 + 96*n^3*t^2 + 144*n^3*t + 96*n^3 - 72*n^2*t^3 - 216*n^2*t^2 - 144*n^2*t + 144*n^2 + 48*n*t^3 + 120*n*t^2 + 144*n*t + 336*n + 144,
    24*(t + 1)^4, ?_⟩
  simp only [f0, f1, f00, f01, f000, f001, f0000, f0001, f00001, truncation]
  ring

theorem div00011 : Divisible t (truncation n t x) 4 (f00011 n t x) := by
  refine ⟨24*n^4*t^3 + 72*n^4*t^2 + 72*n^4*t + 24*n^4 - 48*n^3*t^3 - 144*n^3*t^2 - 144*n^3*t - 48*n^3 - 24*n^2*t^3 + 144*n^2*t^2 + 504*n^2*t + 408*n^2 + 48*n*t^3 - 72*n*t^2 - 144*n*t + 192*n + 144,
    24*(t + 1)^3*(n*t + t - 3), ?_⟩
  simp only [f0, f1, f00, f01, f11, f000, f001, f011, f0001, f0011, f00011, truncation]
  ring

theorem div00111 : Divisible t (truncation n t x) 4 (f00111 n t x) := by
  refine ⟨12*n^5*t^3 + 24*n^5*t^2 + 12*n^5*t - 12*n^4*t^2 - 24*n^4*t - 12*n^4 - 60*n^3*t^3 + 48*n^3*t^2 + 276*n^3*t + 168*n^3 + 12*n^2*t^2 + 24*n^2*t + 12*n^2 + 48*n*t^3 - 72*n*t^2 + 144*n*t + 408*n + 144,
    12*(t + 1)^2*(n^2*t^2 + 3*n*t^2 - 4*n*t + 2*t^2 - 4*t + 6), ?_⟩
  simp only [f0, f1, f00, f01, f11, f001, f011, f111, f0011, f0111, f00111, truncation]
  ring

theorem div01111 : Divisible t (truncation n t x) 4 (f01111 n t x) := by
  refine ⟨4*n^6*t^3 + 4*n^6*t^2 + 12*n^5*t^3 + 12*n^5*t^2 - 20*n^4*t^3 + 40*n^4*t^2 + 72*n^4*t + 12*n^4 - 60*n^3*t^3 + 60*n^3*t^2 + 144*n^3*t + 24*n^3 + 16*n^2*t^3 - 44*n^2*t^2 + 216*n^2*t + 276*n^2 + 48*n*t^3 - 72*n*t^2 + 144*n*t + 264*n + 144,
    4*(t + 1)*(n^3*t^3 + 6*n^2*t^3 - 3*n^2*t^2 + 11*n*t^3 - 9*n*t^2 + 6*n*t + 6*t^3 - 6*t^2 + 6*t - 6), ?_⟩
  simp only [f0, f1, f01, f11, f011, f111, f0111, f1111, f01111, truncation]
  ring

end Collision

end RefinedBMV.Phase7H.Newton.Code
