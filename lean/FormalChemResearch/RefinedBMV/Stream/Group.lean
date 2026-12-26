module

public import FormalChemResearch.RefinedBMV.Stream.Twice

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton Sweep

def keys : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,18,19,20,24,25,30]

def complete (p : Panel) := p.all fun z =>
  decide (z.s+z.v+z.w = 5) && keys.contains (6*z.s+z.v)

noncomputable section

def powerAt (m : ℕ) (a s v w : ℝ) := a*s^(m/6)*v^(m%6)*w^(5-(m/6+m%6))

theorem basis (m : ℕ) (a s v w : ℝ) (hm : m ∈ keys) :
    (keys.map fun n => powerAt n (if m = n then a else 0) s v w).sum = powerAt m a s v w := by
  have h (l : List ℕ) (hn : l.Nodup) :
      (l.map fun n => powerAt n (if m = n then a else 0) s v w).sum =
        if m ∈ l then powerAt m a s v w else 0 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.sum_cons,ih hl]
      by_cases he : m = x
      · subst x
        simp [hx]
      · simp [he,powerAt]
  simpa [hm] using h keys (by decide)

theorem regroup (M : ℝ) (xs ys : Axis) (i j : ℕ) (p : Panel) (hp : complete p = true)
    (s v w : ℝ) :
    (keys.map fun n => powerAt n (2*coefficient M xs ys i j p n) s v w).sum =
      2*sample p (adjusted M xs ys i j) s v w := by
  induction p with
  | nil => simp [coefficient,group,sample,powerAt]
  | cons z p ih =>
    simp only [complete,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,
      List.contains_iff_mem] at hp
    let a := form (adjusted M xs ys i j z.t) z.l
    have e (n : ℕ) : powerAt n (2*coefficient M xs ys i j (z::p) n) s v w =
        powerAt n (if 6*z.s+z.v = n then 2*a else 0) s v w +
          powerAt n (2*coefficient M xs ys i j p n) s v w := by
      by_cases h : 6*z.s+z.v = n
      · simp [coefficient,group,h,a,powerAt,mul_add,add_mul]
      · simp [coefficient,group,h,powerAt]
    simp_rw [e]
    rw [List.sum_map_add,basis _ _ _ _ _ hp.1.2,ih hp.2]
    simp only [powerAt,sample,List.map_cons,List.sum_cons]
    have hs := hp.1.1
    rw [show (6*z.s+z.v)/6 = z.s by omega,show (6*z.s+z.v)%6 = z.v by omega,
      show 5-(z.s+z.v) = z.w by omega]
    unfold a
    ring

end
end FormalChemResearch.RefinedBMV.Stream
