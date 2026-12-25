module

public import FormalChemResearch.RefinedBMV.Tail.Spectra

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Clearing Newton Finset Real
noncomputable section

def active (xs ys : Axis) (u : ℕ) :=
  [014,023,032,041,104,113,122,131,140,203,212,221,230,302,311,320,401,410].contains u &&
  (table u).all (covers xs ys)

def supportTest (xs ys : Axis) (g : Grid) :=
  g.all fun z => z.2.2.2.all fun v => active xs ys v.2

def cost (M : ℝ) (xs ys : Axis) (i j : ℕ) : Weight :=
  fun u => weight M xs ys i j (table u)

theorem plane_add (M : ℝ) (xs ys : Axis) (t u : ℝ) (p q : ℕ → ℕ → ℝ) :
    plane M xs ys t u (fun i j => p i j + q i j) =
      plane M xs ys t u p + plane M xs ys t u q := by
  simp only [plane,integrate,add_mul,sum_add_distrib]

theorem plane_right (M : ℝ) (xs ys : Axis) (t u c : ℝ) (p : ℕ → ℕ → ℝ) :
    plane M xs ys t u (fun i j => p i j * c) = plane M xs ys t u p * c := by
  simpa only [mul_comm c] using plane_mul M xs ys t u c p

theorem form_sum {M t u : ℝ} {xs ys : Axis} {z : Weight}
    (h : ∀ a, active xs ys a = true → plane M xs ys t u (fun i j => cost M xs ys i j a) = z a)
    {l : Linear} (hl : (l.all fun v => active xs ys v.2) = true) :
    plane M xs ys t u (fun i j => form (cost M xs ys i j) l) = form z l := by
  induction l with
  | nil => simp [form,plane,integrate]
  | cons p l ih =>
    rcases p with ⟨c,a⟩
    simp only [List.all_cons,Bool.and_eq_true] at hl
    simp only [form]
    rw [plane_add,plane_mul,h a hl.1,ih hl.2]

theorem homogeneous_sum {M t u : ℝ} {xs ys : Axis} {z : Weight}
    (h : ∀ a, active xs ys a = true → plane M xs ys t u (fun i j => cost M xs ys i j a) = z a)
    {g : Grid} (hg : supportTest xs ys g = true) (s v w : ℝ) :
    plane M xs ys t u (fun i j => homogeneous (cost M xs ys i j) s v w g) =
      homogeneous z s v w g := by
  induction g with
  | nil => simp [homogeneous,plane,integrate]
  | cons p g ih =>
    rcases p with ⟨a,b,c,l⟩
    simp only [supportTest,List.all_cons,Bool.and_eq_true] at hg
    simp only [homogeneous]
    rw [plane_add,plane_right,plane_right,plane_right,form_sum h hg.1,ih hg.2]

def Verified (xs ys : Axis) (g : Grid) :=
  ∀ i < xs.length, ∀ j < ys.length, ∃ f, line f xs ys table g i j = true

theorem grid_nonneg {xs ys : Axis} {g : Grid} (hg : Verified xs ys g)
    {M t u s v w : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ plane M xs ys t u (fun i j => homogeneous (cost M xs ys i j) s v w g) := by
  unfold plane integrate
  refine sum_nonneg fun i hi => mul_nonneg (sum_nonneg fun j hj => mul_nonneg ?_
    (basis_nonneg _ _ hu)) (basis_nonneg _ _ ht)
  obtain ⟨f,hf⟩ := hg i (mem_range.mp hi) j (mem_range.mp hj)
  exact grid_sound (fun a => project_rep f M xs ys i j (table a)) hM le_rfl hf hs hv hw

def Strip (xs ys : Axis) (g h k : Grid) (lo hi : ℕ) :=
  ∀ i, lo ≤ i → i < hi → ∀ j < ys.length, ∃ f, line f xs ys table g i j = true ∧
    line f xs ys table h i j = true ∧ line f xs ys table k i j = true

theorem strip {xs ys : Axis} {g h k : Grid} {lo n : ℕ} (f : Format)
    (ok : ((List.range n).all fun a => (List.range ys.length).all fun b =>
      line f xs ys table g (lo+a) b && line f xs ys table h (lo+a) b &&
      line f xs ys table k (lo+a) b) = true) :
    Strip xs ys g h k lo (lo+n) := by
  intro i hi hi' j hj
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok (i-lo)
    (List.mem_range.mpr (by omega))) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,Nat.add_sub_of_le hi] at t
  exact ⟨f,t.1.1,t.1.2,t.2⟩

theorem Strip.join {xs ys : Axis} {g h k : Grid} {a b c : ℕ}
    (v : Strip xs ys g h k a b) (w : Strip xs ys g h k b c) :
    Strip xs ys g h k a c := by
  intro i hi hi' j hj
  rcases lt_or_ge i b with e|e
  · exact v i hi e j hj
  · exact w i e hi' j hj

theorem Strip.verified {xs ys : Axis} {g h k : Grid}
    (v : Strip xs ys g h k 0 xs.length) : Verified xs ys g ∧ Verified xs ys h ∧ Verified xs ys k := by
  refine ⟨?_,?_,?_⟩ <;> intro i hi j hj <;> obtain ⟨f,a,b,c⟩ := v i (Nat.zero_le _) hi j hj
  · exact ⟨f,a⟩
  · exact ⟨f,b⟩
  · exact ⟨f,c⟩

end
end FormalChemResearch.RefinedBMV.Sweep
