import PerdewSunSchurPSD6Cert.M1IntBernstein
import PerdewSunSchurPSD6Cert.M1IntWitness
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PerdewSunSchurPSD6Cert.M1IntCore

def evalR (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::r => a+x*evalR x r

def evalZ (x : ℝ) (p : List ℤ) := evalR x (p.map Int.cast)

def evalTensor (x y : ℝ) (p : MatrixZ) := evalR x (p.map (evalZ y))

def dotR : List ℤ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | a::r,b::s => a*b+dotR r s

def headZ (p : List ℤ) := p.headD 0

def positiveColumns (x : ℝ) : ℕ → MatrixZ → Prop
  | 0, _ => True
  | n+1, T => 0 ≤ evalZ x (T.map headZ) ∧ positiveColumns x n (T.map List.tail)

theorem cast_dot (p q : List ℤ) :
    (idot p q : ℝ) = dotR p (q.map Int.cast) := by
  induction p generalizing q with
  | nil => simp [idot,dotR]
  | cons a p ih => cases q <;> simp [idot,dotR,ih]

theorem dot_step (x a : ℝ) (s : List ℝ) (T : MatrixZ) :
    evalR x (T.map fun p => dotR p (a::s)) =
    evalZ x (T.map headZ)*a + evalR x ((T.map List.tail).map fun p => dotR p s) := by
  induction T with
  | nil => simp [evalR,evalZ]
  | cons r T ih =>
    unfold evalZ at *
    cases r <;> simp only [List.map_cons,evalR,dotR,headZ,List.headD,List.tail_cons,
      List.tail_nil,
      Int.cast_zero,ih] <;> ring

theorem dot_positive {x : ℝ} {n : ℕ} {T : MatrixZ} {s : List ℝ}
    (hp : positiveColumns x n T) (hl : s.length = n) (hs : ∀ a ∈ s, 0 ≤ a) :
    0 ≤ evalR x (T.map fun p => dotR p s) := by
  induction s generalizing n T with
  | nil =>
    clear hp hl
    induction T with
    | nil => simp [evalR]
    | cons r T ih =>
      cases r <;> simp only [List.map_cons,dotR,evalR]
      all_goals
        have hh : evalR x (T.map fun p => dotR p []) = 0 := by
          clear ih
          induction T with
          | nil => rfl
          | cons u T ih => cases u <;> simp [evalR,dotR,ih]
        simp [hh]
  | cons a s ih =>
    subst n
    rw [List.length_cons,positiveColumns] at hp
    rw [dot_step]
    exact add_nonneg (mul_nonneg hp.1 (hs _ List.mem_cons_self))
      (ih hp.2 rfl (fun b hb => hs b (List.mem_cons_of_mem _ hb)))

theorem eval_mv {x : ℝ} {n : ℕ} {T : MatrixZ} {s : List ℤ}
    (hp : positiveColumns x n T) (hl : s.length = n) (hs : ∀ a ∈ s, 0 ≤ a) :
    0 ≤ evalZ x (mv T s) := by
  simp only [evalZ,mv,List.map_map,Function.comp_def,cast_dot]
  apply dot_positive hp (by simpa only [List.length_map] using hl)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact_mod_cast hs b hb

theorem eval_add (y : ℝ) (a b : List ℤ) (hl : a.length=b.length) :
    evalZ y (vadd a b) = evalZ y a + evalZ y b := by
  unfold evalZ vadd
  induction a generalizing b with
  | nil => cases b <;> simp_all [evalR]
  | cons c a ih =>
    cases b with
    | nil => simp at hl
    | cons d b =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.zipWith_cons_cons,List.map_cons,Int.cast_add,evalR,ih b hl]
      ring

theorem eval_scale (y : ℝ) (c : ℤ) (a : List ℤ) :
    evalZ y (smul c a) = c*evalZ y a := by
  unfold smul evalZ
  induction a with
  | nil => simp [evalR]
  | cons b a ih => simp only [List.map_cons,Int.cast_mul,evalR,ih]; ring

theorem eval_acc (y : ℝ) (q : List ℤ) (T : MatrixZ) (a : List ℤ)
    (h : ∀ r ∈ T, r.length = a.length) :
    evalZ y ((List.zipWith smul q T).foldl vadd a) =
    evalZ y a + dotR q (T.map (evalZ y)) := by
  induction q generalizing T a with
  | nil => simp [dotR]
  | cons c q ih =>
    cases T with
    | nil => simp [dotR]
    | cons r T =>
      have hr := h _ List.mem_cons_self
      have hl : (smul c r).length = a.length := by simp [smul,hr]
      have hv : (vadd a (smul c r)).length = a.length := by simp [vadd,hl]
      rw [List.zipWith_cons_cons,List.foldl_cons,ih T _ (fun s hs => by
        rw [hv]; exact h s (List.mem_cons_of_mem _ hs)),eval_add y _ _ hl.symm,
        eval_scale,List.map_cons,dotR,add_assoc]

theorem eval_comb (y : ℝ) (q : List ℤ) (T : MatrixZ) (w : ℕ)
    (h : ∀ r ∈ T, r.length = w) :
    evalZ y (combine q T w) = dotR q (T.map (evalZ y)) := by
  have hz (n : ℕ) : evalZ y (List.replicate n 0) = 0 := by
    unfold evalZ
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.map_cons,evalR,Int.cast_zero,ih,
        mul_zero,zero_add]
  rw [combine,eval_acc y q T _ (by simpa using h),hz,zero_add]

theorem tensor_sound {x y : ℝ} {n : ℕ} {T b a : MatrixZ}
    (hx : positiveColumns x n T) (hy : positiveColumns y n T)
    (h : certified n T b a = true) : 0 ≤ evalTensor x y a := by
  obtain ⟨_,ht,hb,_,hn,rfl⟩ := dimensions h
  simp only [square,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hb ht
  simp only [allNonnegT,List.all_eq_true,decide_eq_true_eq] at hn
  let M := b.map (mv T)
  have hm : ∀ r ∈ M, r.length = n := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [mv,ht.1]
  change 0 ≤ evalR x ((T.map (fun q => combine q M n)).map (evalZ y))
  simp only [List.map_map,Function.comp_def,eval_comb y _ _ _ hm]
  apply dot_positive hx (by simp [M,hb.1])
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact eval_mv hy (hb.2 s hs) (hn s hs)

end PerdewSunSchurPSD6Cert.M1IntCore
