module
public import FormalChemResearch.MLIPFaithfulness.FreeEnergy

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

namespace DRC
open Real Finset
variable {m : ℕ} [NeZero m]
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Table (m : ℕ) := Fin m → Vec m

def row (t : Table m) (i : Fin m) := ∑ j, t i j
def total (t : Table m) := ∑ i, row t i
def fraction (t : Table m) (i : Fin m) := row t i / total t
def perturb (β : ℝ) (t : Table m) (z g : Vec m) : Table m :=
  fun i j => exp (-β*g j) * (t i j * exp (β*z i))

theorem positive {t : Table m} (h : ∀ i j, 0 < t i j) : 0 < total t :=
  sum_pos (fun i _ => sum_pos (fun j _ => h i j) univ_nonempty) univ_nonempty

variable {β : ℝ} {t : Table m} {i k : Fin m}

theorem compareRows (h : ∀ l j, 0 < t l j) (z g : Vec m) :
    fraction (perturb β t z g) k < fraction (perturb β t z g) i ↔
    0 < ∑ j, exp (-β*g j)*(t i j*exp (β*z i)-t k j*exp (β*z k)) := by
  have hp : 0 < total (perturb β t z g) :=
    positive fun l j => mul_pos (exp_pos _) (mul_pos (h l j) (exp_pos _))
  unfold fraction row
  rw [div_lt_div_iff_of_pos_right hp,← sub_pos,← sum_sub_distrib]
  simp only [perturb,mul_sub]

def endState (v d : ℝ) := if d < 0 then -v else v

def floorSum (β : ℝ) (v d : Vec m) := ∑ j, exp (-β*endState (v j) (d j))*d j

theorem endpoint (hb : 0 < β) {g v : ℝ} (h : |g| ≤ v) (d : ℝ) :
    exp (-β*endState v d)*d ≤ exp (-β*g)*d := by
  unfold endState
  rw [abs_le] at h
  split
  · apply mul_le_mul_of_nonpos_right _ (by linarith)
    rw [exp_le_exp]; nlinarith
  · apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [exp_le_exp]; nlinarith

def margin (β : ℝ) (t : Table m) (i k : Fin m) (u v : Vec m) :=
  floorSum β v (fun j => t i j*exp (-β*u i)-t k j*exp (β*u k))

theorem independent (h : ∀ l j, 0 < t l j) (hb : 0 < β) (hne : i ≠ k)
    {u v : Vec m} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ z ∈ box u, ∀ g ∈ box v, fraction (perturb β t z g) k <
      fraction (perturb β t z g) i) ↔ 0 < margin β t i k u v := by
  constructor
  · intro H
    let z (l : Fin m) := if l = i then -u l else u l
    let d := fun j => t i j*exp (-β*u i)-t k j*exp (β*u k)
    let g := fun j => endState (v j) (d j)
    have hz : z ∈ box u := memBox.mpr fun j => by
      have a : 0 ≤ u j := hu j
      unfold z; split <;> simp [abs_of_nonneg a]
    have hg : g ∈ box v := memBox.mpr fun j => by
      have a : 0 ≤ v j := hv j
      unfold g endState; split <;> simp [abs_of_nonneg a]
    have e := (compareRows h z g).mp (H z hz g hg)
    simpa only [z,ite_eq_left rfl,ite_eq_right hne.symm,mul_neg,neg_mul,margin,floorSum,g,d] using e
  · intro H z hz g hg
    apply (compareRows h _ _).mpr
    apply H.trans_le
    unfold margin floorSum
    apply sum_le_sum
    intro j _
    refine (endpoint hb (memBox.mp hg j) _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply sub_le_sub
    · apply mul_le_mul_of_nonneg_left _ (h i j).le
      rw [exp_le_exp,neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (memBox.mp hz i)).1 hb.le
    · apply mul_le_mul_of_nonneg_left _ (h k j).le
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (memBox.mp hz k)).2 hb.le

theorem shared (h : ∀ l j, 0 < t l j) (hb : 0 < β) {z g v : Vec m}
    (hg : g ∈ box v) {r : ℝ} (hz : -r ≤ z i-z k)
    (hm : 0 < floorSum β v (fun j => t i j*exp (-β*r)-t k j)) :
    fraction (perturb β t z g) k < fraction (perturb β t z g) i := by
  apply (compareRows h _ _).mpr
  refine (mul_pos hm (exp_pos (β*z k))).trans_le ?_
  unfold floorSum
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_right (endpoint hb (memBox.mp hg j) _) (exp_pos _).le).trans ?_
  rw [mul_assoc,sub_mul,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (h i j).le
  rw [exp_le_exp]
  nlinarith

def activation (α B g l : ℝ) := B-α*(l-g)

theorem activationDelta (α B C g l u v : ℝ) :
    activation α C u v-activation α B g l = C-B-α*((v-l)-(u-g)) ∧
    activation α B g l+(1-α)*g+α*l = B+g := by
  unfold activation; constructor <;> ring

theorem activationError {α B C g l u v e : ℝ} (h : |C-B| ≤ e) :
    |activation α C u v-activation α B g l| ≤ e+|α| * (|v-l|+|u-g|) := by
  rw [(activationDelta ..).1]
  refine (abs_sub _ _).trans (add_le_add h ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)

/-- State and transition energies are independent coordinates. Ea is recovered below. -/
structure RingData (m : ℕ) where
  α : Vec m
  ν : Vec m
  n : Vec m
  β : ℝ
  f : ℝ
  freq : ∀ i, 0 < ν i
  thermal : 0 < β
  drive : 0 < f
  electrons : 0 < ∑ i, n i

namespace RingData
variable (p : RingData m) (η : ℝ) (G Z : Vec m)

def slope (i j : Fin m) :=
  (∑ r ∈ Finset.range (i-j).val, p.n (j + (Fin.ofNat m r))) + p.α i*p.n i

def terms : Table m := fun i j =>
  exp (-log (p.ν i)+p.β*(Z i-G j)-p.slope i j*p.f*η)

def Ea (i : Fin m) := activation (p.α i) (Z i-G i) (G i) (G (i+1))

theorem energetics (i : Fin m) :
    p.Ea G Z i + p.α i*(G (i+1)-G i) = Z i-G i ∧
    p.Ea G Z i+(1-p.α i)*G i+p.α i*G (i+1) = Z i := by
  unfold Ea activation; constructor <;> ring

theorem shifts (z g : Vec m) :
    p.terms η (G+g) (Z+z) = perturb p.β (p.terms η G Z) z g := by
  funext i j
  simp only [terms,perturb,Pi.add_apply,← exp_add]
  congr 1
  ring

theorem termPos (l j : Fin m) : 0 < p.terms η G Z l j := exp_pos _

def flux := (1-exp (-(∑ i, p.n i)*p.f*η))/total (p.terms η G Z)

def move (i : Fin m) (s : ℝ) := Function.update Z i (Z i+s/p.β)

theorem rowScaling (i : Fin m) (s : ℝ) :
    total (p.terms η G (p.move Z i s)) =
    total (p.terms η G Z)+(exp s-1)*row (p.terms η G Z) i := by
  have e (l : Fin m) : row (p.terms η G (p.move Z i s)) l =
      row (p.terms η G Z) l + if l = i then (exp s-1)*row (p.terms η G Z) i else 0 := by
    by_cases hl : l = i
    · subst l
      rw [ite_eq_left rfl]
      unfold row
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have a : p.terms η G (p.move Z i s) i j = exp s*p.terms η G Z i j := by
        simp only [terms,move,Function.update_self,← exp_add]
        congr 1
        have := p.thermal
        field_simp
        ring
      rw [a]; ring
    · simp [row,terms,move,hl]
  unfold total
  simp_rw [e]
  simp [sum_add_distrib]

variable {η}

theorem rowDerivative (he : 0 < η) (i : Fin m) :
    HasDerivAt (fun s => log (p.flux η G (p.move Z i s)))
      (-fraction (p.terms η G Z) i) 0 := by
  let N := 1-exp (-(∑ i, p.n i)*p.f*η)
  have hn : N ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    rw [exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos p.electrons) p.drive) he
  have eq (s : ℝ) : log (p.flux η G (p.move Z i s)) =
      log N-log (total (p.terms η G Z)+(exp s-1)*row (p.terms η G Z) i) := by
    unfold flux
    rw [log_div hn (positive (p.termPos _ _ _)).ne',rowScaling]
  simp_rw [eq]
  have hd := (((hasDerivAt_exp 0).sub_const 1).mul_const
    (row (p.terms η G Z) i)).const_add (total (p.terms η G Z))
  simpa [fraction] using (hd.log (by simpa using (positive (p.termPos η G Z)).ne')).const_sub (log N)

def replace (i : Fin m) (w : ℝ) := p.move Z i (-p.β*p.Ea G Z i-w)

theorem replacesEa (i : Fin m) (w : ℝ) :
    p.Ea G (p.replace G Z i w) i = -w/p.β := by
  simp only [Ea,activation,replace,move,Function.update_self]
  have := p.thermal
  field_simp
  ring

def control (η : ℝ) (G Z : Vec m) (i : Fin m) :=
  deriv (fun w => log (p.flux η G (p.replace G Z i w))) (-p.β*p.Ea G Z i)

theorem physicalDerivative (he : 0 < η) (i : Fin m) :
    HasDerivAt (fun w => log (p.flux η G (p.replace G Z i w)))
      (fraction (p.terms η G Z) i) (-p.β*p.Ea G Z i) := by
  let w := -p.β*p.Ea G Z i
  have h := p.rowDerivative G Z he i
  rw [← sub_self w] at h
  simpa [Function.comp_def,replace,w] using h.comp w ((hasDerivAt_id' w).const_sub w)

theorem physical (he : 0 < η) (i : Fin m) :
    p.control η G Z i = fraction (p.terms η G Z) i := (p.physicalDerivative G Z he i).deriv

theorem physicalIff (he : 0 < η) (hne : i ≠ k) {u v : Vec m} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ z ∈ box u, ∀ g ∈ box v,
      p.control η (G+g) (Z+z) k < p.control η (G+g) (Z+z) i) ↔
    0 < margin p.β (p.terms η G Z) i k u v := by
  simp_rw [p.physical _ _ he,shifts]
  exact independent (p.termPos η G Z) p.thermal hne hu hv


variable {n : ℕ}
def blend (c : Fin m → Vec n) (l : Fin m) :=
  (1-p.α l) • c l + p.α l • c (l+1)

def sharedMargin (η : ℝ) (G Z : Vec m) (c : Fin m → Vec n) (e : Vec n) (i k : Fin m) :=
  floorSum p.β (fun j => rad (c j) e) (fun j =>
    p.terms η G Z i j*exp (-p.β*rad (p.blend c i-p.blend c k) e)-p.terms η G Z k j)

theorem physicalShared (he : 0 < η) (c : Fin m → Vec n) {d e : Vec n}
    (hd : d ∈ box e) (g z : Vec m) (hg : ∀ j, g j = c j ⬝ᵥ d)
    (ha : p.Ea (G+g) (Z+z) = p.Ea G Z) (hm : 0 < p.sharedMargin η G Z c e i k) :
    p.control η (G+g) (Z+z) k < p.control η (G+g) (Z+z) i := by
  have hz (l : Fin m) : z l = p.blend c l ⬝ᵥ d := by
    have a := (p.energetics (G+g) (Z+z) l).2
    rw [ha] at a
    simp only [Pi.add_apply] at a
    unfold blend
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,← hg,← hg,smul_eq_mul,smul_eq_mul]
    linarith [(p.energetics G Z l).2]
  rw [p.physical _ _ he,p.physical _ _ he,shifts]
  apply shared (p.termPos _ _ _) p.thermal _ _ hm
  · exact memBox.mpr fun j => by rw [hg]; exact linearBound _ hd
  · rw [hz,hz,← sub_dotProduct]
    exact (abs_le.mp (linearBound _ hd)).1

variable {F : Fin m → Type*} [∀ j, NormedAddCommGroup (F j)]
  [∀ j, InnerProductSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  (x z : ∀ j, Site (F j))

theorem activationTransfer (j : Fin m) :
    |p.Ea (predicted x) (predicted z) j-p.Ea (nominal x) (nominal z) j| ≤
      budgets z j+budgets x j+|p.α j| * (|(x (j+1)).shift|+|(x j).shift|) :=
  activationError ((z j).forward (x j))

theorem independentTransfer (he : 0 < η) (hne : i ≠ k)
    (hm : 0 < margin p.β (p.terms η (nominal x) (nominal z)) i k (budgets z) (budgets x)) :
    p.control η (predicted x) (predicted z) k < p.control η (predicted x) (predicted z) i := by
  have h := (p.physicalIff (nominal x) (nominal z) he hne
    (u := budgets z) (v := budgets x) (fun j => (abs_nonneg _).trans (z j).freeError)
    (fun j => (abs_nonneg _).trans (x j).freeError)).mpr hm _ (siteBox z) _ (siteBox x)
  simpa only [add_sub_cancel] using h

theorem sharedTransfer {A : Fin n → Type*} [∀ j, NormedAddCommGroup (A j)]
    [∀ j, InnerProductSpace ℝ (A j)] [∀ j, FiniteDimensional ℝ (A j)]
    (a : ∀ j, Site (A j)) (he : 0 < η) (c : Fin m → Vec n)
    (hg : ∀ j, (x j).shift = c j ⬝ᵥ (predicted a-nominal a))
    (ha : p.Ea (predicted x) (predicted z) = p.Ea (nominal x) (nominal z))
    (hm : 0 < p.sharedMargin η (nominal x) (nominal z) c (budgets a) i k) :
    p.control η (predicted x) (predicted z) k < p.control η (predicted x) (predicted z) i := by
  have h := p.physicalShared (nominal x) (nominal z) he c (siteBox a)
    (predicted x-nominal x) (predicted z-nominal z) hg (by simpa using ha) hm
  simpa using h
