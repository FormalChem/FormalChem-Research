module
public import FormalChemResearch.MLIPFaithfulness.FreeEnergy

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Real
structure VHT where
  a : ℝ
  τ : ℝ
  w : ℝ
  ha : 0 < a
  ht : 0 < τ
  hw : 0 < w

namespace VHT
variable (M : VHT)

def p := M.a*exp M.w + exp (-M.w)
def q := M.a*exp (-M.w) + exp M.w
def r := M.a*exp M.w - exp (-M.w)
def s := exp M.w - M.a*exp (-M.w)
theorem pq : 0 < M.p ∧ 0 < M.q ∧ exp (-M.w) < exp M.w := by
  have := M.ha
  unfold p q
  exact ⟨by positivity, by positivity,exp_lt_exp.mpr (by linarith [M.hw])⟩

def root (A B C : ℝ) := (√(B^2+4*A*C)-B)/(2*A)

private theorem quadratic {A B C : ℝ} (ha : 0 < A) (hc : 0 < C) :
    0 < root A B C ∧ A*root A B C^2+B*root A B C = C := by
  have h := Real.sq_sqrt (show 0 ≤ B^2+4*A*C by positivity)
  unfold root
  constructor
  · apply div_pos _ (by positivity)
    nlinarith [Real.sqrt_nonneg (B^2+4*A*C),mul_pos ha hc]
  · field_simp
    rw [mul_comm 4 A] at h
    linarith

def odds (t : ℝ) := root (M.q+2*M.τ*exp t) (M.q*exp t^2-M.p)
  (M.p*exp t^2+2*M.τ*exp t)

def balanced (x y : ℝ) := (M.p-M.q*y)*(x^2+y) = 2*M.τ*x*(y^2-1)

theorem solution (t : ℝ) : 0 < M.odds t ∧ M.balanced (exp t) (M.odds t) := by
  have := M.ht
  obtain ⟨hp,hq,_⟩ := M.pq
  obtain ⟨l,e⟩ := quadratic (B := M.q*exp t^2-M.p)
    (show 0 < M.q+2*M.τ*exp t by positivity)
    (show 0 < M.p*exp t^2+2*M.τ*exp t by positivity)
  refine ⟨l,?_⟩
  unfold balanced odds
  linarith only [e]

theorem unique (t : ℝ) {y : ℝ} (hy : 0 < y) (h : M.balanced (exp t) y) :
    y = M.odds t := by
  obtain ⟨hp,hq,_⟩ := M.pq
  have := M.ht
  obtain ⟨l,e⟩ := M.solution t
  unfold balanced at e h
  have k : 0 < (M.q+2*M.τ*exp t)*y*M.odds t+(M.p*exp t^2+2*M.τ*exp t) := by positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-M.odds t)*((M.q+2*M.τ*exp t)*y*M.odds t+
    (M.p*exp t^2+2*M.τ*exp t)) = 0 by
      linarith only [congrArg (· * y) e,congrArg (· * M.odds t) h])).resolve_right k.ne'

theorem smooth (t : ℝ) : DifferentiableAt ℝ M.odds t := by
  obtain ⟨hp,hq,_⟩ := M.pq
  have := M.ht
  unfold odds root
  fun_prop (disch := positivity)

def cover (t : ℝ) := M.odds t/(exp t^2+M.odds t)
def current (t : ℝ) := exp t*(M.r+M.s*M.odds t)/(exp t^2+M.odds t)
def activity (β g : ℝ) := M.current (β*g/2)

def rhs (t θ : ℝ) :=
  M.p/exp t*(1-θ)-M.q*exp t*θ + 2*M.τ/(exp t)^2*(1-θ)^2-2*M.τ*(exp t)^2*θ^2

theorem steady (t : ℝ) : M.cover t ∈ Set.Ioo (0:ℝ) 1 ∧ M.rhs t (M.cover t) = 0 ∧
    ∀ θ ∈ Set.Ioo (0:ℝ) 1, M.rhs t θ = 0 → θ = M.cover t := by
  obtain ⟨hy,h⟩ := M.solution t
  unfold balanced at h
  have hx := exp_pos t
  have hd : 0 < exp t^2+M.odds t := by positivity
  have eq (u : ℝ) : M.rhs t u = 0 ↔
      M.p*exp t*(1-u)-M.q*exp t^3*u+2*M.τ*(1-u)^2-2*M.τ*exp t^4*u^2 = 0 := by
    unfold rhs
    field_simp
    constructor <;> intro e <;> linarith
  unfold cover
  refine ⟨⟨by positivity,(div_lt_one hd).mpr (by nlinarith)⟩,?_,?_⟩
  · rw [eq]
    field_simp
    linarith only [congrArg (· * exp t^3) h]
  · rintro θ ⟨l,r⟩ e
    have ht : 0 < 1-θ := by linarith
    have a : exp t^2*θ/(1-θ) = M.odds t := by
      apply M.unique _ (by positivity)
      unfold balanced
      field_simp
      linarith only [(eq θ).mp e]
    rw [eq_div_iff hd.ne']
    linarith [(div_eq_iff ht.ne').mp a]

theorem currentIdentity (t : ℝ) :
    M.current t = M.r/exp t*(1-M.cover t)+M.s*exp t*M.cover t ∧
    M.odds t = exp t^2*M.cover t/(1-M.cover t) := by
  have := (M.solution t).1
  have ht := (M.steady t).1.2
  constructor
  · unfold current cover
    field_simp
    ring
  · rw [eq_div_iff (by linarith : 1-M.cover t ≠ 0)]
    unfold cover
    field_simp
    ring

theorem consistency (t : ℝ) :
    let v := (M.a/exp t)/(M.a*exp t)
    let h := exp t/(exp t)⁻¹
    let k := (M.τ*exp t^2)/(M.τ/exp t^2)
    v*k = h ∧ v*h = 1 := by
  have := M.ha
  have := M.ht
  dsimp
  constructor <;> field_simp

theorem asymmetric (ha : 1 < M.a) (t : ℝ) :
    1 < M.odds t ∧ M.odds t < M.p/M.q := by
  obtain ⟨hy,h⟩ := M.solution t
  unfold balanced at h
  obtain ⟨_,hq,hu⟩ := M.pq
  have := M.ht
  have hp : M.q < M.p := by unfold p q; nlinarith
  have l : 1 < M.odds t := by
    by_contra! le
    have a : 0 < M.p-M.q*M.odds t := by nlinarith
    have b := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*M.τ*exp t)
      (by nlinarith : M.odds t^2-1 ≤ 0)
    exact (mul_pos a (by positivity : 0 < exp t^2+M.odds t)).not_ge (h.trans_le b)
  have pos := mul_pos (show 0 < 2*M.τ*exp t by positivity) (show 0 < M.odds t^2-1 by nlinarith)
  rw [← h] at pos
  have := pos_of_mul_pos_left pos (by positivity)
  exact ⟨l,(lt_div_iff₀ hq).mpr (by linarith)⟩

def dual : VHT := ⟨1/M.a,M.τ/M.a,M.w,one_div_pos.mpr M.ha,div_pos M.ht M.ha,M.hw⟩

theorem reflection (t : ℝ) : M.dual.odds (-t) = (M.odds t)⁻¹ ∧
    M.dual.cover (-t) = 1-M.cover t ∧ M.current t = M.a*M.dual.current (-t) := by
  obtain ⟨hy,h⟩ := M.solution t
  have := M.ha
  unfold balanced p q at h
  have y : M.dual.odds (-t) = (M.odds t)⁻¹ := by
    symm
    apply M.dual.unique _ (by positivity)
    rw [exp_neg]
    unfold balanced p q
    simp only [dual]
    field_simp
    linarith only [h]
  refine ⟨y,?_,?_⟩
  · unfold cover
    rw [y,exp_neg]
    field_simp
    ring
  · unfold current
    rw [y,exp_neg]
    simp only [dual,r,s]
    field_simp
    ring

theorem reverse (ha : M.a < 1) (t : ℝ) : M.p/M.q < M.odds t ∧ M.odds t < 1 := by
  have h := M.dual.asymmetric ((one_lt_div M.ha).mpr ha) (-t)
  rw [(M.reflection t).1] at h
  have e : M.dual.p/M.dual.q = M.q/M.p := by
    have := M.ha
    simp only [dual,p,q]
    field_simp
    ring
  rw [e] at h
  obtain ⟨hp,hq,_⟩ := M.pq
  have hy := (M.solution t).1
  rw [← one_div,lt_div_iff₀ hy,div_lt_div_iff₀ hy hp] at h
  exact ⟨(div_lt_iff₀ hq).mpr (by linarith),by linarith⟩


theorem symmetric (ha : M.a = 1) (t : ℝ) :
    M.odds t = 1 ∧ M.current t = 2*sinh M.w/cosh t := by
  have y : M.odds t = 1 := by
    symm
    apply M.unique _ zero_lt_one
    unfold balanced p q
    rw [ha]
    ring
  refine ⟨y,?_⟩
  rw [current,y,r,s,ha,Real.sinh_eq,Real.cosh_eq,exp_neg t]
  field_simp
  ring

theorem symmetricOrder (ha : M.a = 1) {β : ℝ} (hb : 0 < β) (A B : ℝ) :
    M.activity β B < M.activity β A ↔ |A| < |B| := by
  unfold activity
  rw [(M.symmetric ha _).2,(M.symmetric ha _).2,div_lt_div_iff₀ (cosh_pos _) (cosh_pos _),
    mul_lt_mul_iff_right₀ (mul_pos zero_lt_two (sinh_pos_iff.mpr M.hw)),cosh_lt_cosh,
    abs_div,abs_div,abs_mul,abs_mul,abs_of_pos hb,div_lt_div_iff_of_pos_right (by norm_num),
    mul_lt_mul_iff_right₀ hb]

theorem symmetricIndependent (ha : M.a = 1) {β : ℝ} (hb : 0 < β)
    (A B : ℝ) {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∀ u : ℝ, |u| ≤ e → ∀ v : ℝ, |v| ≤ f →
      M.activity β (B+v) < M.activity β (A+u)) ↔ |A|+e < |B|-f := by
  simp_rw [M.symmetricOrder ha hb]
  constructor
  · intro h
    have l : f < |B| := by
      by_contra! hB
      have z := h 0 (by simpa) (-B) (by simpa)
      simp at z
      exact (abs_nonneg A).not_gt z
    have a := h e (abs_of_nonneg he).le
    have b := h (-e) (by simp [abs_of_nonneg he])
    have both (v : ℝ) (hv : |v| ≤ f) : |A|+e < |B+v| := by
      rw [← lt_sub_iff_add_lt,abs_lt]
      constructor <;> linarith [(abs_lt.mp (a v hv)).2,(abs_lt.mp (b v hv)).1]
    rcases le_total 0 B with hB|hB
    · rw [abs_of_nonneg hB] at l ⊢
      have z := both (-f) (by simp [abs_of_nonneg hf])
      rwa [← sub_eq_add_neg,abs_of_pos (sub_pos.mpr l)] at z
    · rw [abs_of_nonpos hB] at l ⊢
      have z := both f (abs_of_nonneg hf).le
      rw [abs_of_neg (by linarith : B+f < 0)] at z
      linarith
  · intro h u hu v hv
    have d := abs_sub (B+v) v
    rw [add_sub_cancel_right] at d
    linarith [abs_add_le A u]

theorem symmetricShared (ha : M.a = 1) {β : ℝ} (hb : 0 < β)
    (A B : ℝ) {e : ℝ} (he : 0 ≤ e) :
    (∀ u : ℝ, |u| ≤ e → M.activity β (B+u) < M.activity β (A+u)) ↔
      2*|B-A| * e < B^2-A^2 := by
  simp_rw [M.symmetricOrder ha hb,← sq_lt_sq]
  constructor
  · intro h
    rcases le_total 0 (B-A) with l|l
    · rw [abs_of_nonneg l]; linarith [h (-e) (by simp [abs_of_nonneg he])]
    · rw [abs_of_nonpos l]; linarith [h e (abs_of_nonneg he).le]
  · intro h u hu
    have l := neg_le_abs ((B-A)*u)
    rw [abs_mul] at l
    linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg (B-A))]

theorem arrhenius {β η E : ℝ} (hb : 0 < β) (he : 0 < η) (g : ℝ) :
    let model : VHT := ⟨exp (-β*0),exp (-β*E),β*η/2,exp_pos _,exp_pos _,by positivity⟩
    model.activity β g = 2*sinh (β*η/2)/cosh (β*g/2) := by
  intro model
  exact (model.symmetric (by simp [model]) _).2

private theorem responseBounds {x y c q u d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hq : 0 < q) (hu : 0 < u)
    (h : c*(x+y) = u*(y^2-1)) (e : d*(q*(x+y)+2*u*y-c) = c*(x-y)) :
    |d| < y ∧ |d| * (q*(x+y)+c) < c*(x+y) := by
  have a : c < u*y := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ x+y by positivity)
    linarith [mul_pos (mul_pos hu hy) hx]
  have b : 0 < q*(x+y) := by positivity
  have k : 0 < q*(x+y)+2*u*y-c := by linarith
  have t : |d| * (q*(x+y)+2*u*y-c) < c*(x+y) := by
    rw [← abs_of_pos k,← abs_mul,e,abs_mul,abs_of_pos hc]
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith,by linarith⟩) hc
  refine ⟨lt_of_mul_lt_mul_right (t.trans ?_) k.le,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)) t⟩
  linarith [mul_pos hy (show 0 < q*(x+y)+u*y-c by linarith)]

theorem sensitivity (ha : 1 < M.a) (t : ℝ) :
    |deriv M.odds t| < M.odds t ∧
    |deriv M.odds t| * (M.q*(exp t^2+M.odds t)+(M.p-M.q*M.odds t)) <
      (M.p-M.q*M.odds t)*(exp t^2+M.odds t) := by
  obtain ⟨hy,h⟩ := M.solution t
  have hq := M.pq.2.1
  have c := (lt_div_iff₀ hq).mp (M.asymmetric ha t).2
  have := M.ht
  apply responseBounds (by positivity) hy (by linarith) hq (by positivity) h
  have dy := (M.smooth t).hasDerivAt
  have dx := hasDerivAt_exp t
  have l := ((dy.const_mul M.q).const_sub M.p).mul ((dx.pow 2).add dy)
  have r := (dx.const_mul (2*M.τ)).mul ((dy.pow 2).sub_const 1)
  have eq := (l.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun z => Eq.symm (M.solution z).2))).unique r
  norm_num at eq
  unfold balanced at h
  linarith only [eq,h]

private theorem numerator (ha : 1 < M.a) (t : ℝ) :
    0 < M.p-M.q*M.odds t ∧ M.p-M.q*M.odds t < M.r+M.s*M.odds t := by
  obtain ⟨l,h⟩ := M.asymmetric ha t
  constructor
  · linarith [(lt_div_iff₀ M.pq.2.1).mp h]
  · unfold p q r s
    linarith [M.pq.2.2,mul_lt_mul_of_pos_left l (exp_pos M.w)]

private theorem forwardPos (ha : 1 < M.a) (t : ℝ) : 0 < M.current t := by
  have a := M.numerator ha t
  have := a.1.trans a.2
  have := (M.solution t).1
  unfold current
  positivity

theorem positive (t : ℝ) : 0 < M.current t := by
  rcases lt_trichotomy M.a 1 with h|h|h
  · rw [(M.reflection t).2.2]
    exact mul_pos M.ha (M.dual.forwardPos ((one_lt_div M.ha).mpr h) _)
  · rw [(M.symmetric h t).2]
    exact div_pos (mul_pos zero_lt_two (sinh_pos_iff.mpr M.hw)) (cosh_pos _)
  · exact M.forwardPos h t


private theorem logBound {x y c q n s d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hn : c < n) (hs : |s| ≤ q)
    (h : |d| * (q*(x+y)+c) < c*(x+y)) :
    |1+s*d/n-(2*x+d)/(x+y)| ≤ 2 := by
  have a : 0 < x+y := by positivity
  have b := hc.trans hn
  have main : |(y-x)/(x+y)| ≤ 1 := by
    rw [abs_div,abs_of_pos a,div_le_iff₀ a,one_mul,abs_le]
    constructor <;> linarith
  have residual : |s*d/n| + |d/(x+y)| ≤ 1 := by
    rw [abs_div,abs_div,abs_mul,abs_of_pos a,abs_of_pos b]
    have u : |s| * |d| / n ≤ q * |d| / c :=
      div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hs) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) hc hn.le
    refine (add_le_add u le_rfl).trans ?_
    field_simp
    linarith
  rw [show 1+s*d/n-(2*x+d)/(x+y) = (y-x)/(x+y)+(s*d/n-d/(x+y)) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  linarith [abs_sub (s*d/n) (d/(x+y))]

private theorem forwardDerivative (ha : 1 < M.a) (t : ℝ) :
    ∃ d, HasDerivAt (fun z => log (M.current z)) d t ∧ |d| ≤ 2 := by
  have n (u : ℝ) := (M.numerator ha u).1.trans (M.numerator ha u).2
  have den (u : ℝ) : 0 < exp u^2+M.odds u := add_pos (by positivity) (M.solution u).1
  have e (u : ℝ) : log (M.current u) =
      u+log (M.r+M.s*M.odds u)-log (exp u^2+M.odds u) := by
    rw [current,log_div (mul_pos (exp_pos _) (n u)).ne' (den u).ne',
      log_mul (exp_pos _).ne' (n u).ne',log_exp]
  simp_rw [e]
  have y := (M.smooth t).hasDerivAt
  have dn := ((y.const_mul M.s).const_add M.r).log (n t).ne'
  have dl := (((hasDerivAt_exp t).pow 2).add y).log (den t).ne'
  refine ⟨_,((hasDerivAt_id' t).add dn).sub dl,?_⟩
  have hs : |M.s| ≤ M.q := by
    unfold s q
    rw [abs_le]
    constructor <;> linarith [exp_pos M.w,mul_pos M.ha (exp_pos (-M.w))]
  obtain ⟨a,b⟩ := M.numerator ha t
  have l := logBound (by positivity : 0 < exp t^2) (M.solution t).1 a b hs (M.sensitivity ha t).2
  norm_num
  convert l using 2
  ring

theorem logOdds (t : ℝ) : |deriv (fun z => log (M.odds z)) t| < 1 := by
  have bound (N : VHT) (u : ℝ) (ha : 1 < N.a) :
      |deriv (fun z => log (N.odds z)) u| < 1 := by
    have hy := (N.solution u).1
    rw [((N.smooth u).hasDerivAt.log hy.ne').deriv,abs_div,abs_of_pos hy,
      div_lt_iff₀ hy,one_mul]
    exact (N.sensitivity ha u).1
  rcases lt_trichotomy M.a 1 with h|h|h
  · have e (u : ℝ) : log (M.odds u) = -log (M.dual.odds (-u)) := by
      rw [(M.reflection u).1,log_inv,neg_neg]
    have hd := (M.dual.smooth (-t)).hasDerivAt.log (M.dual.solution (-t)).1.ne'
    have l := bound M.dual (-t) ((one_lt_div M.ha).mpr h)
    rw [hd.deriv] at l
    simp_rw [e]
    have dd : HasDerivAt (fun u => -log (M.dual.odds (-u))) _ t := (hd.comp t (hasDerivAt_id' t).neg).neg
    rw [dd.deriv]
    simpa using l
  · simp [fun u => (M.symmetric h u).1]
  · exact bound M t h

theorem logCurrent (t : ℝ) : ∃ d, HasDerivAt (fun z => log (M.current z)) d t ∧ |d| ≤ 2 := by
  rcases lt_trichotomy M.a 1 with h|h|h
  · have e (u : ℝ) : log (M.current u) = log M.a+log (M.dual.current (-u)) := by
      rw [(M.reflection u).2.2,log_mul M.ha.ne' (M.dual.positive _).ne']
    simp_rw [e]
    obtain ⟨d,hd,l⟩ := M.dual.forwardDerivative ((one_lt_div M.ha).mpr h) (-t)
    exact ⟨_,(hd.comp t (hasDerivAt_id' t).neg).const_add _,by simpa using l⟩
  · have e (u : ℝ) : log (M.current u) = log (2*sinh M.w)-log (cosh u) := by
      rw [(M.symmetric h u).2,log_div (mul_pos zero_lt_two (sinh_pos_iff.mpr M.hw)).ne'
        (cosh_pos _).ne']
    simp_rw [e]
    refine ⟨_,((hasDerivAt_cosh t).log (cosh_pos t).ne').const_sub _,?_⟩
    rw [abs_neg,abs_div,abs_of_pos (cosh_pos t),div_le_iff₀ (cosh_pos t),abs_le,sinh_eq,cosh_eq]
    constructor <;> linarith [exp_pos t,exp_pos (-t)]
  · exact M.forwardDerivative h t

def response (β g : ℝ) := log (M.activity β g)/β

theorem globalDerivative {β : ℝ} (hb : 0 < β) (g : ℝ) :
    DifferentiableAt ℝ (M.response β) g ∧ |deriv (M.response β) g| ≤ 1 := by
  obtain ⟨d,hd,l⟩ := M.logCurrent (β*g/2)
  have h : HasDerivAt (M.response β) (d/2) g := by
    convert (hd.comp g (((hasDerivAt_id' g).const_mul β).div_const 2)).div_const β using 1
    · rfl
    field_simp
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem logError {β : ℝ} (hb : 0 < β) (g l : ℝ) :
    |M.response β l-M.response β g| ≤ |l-g| := by
  have d := fun z (_ : z ∈ Set.univ) => (M.globalDerivative hb z).1
  have b : ∀ z ∈ Set.univ, ‖deriv (M.response β) z‖ ≤ 1 := fun z _ => by
    rw [Real.norm_eq_abs]; exact (M.globalDerivative hb z).2
  simpa only [Real.norm_eq_abs,one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le d b (Set.mem_univ g) (Set.mem_univ l)

theorem transfer {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (N : VHT) (x : Site E) (y : Site F) {β : ℝ} (hb : 0 < β)
    (h : x.budget+y.budget < M.response β x.base-N.response β y.base) :
    N.activity β y.estimate < M.activity β x.estimate := by
  have a := (M.logError hb x.base x.estimate).trans x.freeError
  have b := (N.logError hb y.base y.estimate).trans y.freeError
  have e := orderOfGap b a (by linarith : y.budget+x.budget < M.response β x.base-N.response β y.base)
  exact (log_lt_log_iff (N.positive _) (M.positive _)).mp
    ((div_lt_div_iff_of_pos_right hb).mp e)


theorem rates (t θ : ℝ) :
    let v := M.a*exp M.w/exp t
    let vr := M.a*exp (-M.w)*exp t
    let h := exp M.w*exp t
    let hr := exp (-M.w)/exp t
    let k := M.τ*exp t^2
    let kr := M.τ/exp t^2
    0 < v ∧ 0 < vr ∧ 0 < h ∧ 0 < hr ∧ 0 < k ∧ 0 < kr ∧
    M.rhs t θ = (v+hr)*(1-θ)-(vr+h)*θ+2*kr*(1-θ)^2-2*k*θ^2 ∧
    M.current t = (v-hr)*(1-M.cover t)+(h-vr)*M.cover t := by
  have := M.ha
  have := M.ht
  dsimp
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity,?_,?_⟩
  · unfold rhs p q; ring
  · rw [(M.currentIdentity t).1]; unfold r s; ring

theorem gridRemainder (N : VHT) {β : ℝ} (hb : 0 < β) {x y X Y mesh : ℝ}
    (hx : |x-X| ≤ mesh/2) (hy : |y-Y| ≤ mesh/2) :
    |(M.response β x-N.response β y)-(M.response β X-N.response β Y)| ≤ mesh :=
  (difference ((M.logError hb X x).trans hx) ((N.logError hb Y y).trans hy)).trans
    (by linarith)
