module

public import FormalChemResearch.EnzymeCRNT.Faces

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

def Branch.loss (s : Branch) := s.a*s.g*s.f

theorem Branch.cubic_estimates (s : Branch) (hp : s.Positive) :
    3*s.C ≤ s.A*s.B ∧ 2*s.B ≤ s.A^2 ∧ 4*s.loss ≤ s.A*s.B ∧
    (s.A*s.C ≤ 2*s.B^2 ∨ 2*s.A*s.loss ≤ s.B^2) := by
  obtain ⟨a,e,b,v,g,f⟩ := hp
  have h₁ : (s.A-s.e)*s.C ≤ s.B^2 := by
    rw [← sub_nonneg]
    simp only [A,B,C,ell]
    ring_nf
    positivity
  have h₂ : 4*s.e*s.loss ≤ s.B^2 := by
    rw [← sub_nonneg]
    apply le_trans (sq_nonneg (s.g*s.a-s.e*s.f))
    rw [← sub_nonneg]
    simp only [B,loss,ell]
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [← sub_nonneg]
    simp only [A,B,C,ell]
    ring_nf
    positivity
  · rw [← sub_nonneg]
    simp only [A,B,ell]
    ring_nf
    positivity
  · have eq : s.A*s.B - 4*s.loss = (s.f-s.g)^2*s.a +
        (s.A*s.B - 4*s.loss - (s.f-s.g)^2*s.a) := by ring
    rw [← sub_nonneg,eq]
    apply add_nonneg (mul_nonneg (sq_nonneg _) a.le)
    simp only [A,B,ell,loss]
    ring_nf
    positivity
  · rcases le_total s.e (s.A-s.e) with h | h
    · left
      have hc : 0 < s.C := by unfold C; positivity
      linarith [mul_le_mul_of_nonneg_right h hc.le]
    · right
      have hn : 0 ≤ s.loss := by unfold loss; positivity
      linarith [mul_le_mul_of_nonneg_right h hn]

theorem product_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : a+b+c ≤ d) : 27*(a*b*c) ≤ d^3 := by
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hd 3)
  linarith only [mul_nonneg (sq_nonneg (2*a-b-c)) (show 0 ≤ a+4*(b+c) by positivity),
    mul_nonneg ha (sq_nonneg (b-c))]

theorem cubic_ordered {L R : Branch} (hl : L.Positive) (hr : R.Positive)
    {u n : ℝ} (h₁ : L.B ≤ u)
    (he : (L.A*u-L.C)*(R.B-u) = (R.A*u-R.C)*(u-L.B))
    (hc : 6*n ≤ L.C*R.C) (hn : n ≤ L.loss*R.loss) :
    4*n ≤ (L.A*u-L.C)*(R.A*u-R.C) := by
  obtain ⟨_,la,lb,lc,_⟩ := Branch.bounds hl
  obtain ⟨_,ra,rb,rc,_⟩ := Branch.bounds hr
  obtain ⟨l₁,_⟩ := L.cubic_estimates hl
  obtain ⟨r₁,_,_,hR⟩ := R.cubic_estimates hr
  let x := L.A*u-L.C
  let y := R.A*u-R.C
  have hxl : 2*L.A*u ≤ 3*x := by unfold x; linarith [mul_le_mul_of_nonneg_left h₁ la.le]
  have hx : 0 < x := by have := lb.trans_le h₁; linarith [mul_pos la this]
  have hx' : 2*L.C ≤ x := by unfold x; linarith [mul_le_mul_of_nonneg_left h₁ la.le]
  have eq : x*(R.B-u) = y*(u-L.B) := he
  have hy : 0 < y := by
    by_contra! hy
    have hl' := (mul_nonpos_of_nonpos_of_nonneg hy (sub_nonneg.mpr h₁))
    rw [← eq] at hl'
    have := nonpos_of_mul_nonpos_right hl' hx
    unfold y at hy
    linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp this) ra.le]
  have hxy : L.A*(R.B-u) ≤ y := by
    apply le_of_mul_le_mul_left _ hx
    rw [← mul_assoc,mul_comm x, mul_assoc,eq,← mul_assoc]
    exact (by
      have h : L.A*(u-L.B) ≤ x := by unfold x; linarith
      nlinarith [mul_le_mul_of_nonneg_right h hy.le])
  have hy' : L.A*(R.A*R.B-R.C) ≤ (R.A+L.A)*y := by
    unfold y at *
    linarith [mul_le_mul_of_nonneg_left hxy ra.le]
  change 4*n ≤ x*y
  rcases le_total R.A L.A with h | h
  · have he' : R.C ≤ y := by
      apply le_of_mul_le_mul_left _ la
      linarith [mul_le_mul_of_nonneg_right h hy.le,mul_le_mul_of_nonneg_left r₁ la.le]
    linarith [mul_le_mul hx' he' rc.le hx.le,mul_pos hx hy]
  have hyb : L.A*R.B ≤ 3*y := by
    apply le_of_mul_le_mul_left _ ra
    linarith [mul_le_mul_of_nonneg_right h hy.le,mul_le_mul_of_nonneg_left r₁ la.le]
  have hb : L.A*R.B ≤ 3*R.A*u := by unfold y at hyb; linarith
  have hbound : 2*L.A^2 * u * R.B ≤ 9 * (x*y) := by
    have hpos := lb.trans_le h₁
    linarith [mul_le_mul hxl hyb (by positivity) (by positivity),mul_pos hx hy]
  have result (a b : ℝ) (ha : 0 ≤ a) (hal : 27*a ≤ L.A^3)
      (hbr : 2*R.A*b ≤ R.B^2) : 4*(a*b) ≤ x*y := by
    have h₃ : 2*L.A*b ≤ 3*R.B*u := by
      apply le_of_mul_le_mul_left _ ra
      linarith [mul_le_mul_of_nonneg_left hbr la.le,mul_le_mul_of_nonneg_right hb rb.le]
    apply le_of_mul_le_mul_left _ la
    linarith [mul_le_mul_of_nonneg_left h₃ ha,
      mul_le_mul_of_nonneg_right hal (mul_pos rb (lb.trans_le h₁)).le,
      mul_le_mul_of_nonneg_left hbound la.le,mul_pos la (mul_pos hx hy)]
  rcases hR with hR | hR
  · have hcl : 27*L.C ≤ L.A^3 := by
      obtain ⟨a,e,b,v,g,f⟩ := hl
      exact product_bound (add_nonneg f.le g) a.le v.le (by unfold Branch.A Branch.ell; linarith)
    have := result L.C (R.C/6) lc.le hcl (by linarith [sq_nonneg R.B])
    linarith
  · have hL : 0 ≤ L.loss := mul_nonneg (mul_nonneg hl.1.le hl.2.2.2.2.1) hl.2.2.2.2.2.le
    have hcl : 27*L.loss ≤ L.A^3 := by
      obtain ⟨a,e,b,v,g,f⟩ := hl
      exact product_bound a.le g f.le (by unfold Branch.A Branch.ell; linarith)
    linarith [result _ _ hL hcl hR]

theorem cubic_root {L R : Branch} (hl : L.Positive) (hr : R.Positive)
    {u t n : ℝ} (htu : t < u) (h : L.B ≤ R.B)
    (hq : ∀ z : ℝ, (L.A+R.A)*(z-t)*(z-u) =
      (L.C-L.A*z)*(R.B-z)+(R.C-R.A*z)*(L.B-z))
    (hc : 6*n ≤ L.C*R.C) (hn : n ≤ L.loss*R.loss) :
    4*n ≤ (L.A*u-L.C)*(R.A*u-R.C)+u*(u-L.B)*(R.B-u) := by
  obtain ⟨_,la,lb,lc,_⟩ := Branch.bounds hl
  obtain ⟨_,ra,_,rc,_⟩ := Branch.bounds hr
  have h₁ := (L.cubic_estimates hl).1
  have h₂ := (R.cubic_estimates hr).1
  have hu : L.B ≤ u := by
    by_contra! he
    have := mul_pos (mul_pos (add_pos la ra) (sub_pos.mpr (htu.trans he))) (sub_pos.mpr he)
    rw [hq] at this
    linarith [mul_nonpos_of_nonpos_of_nonneg (show L.C-L.A*L.B ≤ 0 by linarith) (sub_nonneg.mpr h)]
  have eq : (L.A*u-L.C)*(R.B-u) = (R.A*u-R.C)*(u-L.B) := by linarith [hq u]
  have hv : u ≤ R.B := by
    by_contra! he
    have h₃ : 0 < L.A*u-L.C := by linarith [mul_le_mul_of_nonneg_left hu la.le]
    have h₄ : 0 < R.A*u-R.C := by linarith [mul_lt_mul_of_pos_left he ra]
    linarith [mul_neg_of_pos_of_neg h₃ (sub_neg.mpr he),
      mul_nonneg h₄.le (sub_nonneg.mpr hu)]
  exact le_add_of_le_of_nonneg (cubic_ordered hl hr hu eq hc hn)
    (mul_nonneg (mul_nonneg (lb.trans_le hu).le (sub_nonneg.mpr hu)) (sub_nonneg.mpr hv))

set_option maxHeartbeats 1500000 in
theorem cubic_leaf {p : Params} (hp : CorePositive p) (hb : p.b4 = 0) (hd : p.b10 = 0)
    (hc : 6*N₆ p ≤ P₆ p) : 4*N₆ p ≤ (coefficients p).R (coefficients p).upper := by
  obtain ⟨ha,h₃,h₅,_⟩ := core_coefficients hp
  have hs := core_stable hp
  obtain ⟨_,hlt,_⟩ := Sextic.interlace hs ha h₃ h₅
  obtain ⟨hv,hw⟩ := (coefficients p).vieta ha (Sextic.discriminant_nonneg hs ha)
  let L := leftBranch p
  let R := rightBranch p
  let s := coefficients p
  have hq (z : ℝ) : (L.A+R.A)*(z-s.lower)*(z-s.upper) =
      (L.C-L.A*z)*(R.B-z)+(R.C-R.A*z)*(L.B-z) := by
    calc
      _ = s.Q z := by
        have h₁ : s.c₁ = L.A+R.A := by simp [s,L,R,coefficients,hb,hd]
        unfold Sextic.Q
        change s.c₃ = s.c₁*(s.lower+s.upper) at hv
        change s.p₅ = s.c₁*s.lower*s.upper at hw
        rw [hv,hw,h₁]
        ring
      _ = _ := by simp [s,L,R,Sextic.Q,coefficients,hb,hd]; ring
  have he (z : ℝ) : s.R z = (L.A*z-L.C)*(R.A*z-R.C)+z*(z-L.B)*(R.B-z) := by
    simp [s,L,R,Sextic.R,coefficients,hb,hd]
    ring
  rw [← constant_term] at hc
  have hC : 6*N₆ p ≤ L.C*R.C := by simpa [coefficients,hb,hd,L,R] using hc
  obtain ⟨hl,hr,_,_,hz,hq',hv',hy'⟩ := hp
  have hn : N₆ p ≤ L.loss*R.loss := by
    have a : 0 < p.a := hl.1
    have c : 0 < p.c := hr.1
    have g : 0 ≤ p.e4 := hl.2.2.2.2.1
    have f : 0 ≤ p.f10 := hr.2.2.2.2.1
    rw [← sub_nonneg]
    simp only [N₆,L,R,Branch.loss,leftBranch,rightBranch,hb,hd]
    ring_nf
    positivity
  change 4*N₆ p ≤ s.R s.upper
  rw [he]
  rcases le_total L.B R.B with h | h
  · exact cubic_root hl hr hlt h hq hC hn
  · have hrq (z : ℝ) : (R.A+L.A)*(z-s.lower)*(z-s.upper) =
        (R.C-R.A*z)*(L.B-z)+(L.C-L.A*z)*(R.B-z) := by linarith [hq z]
    rw [mul_comm L.C] at hC
    rw [mul_comm L.loss] at hn
    linarith [cubic_root hr hl hlt h hrq hC hn]
