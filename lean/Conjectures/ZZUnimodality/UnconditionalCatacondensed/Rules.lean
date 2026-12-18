import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Local

namespace ZZCatacondensedUnimod.Bounds
open Fr

def includes (a r : EnclosureRow) : Bool :=
  decide (a.nodes = r.nodes ∧ (r.large = 1 → a.large = 1) ∧ a.pLo ≤ r.pLo ∧
    r.pHi ≤ a.pHi ∧ a.chiLo ≤ r.chiLo ∧ r.chiHi ≤ a.chiHi ∧ a.fLo ≤ r.fLo ∧ a.hLo ≤ r.hLo)

def validInput (a : EnclosureRow) (rs : List EnclosureRow) :=
  decide (a.pHi ≤ 100000) && rs.all (includes a)

private theorem mono {a b : ℤ} (h : a ≤ b) : ticks a ≤ ticks b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem validity {a : EnclosureRow} {rs : List EnclosureRow} (v : validInput a rs) :
    a.pHi ≤ 100000 ∧ ∀ x : CellPoint, x.row ∈ rs → region x.row x.p x.chi → inside a x := by
  simp only [validInput,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,includes] at v
  refine ⟨v.1,?_⟩
  rintro x h ⟨p,P,c,C⟩
  obtain ⟨n,b,lp,hp,lx,hx,f,g⟩ := v.2 _ h
  exact ⟨⟨(mono lp).trans p,P.trans (mono hp),(mono lx).trans c,C.trans (mono hx)⟩,
    n.symm,b,mono f,mono g⟩

def track (sl : Slab) (a b : EnclosureRow) (l h : ℤ) (L J d j : ℕ) :=
  ∀ i, j ≤ i → i ≤ d → witnessed sl a b (tick l) (tick h) L J d i

def pass (sl : Slab) (a b r : EnclosureRow) (l h : ℤ) (L J d j : ℕ) :=
  labelsOK sl a b r L && (evaluate sl a b (tick l) (tick h) L J d j).fits r

theorem last (sl : Slab) (a b r : EnclosureRow) (l h : ℤ) (L J d : ℕ)
    (cv : covered sl r) (ok : pass sl a b r l h L J d d) :
    track sl a b l h L J d d := by
  intro i hi hh
  obtain rfl := le_antisymm hi hh
  exact ⟨r,cv,by simpa only [pass,Bool.and_eq_true] using ok⟩

theorem more (sl : Slab) (a b r : EnclosureRow) (l h : ℤ) (L J d j : ℕ)
    (cv : covered sl r) (ok : pass sl a b r l h L J d j)
    (rest : track sl a b l h L J d (j+1)) : track sl a b l h L J d j := by
  intro i hi hh
  rcases hi.eq_or_lt with e|e
  · subst i; exact ⟨r,cv,by simpa only [pass,Bool.and_eq_true] using ok⟩
  · exact rest i e hh

def handles (sl : Slab) (xs ys : List EnclosureRow) (l h : ℤ) (L J : ℕ) :=
  claim sl xs ys (tick l) (tick h) L J

def params (l : ℤ) (L J : ℕ) : Bool := decide (0 ≤ l ∧ J ≤ 16 ∧ (L = 0 → J = 0))

theorem box (sl : Slab) (xs ys : List EnclosureRow) (a b : EnclosureRow)
    (l h : ℤ) (L J d : ℕ)
    (vx : validInput a xs) (vy : validInput b ys) (hp : params l L J)
    (w : track sl a b l h L J d 0) : handles sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  obtain ⟨pa,ex⟩ := validity vx
  obtain ⟨pb,ey⟩ := validity vy
  obtain ⟨pl,j,flag⟩ := of_decide_eq_true hp
  have nn : 0 ≤ (tick l).val := by rw [val_tick]; unfold ticks; positivity
  exact local_step (ex x mx hx) (ey y my hy) pa pb nn t T lo up j flag
    (fun i => w i (Nat.zero_le _))

theorem flipBox (sl : Slab) (xs ys : List EnclosureRow) (l h : ℤ) (L J : ℕ)
    (p : handles sl xs ys l h L J) : handles sl ys xs l h L J := swap p

theorem glue (sl : Slab) (xs ys zs : List EnclosureRow) (l h : ℤ) (L J : ℕ)
    (p : handles sl xs zs l h L J) (q : handles sl ys zs l h L J) :
    handles sl (xs++ys) zs l h L J := by
  intro x y mx my
  rcases List.mem_append.mp mx with hx|hx
  · exact p x y hx my
  · exact q x y hx my

theorem bisectT (sl : Slab) (xs ys : List EnclosureRow) (l m h : ℤ) (L J : ℕ)
    (p : handles sl xs ys l m L J) (q : handles sl xs ys m h L J) :
    handles sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  rcases le_total e (tick m).val with em|em
  · exact p x y mx my hx hy i lo up e t em
  · exact q x y mx my hx hy i lo up e em T

theorem bisectL (sl : Slab) (xs ys : List EnclosureRow) (l h : ℤ) (L M J : ℕ)
    (p : handles sl xs ys l h L M) (q : handles sl xs ys l h (M+1) J) :
    handles sl xs ys l h L J := by
  intro x y mx my hx hy i lo up e t T
  rcases le_or_gt i M with he|he
  · exact p x y mx my hx hy i lo he e t T
  · exact q x y mx my hx hy i he up e t T

def incl (sl : Slab) (xs : List EnclosureRow) := ∀ r ∈ xs, r ∈ sl.cells

theorem inclSelf (sl : Slab) : incl sl sl.cells := fun _ h => h

theorem inclTail (sl : Slab) (r : EnclosureRow) (rs : List EnclosureRow)
    (p : incl sl (r :: rs)) : incl sl rs := fun a ha => p a (List.mem_cons_of_mem _ ha)

theorem inclHead (sl : Slab) (r : EnclosureRow) (rs : List EnclosureRow)
    (p : incl sl (r :: rs)) : covered sl r :=
  fun _ _ h => ⟨r,⟨p r List.mem_cons_self,h⟩,rfl,rfl,le_rfl,le_rfl⟩

def joins (vert : Bool) (a b r : EnclosureRow) : Bool :=
  decide (r.nodes = a.nodes ∧ r.nodes = b.nodes ∧ r.large = a.large ∧ r.large = b.large ∧
    a.fLo ≤ r.fLo ∧ b.fLo ≤ r.fLo ∧ a.hLo ≤ r.hLo ∧ b.hLo ≤ r.hLo ∧
    (if vert then
      a.pLo ≤ r.pLo ∧ b.pLo ≤ r.pLo ∧ r.pHi ≤ a.pHi ∧ r.pHi ≤ b.pHi ∧
      a.chiLo ≤ r.chiLo ∧ r.chiHi ≤ b.chiHi ∧ b.chiLo ≤ a.chiHi
    else
      a.chiLo ≤ r.chiLo ∧ b.chiLo ≤ r.chiLo ∧ r.chiHi ≤ a.chiHi ∧ r.chiHi ≤ b.chiHi ∧
      a.pLo ≤ r.pLo ∧ r.pHi ≤ b.pHi ∧ b.pLo ≤ a.pHi))

theorem joinBoxes (sl : Slab) (vert : Bool) (a b r : EnclosureRow)
    (pa : covered sl a) (pb : covered sl b) (ok : joins vert a b r) : covered sl r := by
  intro p x hr
  obtain ⟨an,bn,al,bl,af,bf,ah,bh,geo⟩ := of_decide_eq_true ok
  have sides : region a p x ∨ region b p x := by
    obtain ⟨l,h,c,d⟩ := hr
    split at geo
    · obtain ⟨a1,a2,a3,a4,b1,b2,e⟩ := geo
      rcases le_total x (ticks a.chiHi) with g|g
      · exact Or.inl ⟨(mono a1).trans l,h.trans (mono a3),(mono b1).trans c,g⟩
      · exact Or.inr ⟨(mono a2).trans l,h.trans (mono a4),(mono e).trans g,d.trans (mono b2)⟩
    · obtain ⟨a1,a2,a3,a4,b1,b2,e⟩ := geo
      rcases le_total p (ticks a.pHi) with g|g
      · exact Or.inl ⟨(mono b1).trans l,g,(mono a1).trans c,d.trans (mono a3)⟩
      · exact Or.inr ⟨(mono e).trans g,h.trans (mono b2),(mono a2).trans c,d.trans (mono a4)⟩
  rcases sides with side|side
  · obtain ⟨v,mem,n,l,f,h⟩ := pa _ _ side
    exact ⟨v,mem,n.trans an.symm,l.trans al.symm,f.trans (mono af),h.trans (mono ah)⟩
  · obtain ⟨v,mem,n,l,f,h⟩ := pb _ _ side
    exact ⟨v,mem,n.trans bn.symm,l.trans bl.symm,f.trans (mono bf),h.trans (mono bh)⟩

end ZZCatacondensedUnimod.Bounds
