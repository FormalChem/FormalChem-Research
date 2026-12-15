import BoxAtUpper
import BoxSeedSound
import BoxUpperData

namespace RefinedBMV.AllNCubic.Interior
open Finset

theorem box_upper_lookup {s} (S : BoxIndexedSource s) (kb lb prec k n : ℕ)
    (b g : Array ℤ) (q : Array (Array ℤ)) (support : (S.terms.map BoxAxisIndex.q).toFinset=range n)
    (hb : ∀ a ∈ S.terms, boxAxisMassUpper (S.beta a.beta).thirds kb 63 prec k
      (S.beta a.beta).degree (S.beta a.beta).step = b[a.beta]?.getD 0)
    (hg : ∀ i : Fin n, boxAtUpperWeight S b prec i.val=g[i.val]?.getD 0)
    (hq : ∀ i : Fin n, ∀ l : Fin (lb+1), boxAxisMassUpper (S.q i.val).thirds lb 12 prec l.val
      (S.q i.val).degree (S.q i.val).step = (q[i.val]?.getD #[])[l.val]?.getD 0)
    (w : ℤ) :
    boxHorner w (lb+1) (boxMassUpper s kb lb prec k) =
      boxHorner w (lb+1) (boxAtUpperValue g q n prec) := by
  apply box_horner_congr; intro l hl
  rw [←box_at_upper_eq S kb lb prec k l]
  simp only [BoxIndexedSource.upper,boxGroupedSum,boxAtUpperValue,support]
  apply congrArg (fun z : ℤ => boxCeilDiv z _)
  apply sum_congr rfl; intro i hi
  rw [←hg ⟨i,mem_range.mp hi⟩,hq ⟨i,mem_range.mp hi⟩ ⟨l,hl⟩]
  apply congrArg (fun z : ℤ => z*_)
  unfold boxAtUpperWeight
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by rw [hb a ha]

end RefinedBMV.AllNCubic.Interior
