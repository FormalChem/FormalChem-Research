import BoxJetCheck

namespace RefinedBMV.AllNCubic.Interior

theorem box_margin_entry_sign (d : ℕ) (a : Array (ℕ × ℕ × BoxIntegerJet))
    (h : a.all (fun t => t.2.2.signCheck d)=true) (i : ℕ) (hi : i<a.size) :
    (a[i]?.getD default).2.2.signCheck d=true := by
  simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using (Array.all_eq_true.mp h i hi)

end RefinedBMV.AllNCubic.Interior
