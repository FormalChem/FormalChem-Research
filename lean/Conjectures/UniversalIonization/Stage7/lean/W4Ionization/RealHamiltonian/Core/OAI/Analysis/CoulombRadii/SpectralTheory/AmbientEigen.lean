/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/SpectralTheory/AmbientEigen.lean (Apache-2.0). Imports narrowed. -/
import Mathlib
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FormDomain.H1Pairing
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.FormDomain.SortedCut
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.SpectralTheory.SectorBottomBridge

namespace OAI

section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
namespace Coulomb
lemma massPair_congr {n:ℕ} (u v u' v':H1Vector n)
    (hu:∀ s,u.value s=ᵐ[volume]u'.value s) (hv:∀ s,v.value s=ᵐ[volume]v'.value s) :
    massPair u v=massPair u' v' := by
  unfold massPair
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [hu s,hv s] with x hx hy
  rw [hx,hy]
lemma formPair_congr {M n:ℕ} (S:Nuclei M) (u v u' v':H1Vector n)
    (hu:∀ s,u.value s=ᵐ[volume]u'.value s) (hv:∀ s,v.value s=ᵐ[volume]v'.value s) :
    formPair S u v=formPair S u' v' := by
  have he:∀ s,(u.add v).value s=ᵐ[volume](u'.add v').value s:=fun s => (hu s).add (hv s)
  have hh:=form_congr_ae S (u.add v) (u'.add v') he
  linarith [formPair_polarization S u v,formPair_polarization S u' v',form_congr_ae S u u' hu,form_congr_ae S v v' hv]
lemma massPair_symm {n:ℕ} (u v:H1Vector n) : massPair u v=massPair v u := by
  simp only [massPair,real_inner_comm]
lemma formPair_symm {M n:ℕ} (S:Nuclei M) (u v:H1Vector n) : formPair S u v=formPair S v u := by
  simp only [formPair,kineticPair,nuclearPair,repulsionPair,real_inner_comm]
lemma massPair_rsmul_right {n:ℕ} (u v:H1Vector n) (t:ℝ) : massPair u (v.rsmul t)=t*massPair u v := by
  simp only [massPair,H1Vector.rsmul,←Complex.real_smul,real_inner_smul_right,integral_const_mul,Finset.mul_sum]
lemma formPair_rsmul_right {M n:ℕ} (S:Nuclei M) (u v:H1Vector n) (t:ℝ) :
    formPair S u (v.rsmul t)=t*formPair S u v := by
  unfold formPair kineticPair nuclearPair repulsionPair
  simp only [H1Vector.rsmul,←Complex.real_smul,real_inner_smul_right]
  simp_rw [mul_left_comm _ t,integral_const_mul,←Finset.mul_sum]
  ring
lemma massPair_rsmul_left {n:ℕ} (u v:H1Vector n) (t:ℝ) : massPair (u.rsmul t) v=t*massPair u v := by
  rw [massPair_symm,massPair_rsmul_right,massPair_symm v u]
lemma formPair_rsmul_left {M n:ℕ} (S:Nuclei M) (u v:H1Vector n) (t:ℝ) :
    formPair S (u.rsmul t) v=t*formPair S u v := by
  rw [formPair_symm,formPair_rsmul_right,formPair_symm S v u]
lemma massPair_permutation {n:ℕ} (u v:H1Vector n) (p:Equiv.Perm (Fin n)) :
    massPair (u.permutation p) (v.permutation p)=massPair u v := by
  have he:∀ s,((u.add v).permutation p).value s=ᵐ[volume]((u.permutation p).add (v.permutation p)).value s :=
    fun s => Eventually.of_forall fun x => by simp only [permutation_value,H1Vector.add]
  have hh:=mass_congr_ae _ _ he
  rw [mass_permutation] at hh
  have h:=massPair_polarization (u.permutation p) (v.permutation p)
  rw [mass_permutation,mass_permutation,←hh] at h
  linarith [massPair_polarization u v]
lemma formPair_permutation {M n:ℕ} (S:Nuclei M) (u v:H1Vector n) (p:Equiv.Perm (Fin n)) :
    formPair S (u.permutation p) (v.permutation p)=formPair S u v := by
  have he:∀ s,((u.add v).permutation p).value s=ᵐ[volume]((u.permutation p).add (v.permutation p)).value s :=
    fun s => Eventually.of_forall fun x => by simp only [permutation_value,H1Vector.add]
  have hh:=form_congr_ae S _ _ he
  rw [form_permutation] at hh
  have h:=formPair_polarization S (u.permutation p) (v.permutation p)
  rw [form_permutation,form_permutation,←hh] at h
  linarith [formPair_polarization S u v]
lemma massPair_finiteSum {n:ℕ} {ι:Type*} [Fintype ι] (u:H1Vector n) (v:ι → H1Vector n) :
    massPair u (H1Vector.finiteSum v)=∑ i,massPair u (v i) := by
  unfold massPair
  simp only [H1Vector.finiteSum,inner_sum]
  simp_rw [integral_finsetSum _ (fun i _ => memlp_real_inner_integrable (u.value_L2 _) ((v i).value_L2 _))]
  exact Finset.sum_comm
lemma formPair_finiteSum {M n:ℕ} {ι:Type*} [Fintype ι] (S:Nuclei M) (u:H1Vector n) (v:ι → H1Vector n) :
    formPair S u (H1Vector.finiteSum v)=∑ i,formPair S u (v i) := by
  have hT:kineticPair u (H1Vector.finiteSum v)=∑ i,kineticPair u (v i) := by
    unfold kineticPair
    simp only [H1Vector.finiteSum,inner_sum]
    simp_rw [integral_finsetSum _ (fun i _ => formPair_kinetic_integrable u (v i) _ _)]
    rw [←Finset.mul_sum]
    congr 1
    calc
      _ = ∑ s,∑ i,∑ a,∫ x,inner ℝ (u.gradient s a x) ((v i).gradient s a x) :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hN:nuclearPair S u (H1Vector.finiteSum v)=∑ i,nuclearPair S u (v i) := by
    unfold nuclearPair
    simp only [H1Vector.finiteSum,inner_sum,Finset.mul_sum]
    simp_rw [integral_finsetSum _ (fun i _ => formPair_nuclear_integrable S u (v i) _)]
    exact Finset.sum_comm
  have hP:repulsionPair u (H1Vector.finiteSum v)=∑ i,repulsionPair u (v i) := by
    unfold repulsionPair
    simp only [H1Vector.finiteSum,inner_sum,Finset.mul_sum]
    simp_rw [integral_finsetSum _ (fun i _ => formPair_repulsion_integrable u (v i) _)]
    exact Finset.sum_comm
  simp only [formPair,hT,hN,hP,Finset.sum_add_distrib,Finset.sum_sub_distrib]

lemma sector_minimizer_ambient_eigen (Z:ℕ) (hZ:1 ≤ Z) {n:ℕ}
    (u:H1Vector n) (ha:Antisymmetric u) (hm:mass u=1)
    (hmin:(form (atom Z hZ) u:EReal)=sectorFormBottom (atom Z hZ) n)
    (v:H1Vector n) :
    formPair (atom Z hZ) u v=form (atom Z hZ) u*massPair u v := by
  let sign:=fun p:Equiv.Perm (Fin n) => ((p.sign:ℤ):ℝ)
  let av:=H1Vector.finiteSum (fun p:Equiv.Perm (Fin n) => (v.permutation p).rsmul (sign p))
  have he:∀ s,av.value s=ᵐ[volume]v.fullAntisymmetrize.value s:= by
    intro s
    exact Eventually.of_forall fun x => by simp [av,fullAntisymmetrize_value,H1Vector.finiteSum,H1Vector.rsmul,sign,permutation_value]
  have hav:Antisymmetric av := by
    intro p s
    filter_upwards [he (s ∘ p) |>.comp_tendsto (permute_measurePreserving p).quasiMeasurePreserving.tendsto_ae,
      he s,fullAntisymmetrize_antisymmetric v p s] with x hx hy hz
    dsimp only [Function.comp_apply] at hx
    rw [hx,hz,←hy]
  have hp(p:Equiv.Perm (Fin n)):∀ s,(u.permutation p).value s=ᵐ[volume](u.rsmul (sign p)).value s := by
    intro s
    filter_upwards [ha p s] with x hx
    simpa only [permutation_value,H1Vector.rsmul,sign,Complex.ofReal_intCast] using hx
  have hform:formPair (atom Z hZ) u av=(Fintype.card (Equiv.Perm (Fin n)):ℝ)*formPair (atom Z hZ) u v := by
    rw [formPair_finiteSum]
    calc
      _ = ∑ _p:Equiv.Perm (Fin n),formPair (atom Z hZ) u v := by
        apply Finset.sum_congr rfl
        intro p _
        rw [formPair_rsmul_right,←formPair_rsmul_left]
        rw [←formPair_congr (atom Z hZ) (u.permutation p) (v.permutation p) _ _ (hp p) (fun _ => EventuallyEq.rfl)]
        exact formPair_permutation _ _ _ _
      _ = _ := by simp
  have hmass:massPair u av=(Fintype.card (Equiv.Perm (Fin n)):ℝ)*massPair u v := by
    rw [massPair_finiteSum]
    calc
      _ = ∑ _p:Equiv.Perm (Fin n),massPair u v := by
        apply Finset.sum_congr rfl
        intro p _
        rw [massPair_rsmul_right,←massPair_rsmul_left]
        rw [←massPair_congr (u.permutation p) (v.permutation p) _ _ (hp p) (fun _ => EventuallyEq.rfl)]
        exact massPair_permutation _ _ _
      _ = _ := by simp
  have H:=sector_minimizer_weak_eigen Z hZ u ha hm hmin av hav
  rw [hform,hmass] at H
  have hc:0<(Fintype.card (Equiv.Perm (Fin n)):ℝ):=by exact_mod_cast Fintype.card_pos
  nlinarith
end Coulomb
end

end
section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Classical ContDiff
noncomputable section
namespace Coulomb
end Coulomb
end

end

end OAI
