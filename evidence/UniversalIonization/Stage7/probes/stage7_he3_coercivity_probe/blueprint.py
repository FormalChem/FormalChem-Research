"""Typed dependency data for Recon-7A. Symbols below are planned definitions.
Only the signatures are elaborated by the optional stdin inspection.
"""
from graphlib import TopologicalSorter

SCOPE = """open W4Ionization
open OAI.CoulombAtom MeasureTheory Filter W4Ionization.RealHamiltonian
open W4Ionization.Unconditional W4Ionization.Unconditional.HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
namespace W4Ionization.Unconditional.ReconHe
abbrev Orb := Lp ℂ 2 (volume : Measure Space)
abbrev PairL := HeSpatial.L
abbrev TriL := Lp ℂ 2 (volume : Measure (Configuration 3))
abbrev OrbH := weakGraph spaceDirections
abbrev TriH := weakGraph (sectorDirections 3)
abbrev v1 (f : OrbH) : Orb := f.val none
abbrev v3 (u : TriH) : TriL := u.val none
abbrev e0 : Orb := he1sOrbital_mem.toLp he1sOrbital
def perp (f : Orb) := ⟪e0,f⟫_ℂ = 0
def gradSq (f : OrbH) : ℝ := ∑ i, ‖f.val (some i)‖ ^ 2
def wt (f : Orb) : Prop := MemLp (fun x => ‖x‖ • f x) 2 volume
def rSq (f : Orb) : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
def nuc1 (f : Orb) : ℝ := ∫ x, ‖f x‖ ^ 2 / ‖x‖
def h1 (f : OrbH) : ℝ := gradSq f / 2 - 2 * nuc1 (v1 f)
def W2 (f : PairL) : ℝ := ∫ X, ‖f X‖ ^ 2 / sep X
def distMom (j : ℕ) (f : PairL) : ℝ := ∫ X, sep X ^ j * ‖f X‖ ^ 2
def distPair (f g : PairL) : ℂ := ∫ X, (sep X : ℂ) * star (f X) * g X
def alt (u : TriH) : Prop := ∀ᵐ x, v3 u (x ∘ Equiv.swap 0 1) = -v3 u x
def Tφ (φ : Wave) := 1 + heProjectedOccupancy φ / 2
def m₀ (φ : Wave) := heOneElectronR2 φ - heCrossProjectedR2 φ
def Mθ (φ : Wave) := heOneElectronR2 φ + heCrossProjectedR2 φ / 2
def Good (φ : Wave) := IsHeGroundSpatialSinglet φ ∧ heProjectedOccupancy φ < 19/400 ∧
  heCrossProjectedR2 φ < 41/500 ∧ heOneElectronR2 φ < 13/10
def oddSq (f : Orb) := ∫ x, ‖(f x - f (-x))/2‖ ^ 2
def B2 (f : Orb) := rSq f + 2 * ‖f‖ ^ 2 + oddSq f / 10
def corr (f : Orb) := ∫ x, (W4Ionization.HeliumSharp.radialPotential ‖x‖ * ‖f x‖ ^ 2 +
  (1/(20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(f x - f (-x))/2‖ ^ 2)
"""

# owner, local type for checking, defining formula. All symbols become definitions,
# never structure fields requiring users of the headline theorem to supply estimates.
SYMBOLS = [
("Shell", "pN : ℕ → Orb →L[ℂ] Orb", "Projection onto scaledHydrogenOrbital 2 n a, a in HydrogenAngular.below n."),
("Shell", "pPair : ℕ → PairL →L[ℂ] PairL", "p1 ⊗ pn + pn ⊗ p1 at n=2,3, with p1=pN 1."),
("Shell", "shell : ℕ → PairL → Prop", "pPair n f = f."),
("Shell", "arr : Bool → PairL", "1s ⊗ π^(-1/2)(1-r)exp(-r) in either order."),
("One", "Q₀ : Orb →L[ℂ] Orb", "f - inner e0 f • e0."),
("One", "hPair : OrbH → OrbH → ℂ", "Polarization of h1, conjugate-linear first."),
("TriForm","q₃ : TriH → TriH → ℂ", "sum_i h_i + sum_{i<j} 1/dij - E 2 2, polarized with L² mass."),
("TriForm","q : TriH → ℝ", "Re q₃(u,u)."),
("TriProject","P₃ : Fin 3 → TriH →ₗ[ℂ] TriH", "1s projection at indicated coordinate (indices 0=x,1=y,2=z)."),
("TriProject","Q₃ : Fin 3 → TriH →ₗ[ℂ] TriH", "1-P₃ i."),
("TriProject","occ : ℕ → TriH → TriH", "Sum of products of P₃ and Q₃ with exactly n P flags."),
("Kernel","Rφ : Wave → Orb →L[ℂ] Orb", "Rφ f(z)=∫ conj(φ(x,z)) f(x) dx. Use zero off L² kernels."),
("Kernel","γ : Wave → Orb →L[ℂ] Orb", "Rφ† Rφ, also valid for a complex phase."),
("Create","addUp : H1 → OrbH → TriH", "(f(x)φ(y,z)-f(y)φ(x,z))/sqrt(2), negative of Liang (2.2)."),
("Create","createL : H1 → Orb →L[ℂ] TriL", "The L² version of addUp."),
("Create","takeCore : H1 → TriL →L[ℂ] Orb", "Adjoint of createL. On alternating states √2 ∫ conj(φ(y,z)) ψ(x,y,z) dy dz."),
("Create","remOrth : H1 → TriH → Prop", "alt η and Q₀(takeCore u (v3 η))=0."),
("Remove","pairW : Fin 3 → TriH → ℝ", "Repulsion of the pair left after deleting i."),
("Remove","pairH : Fin 3 → TriH → ℝ", "Unshifted two-electron energy excluding coordinate i, integrated over i."),
("Remove","reserve : TriH → ℝ", "Σ_i [pairW i (P₃ i η) + (2/3) pairW i (Q₃ i η)]."),
("Channels","Vcost : Wave → Orb → ℝ", "∫ (|f(x)φ(y,z)|²+|f(x)φ(y,z)-f(y)φ(x,z)|²/2)/dxy."),
("Channels","residual : Wave → Wave", "φ(x,z) - e0(z)∫ conj(e0(w))φ(x,w)dw = heQ1s φ z x for symmetric φ."),
("Channels","Dcost : Wave → Orb → ℝ", "First summand in Vcost. K=2Dcost-Vcost."),
("Channels","Cnorm : Wave → Orb → ℝ", "‖Rφ f‖² + ‖Q₀(Rφ f)‖²/2."),
("Channels","Ucost : ℕ → Wave → Orb → ℝ", "Sum for χ=(φ,residual φ/√2) of dxy^j times the two numerator squares in Vcost plus (10/9)^j Cnorm."),
("Channels","Cpair : Wave → Orb → Orb → ℂ", "Polarization of Cnorm, conjugate-linear first."),
("Channels","loss : Wave → Orb → Orb → ℝ", "Vcost φ f + Vcost (residual φ) f/2 -4Tφ Re⟨g,f⟩ +2 Re(Cpair φ g f) +Ucost 1 φ g -(10/9) Cnorm φ g."),
("Channels","dipC : Wave → Orb → ℝ", "Σ_j Cnorm φ (x_j v)."),
("Channels","centerTerm : Wave → Orb → ℝ", "Mθ-2 Re ∫ r² conj(v(x)) (C†C v)(x) dx + (10/9)² Cnorm φ v. Unit v only."),
("Parity","rootB : Orb → Orb", "Even/odd multipliers √(r²+2), √(r²+21/10) on wt, zero off domain."),
("Parity","invB : Orb → Orb", "Reciprocals of the rootB multipliers on all L²."),
("Parity","splitB : ℝ → Orb → Orb", "s²/(s²+b²) on each parity, b the corresponding rootB multiplier."),
("Parity","interp : ℝ → Wave → Orb → ℝ", "Same three output channels as Ucost, replacing d^j by d²/(d²+s²), c^j by c²/(c²+s²)."),
("Parity","interpIn : ℝ → Orb → ℝ", "Sum of even/odd b²/(b²+s²) weighted masses."),
("Rotation","density : Wave → Space → ℝ", "∫ z, ‖φ(x,z)‖²."),
("Exchange","coulEx : (Space → ℂ) → ℝ", "Re ∫∫ conj(h(x))h(y)/dxy."),
("Riesz","riesz : Space → Space → ℝ", "∫ z, ‖x-z‖⁻² ‖y-z‖⁻²."),
("ShellMoments","rOrb : ℕ → ℕ → ℝ", "∫ r>0, r² * 2 * (hydrogenRadial n l (2*r))² dr."),
("Spin","ordered : Spins 3 → TriH → TriH", "Permute a like-spin pair to slots x,y. Choose identity in the fully polarized cases.")
]

# WP id, module suffix, imports, planned LOC, target name, exact type, proof dependency.
ROWS = []
def wp(i, name, deps, loc, theorem, signature, method):
    ROWS.append((i,name,deps.split(),loc,theorem,signature,method))


wp(1,"One","RealHeGroundSymmetry RealHeGroundMoments RealHeAngularWeight RealMollifier",510,"orb_smooth_dense",
   "∀ f : OrbH, ∃ u : ℕ → OrbH, Tendsto u atTop (𝓝 f) ∧ ∀ n, ∃ g : Space → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (v1 (u n) : Space → ℂ) =ᵐ[volume] g",
   "Transfer to a single spin component at N=1, truncate and mollify. Use weakGraphValue_injective.")
wp(1,"OneGap","One RealHydrogenGap",510,"orb_gap",
   "∀ f : OrbH, -(1/2 : ℝ) * ‖v1 f‖^2 ≤ h1 f + 3/2 * ‖⟪e0,v1 f⟫_ℂ‖^2",
   "HeBare.one_gap and strongL2_coulomb. Use linear_hardy_bound also for zero-gradient rigidity.")
wp(1,"OneGround","OneGap RealHamiltonian.Hydrogenic",430,"orb_1s_weak",
   "∃ u : OrbH, v1 u = e0 ∧ ∀ f : OrbH, hPair u f = -2 * ⟪e0,v1 f⟫_ℂ",
   "real_hydrogenic_trial at Z=2 and real_he_plus_energy. Polarize the minimizer via f+t u and f+i t u.")
wp(1,"Contract","One RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.TensorLp",625,"contract_weak",
   "∀ (u : H1) (f : Orb), ∃ g : OrbH, ∀ᵐ y, v1 g y = ∫ x, star (f x) * val u ![x,y]",
   "IsWeakDerivative.pullback, slice_left, tensor_left/right, fiberContract_memLp and Fubini. Prove derivative by pairing the free coordinate against a smooth test. Generalize to any deleted block.")
wp(2,"Shell","One RealHydrogenGap",590,"shell_projection",
   "∀ (n : ℕ), 2 ≤ n → n ≤ 3 → ∀ f : PairL, shell n (pPair n f) ∧ ⟪pPair n f,f⟫_ℂ = (‖pPair n f‖^2 : ℂ)",
   "Use hydrogenL2_orthonormal. Prove p1=e0 projection by degree-zero solid_spec and mass, independently of the private HeBare.ground_phase.")
wp(2,"ShellSlice","Shell OneGap Contract",600,"one_shell_bound",
   "∀ f : OrbH, -(1/8 : ℝ)*‖v1 f‖^2 - 15/8*‖pN 1 (v1 f)‖^2 - 3/8*‖pN 2 (v1 f)‖^2 - 7/72*‖pN 3 (v1 f)‖^2 ≤ h1 f",
   "hydrogen_projected_gap_scaled with lam=2, M=3. Pass to H¹ using the bounded finite projections.")
wp(2,"ShellSum","ShellSlice",655,"two_shell_bound",
   "∀ u : H1, -(17/8 : ℝ)*‖val u‖^2 - 15/8*‖⟪he1sPairValue,val u⟫_ℂ‖^2 - 3/8*‖pPair 2 (val u)‖^2 - 7/72*‖pPair 3 (val u)‖^2 ≤ energyOf u - W2 (val u)",
   "Integrate in each coordinate. Use commuting orthogonal projections p1,p2,p3,rest on each side. Lower the doubly excited sector from -1 to -17/8.")
wp(3,"ShellMoments","Shell RealRadialIntegrals",570,"radial_second",
   "∀ n l : ℕ, 1 ≤ n → n ≤ 3 → l < n → rOrb n l = (n : ℝ)^2 * (5*(n:ℝ)^2+1-3*l*((l:ℝ)+1))/8",
   "Expand HydrogenRadial.poly at n≤3. Use radial_moment on raw density, divide by the computed positive norm.")
wp(3,"ShellAngular","ShellMoments",610,"shell_moment",
   "∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ u : Orb, pN n u = u → rSq u ≤ rOrb n 0 * ‖u‖^2",
   "Use HydrogenAngular.orbital_pair and angular orthogonality under a radial weight. Keep the sharper non-s moment as an auxiliary lemma.")
wp(3,"ShellDistanceSq","ShellAngular",675,"pair_distance_squared",
   "∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ u : PairL, shell n u → distMom 2 u ≤ (if n = 2 then 45/4 else 105/2) * ‖u‖^2",
   "Write e⊗a+b⊗e. The cross coupling is at most 2‖x e‖²=3/2 on non-s mass, zero on s by inversion. Keep the 39/4 bound for the 2p pair.")
wp(3,"DistanceIntegral","RealRadialIntegrals RealHylleraasCoordinates",590,"radial_distance",
   "∀ (i j : ℕ) (a b : ℝ), 0 < a → 0 < b → (∫ p : Space × Space, radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖) = (4*Real.pi)^2 * ∫ r in Set.Ioi (0:ℝ), ∫ t in Set.Ioi (0:ℝ), radialPrimitive (i+2) a r * radialPrimitive (j+2) b t * (max r t + (min r t)^2 / (3*max r t))",
   "Hylleraas.integral_radii. Integrate u² over |r-t|<u<r+t. Split r>t and r<t for integral_triangular at rational rates.")
wp(3,"DistanceEntries","Shell DistanceIntegral",490,"distance_entries",
   "distMom 1 (arr true) = 1007/324 ∧ distPair (arr true) (arr false) = -(448/19683 : ℂ)",
   "Use 1s and 2s densities and products. Both entries come from the same triangular formula, without distributional integration by parts.")
wp(3,"ShellDistance","DistanceEntries ShellDistanceSq",595,"shell_distance",
   "∀ u : PairL, shell 2 u → distMom 1 u ≤ 47/15 * ‖u‖^2",
   "Simultaneous inversion separates s and p. 2s up to phase follows from solid_spec and scaledHydrogenOrbital_mass. Apply Cauchy to p with 39/4 < (47/15)².")
wp(4,"ShellSchur","ShellDistance HeliumSharp.He2CoreData",525,"shell_schur",
   "∀ u v : PairL, shell 2 u → shell 3 v → distMom 1 (u+v) ≤ 16/5 * ‖u‖^2 + 144/5 * ‖v‖^2",
   "For unit u set t=⟨u,d u⟩. Subtract t u before pairing d u with v. Use block_schur_uniform and handle zero vectors separately.")
wp(4,"InnerProjection","ShellSchur",470,"inner_projection",
   "∀ u : H1, 5/16 * ‖pPair 2 (val u)‖^2 + 5/144 * ‖pPair 3 (val u)‖^2 ≤ W2 (val u)",
   "Use 2Re⟨g,u⟩-⟨g,dg⟩ with g=(5/16)pPair2 u+(5/144)pPair3 u. Pair collisions have measure zero.")
wp(4,"Separator","InnerProjection ShellSum",460,"real_he_sharp_separator",
   "∀ G : fermionGraph 2, -(35/16 : ℝ) * ‖fermionGraphValue 2 G‖^2 - 29/16 * ‖⟪he1s2SingletValue,fermionGraphValue 2 G⟫_ℂ‖^2 ≤ formEnergy 2 (graphFormVector G)",
   "Retain the remainder masses in two_shell_bound. Use hePairCoeff_mass, graph_form and L² orthogonality to sum the four spin slots.")
wp(4,"Excited","Separator RealHeTempleMain",300,"real_he_excited_lower",
   "∀ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖^2 = 1 → WeakEigen 2 (E 2 2) Φ → HeComplementFloor Φ (-(35/16 : ℝ))",
   "Use he_ground_overlap_ne and he_weak_split with the coefficient canceling the 1s² overlap. This is a floor, not equality at the first excitation.")
wp(4,"SpatialGap","Excited RealHeGroundMoments",230,"real_he_spatial_gap",
   "∀ φ : Wave, IsHeGroundSpatialSinglet φ → Gap φ (-(35/16 : ℝ) - E 2 2) ∧ (5/7 : ℝ) ≤ -(35/16 : ℝ) - E 2 2",
   "lift_inner, lift_mass, lift_energy, rep_inner, real_he_22_upper. No exchange restriction on the spatial test.")
wp(5,"TriForm","One RealEigenstate",530,"tri_permute",
   "∀ (u : TriH) (π : Equiv.Perm (Fin 3)), ∃ v : TriH, (∀ᵐ x, v3 v x = v3 u (x ∘ π)) ∧ q v = q u ∧ ‖v3 v‖ = ‖v3 u‖",
   "weakGraphChange and measure-preserving reindexing of gradients and of the three pairs.")
wp(5,"Spin","TriForm",540,"spin_components",
   "∀ F : fermionGraph 3, (∀ s, alt (ordered s (F.val s))) ∧ (∑ s, q (ordered s (F.val s))) = formEnergy 2 (graphFormVector F) - E 2 2 * ‖fermionGraphValue 3 F‖^2 ∧ (∑ s, ‖v3 (ordered s (F.val s))‖^2) = ‖fermionGraphValue 3 F‖^2",
   "sectorGraphPermutation_fixed and pigeonhole on Spins 3. Sum all eight components once. No binomial factor in this convention.")
wp(5,"TriProject","TriForm Contract OneGround",650,"tri_project",
   "∀ (i : Fin 3) (u : TriH), P₃ i (P₃ i u) = P₃ i u ∧ u = P₃ i u + Q₃ i u ∧ ⟪v3 (P₃ i u),v3 (Q₃ i u)⟫_ℂ = 0",
   "H¹ preservation via block contraction and tensor reconstruction. Prove distinct-coordinate commutation and exchange covariance.")
wp(5,"TriSectors","TriProject",530,"sector_mass",
   "∀ u : TriH, alt u → occ 3 u = 0 ∧ ‖v3 u‖^2 = ∑ n : Fin 3, ‖v3 (occ n.val u)‖^2 ∧ ‖v3 (occ 2 u)‖^2 = 2 * ‖v3 (P₃ 1 (P₃ 2 u))‖^2",
   "Px Py=0 on the alternating space. Pair up the reflected flags.")
wp(6,"Kernel","Contract OneGap RealHeGroundMoments",580,"kernel_smoothing",
   "∀ φ : Wave, IsHeGroundSpatialSinglet φ → ∀ f : Orb, (∃ g : OrbH, v1 g = Rφ φ f) ∧ (∃ h : OrbH, v1 h = γ φ f)",
   "Use contraction with a conjugated kernel, then its adjoint. Treat φ as a.e. representative throughout.")
wp(6,"KernelBound","Kernel",470,"kernel_on_complement",
   "∀ φ : Wave, Good φ → ∀ f : Orb, perp f → ‖Rφ φ f‖^2 ≤ heProjectedOccupancy φ * ‖f‖^2 ∧ ‖Q₀ (γ φ f)‖ ≤ 19/400 * ‖f‖",
   "fiberContract_norm_sq_le on Q_x φ. Use γ=R†R and polarized Cauchy on e0⊥.")
wp(6,"Create","Kernel TriForm",630,"create_gram",
   "∀ (φ : Wave) (u : H1), IsHeGroundSpatialSinglet φ → Represents u φ → ∀ f : Orb, takeCore u (createL u f) = f - γ φ f",
   "Use IsWeakDerivative.tensor_left/right and configurationJoin. Also prove alt (addUp u f) and v3 (addUp u f)=createL u (v1 f).")
wp(6,"Decompose","Create KernelBound OneGround",605,"tri_decompose",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ ψ : TriH, alt ψ → ∃! f : OrbH, perp (v1 f) ∧ remOrth u (ψ - addUp u f)",
   "Solve f=Q₀ takeCore ψ+Q₀γQ₀ f in L². Contraction constant 19/400. Obtain H¹ by the equation and the kernel smoothing lemma.")
wp(6,"Pauli","TriSectors Create",630,"annihilation_bound",
   "∀ (η : TriH) (g : Orb), alt η → 2 * (∫ Y : Configuration 2, ‖∫ x, star (g x) * v3 η ![x,Y 0,Y 1]‖^2) ≤ ‖g‖^2 * ‖v3 η‖^2",
   "For any normalized g the two coordinate rank-one projections have orthogonal images on η because P_x(g)P_y(g)η=0. Include g=0.")
wp(6,"Overlap","Pauli KernelBound",575,"eta_overlap",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ η : TriH, remOrth u η → ‖v3 (occ 2 η)‖^2 ≤ 19/200 * ‖v3 η‖^2",
   "1-|⟨e⊗e,φ⟩|²≤2t via commuting projections. Test the double contraction against g⊥e, subtract φ from e⊗e by orthogonal projection and apply annihilation_bound.")
wp(7,"Remove","TriProject RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.Slices",590,"remove_energy",
   "∀ η : TriH, (∑ i, pairW i η) = (∑ i, (pairW i (P₃ i η) + pairW i (Q₃ i η)))",
   "Each remaining potential commutes with projection in the deleted variable. Prove the same split for the remaining kinetic and nuclear forms.")
wp(7,"RemoveGap","Remove Create SpatialGap",675,"remove_gap",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ η : TriH, remOrth u η → ∀ i, -(35/16 : ℝ) * ‖v3 (Q₃ i η)‖^2 ≤ pairH i (Q₃ i η)",
   "Slice Q_iη. For x,y use Q takeCore η=0 and swapping. For z use alternation versus symmetric φ. Apply Gap before integrating; no sum over Fock bases.")
wp(7,"FreeSectors","Remove TriSectors OneGap",670,"free_sectors",
   "∀ η : TriH, alt η → -(3/2 : ℝ) * ‖v3 η‖^2 - 3/2 * (∑ i, ‖v3 (P₃ i η)‖^2) ≤ q η + E 2 2 * ‖v3 η‖^2 - ∑ i, pairW i η",
   "Prove the free form is diagonal in the eight flags using orb_1s_weak. Use orb_gap on each Q slot, including each occ n separately.")
wp(7,"SectorIdentity","FreeSectors",560,"remove_identity",
   "∀ η : TriH, alt η → q η + E 2 2 * ‖v3 η‖^2 - reserve η - (∑ i, pairH i (Q₃ i η))/3 = ∑ n : Fin 3, ((1 + (n.val:ℝ))/3 * (q (occ n.val η) + E 2 2 * ‖v3 (occ n.val η)‖^2 - ∑ i, pairW i (occ n.val η)) + 2*(n.val:ℝ)/3 * ‖v3 (occ n.val η)‖^2)",
   "Expand pairH first. The pairW terms cancel. On flag n the Q-deleted free sum is (2-n)Hfree - 2n times mass in the scalar term.")
wp(7,"Eta","Overlap RemoveGap SectorIdentity",435,"eta_reserve",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ η : TriH, remOrth u η → reserve η + (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ q η",
   "Use the three sector coefficients, dropping the positive 5/48 sector-zero gain. Bound the negative -53/48 correction by double occupancy.")
wp(8,"Channels","Kernel TriForm",625,"channel_norm",
   "∀ φ : Wave, Good φ → ∀ g : Orb, Ucost 0 φ g = 2 * Tφ φ * ‖g‖^2",
   "Direct product, wedge and contraction for χ=(φ,Q_z φ/√2). Prove integrability at powers 0,1,2 for wt g and at -1 on OrbH.")
wp(8,"Cross","Create OneGround Channels",620,"tri_cross",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ (η : TriH) (f : OrbH), remOrth u η → perp (v1 f) → q₃ η (addUp u f) = (Real.sqrt 2 : ℂ) * ∫ X : Configuration 3, star (v3 η X) * ((1 / ‖X 0-X 1‖ + 1 / ‖X 0-X 2‖ : ℝ) : ℂ) * v1 f (X 0) * φ (X 1) (X 2)",
   "Ground.weak_right in y,z and orb_1s_weak for h(takeCore η,f). No h f in L² required.")
wp(8,"ExchangeForm","Create Channels",625,"exchange_form",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ f r : OrbH, v1 r = Rφ φ (v1 f) → q (addUp u f) = h1 f + Vcost φ (v1 f) + h1 r - E 2 2 * ‖v1 r‖^2",
   "For U=f(x)φ(y,z) subtract Re q₃(U∘swap,U) from q(U). Use the core weak equation on f(x) conj(r(z)) to eliminate the kinetic exchange and xz cross term.")
wp(8,"RemoveCross","Cross Remove",655,"remove_cross",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ (η : TriH) (f : OrbH) (g : Orb), remOrth u η → perp (v1 f) → perp g → wt g → -loss φ (v1 f) g ≤ reserve η + 2 * (q₃ η (addUp u f)).re",
   "Delete y with √2 η and direct product f(x)φ(y,z), delete z with η and wedge addUp. Subtract the corresponding g channels. Each unweighted pairing vanishes. Complete P/Q squares with costs 1 and 3/2.")
wp(8,"ContractCost","Channels OneGap RealHeTempleMain",375,"contract_cost",
   "∀ φ : Wave, Good φ → ∀ (f : OrbH) (r : OrbH) (g : Orb), v1 r = Rφ φ (v1 f) → 2 * (Cpair φ g (v1 f)).re ≤ h1 r - E 2 2 * ‖v1 r‖^2 + 10/9 * Cnorm φ g",
   "h-E ≥ (9/10)(P+3Q/2) by orb_gap. Use the scalar Young inequality in the augmented channel.")
wp(8,"Square","RemoveCross ExchangeForm ContractCost Eta",440,"tri_square",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ (η : TriH) (f : OrbH) (g : Orb), remOrth u η → perp (v1 f) → perp g → wt g → h1 f - Vcost (residual φ) (v1 f)/2 + 4*Tφ φ * (⟪g,v1 f⟫_ℂ).re - Ucost 1 φ g + (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ q (addUp u f + η)",
   "Cancel Vcost φ and Cpair. No inverse, minimizer or independent choices of g are needed.")
wp(9,"Rotation","Kernel",650,"ground_rotation",
   "∀ φ : Wave, IsHeGroundSpatialSinglet φ → ∀ O : Space ≃ₗᵢ[ℝ] Space, ∀ᵐ p : Space × Space, φ (O p.1) (O p.2) = φ p.1 p.2",
   "Pull back by O×O, use linear combinations of weak directional derivatives and orthonormality. Ground.of_energy and Ground.phase give a phase, fixed by Ground.overlap_ne. Inversion alone is insufficient.")
wp(9,"Newton","Rotation Channels RealHPSSphere",590,"residual_direct",
   "∀ φ : Wave, Good φ → ∀ f : OrbH, Dcost (residual φ) (v1 f) ≤ heProjectedOccupancy φ * nuc1 (v1 f)",
   "The residual density is invariant a.e. under each O. Its Coulomb potential is radial by change of variables. Average the field point over hpsSphere 0 r and use hpsSphere_newton with Tonelli.")
wp(9,"Riesz","RealRadialIntegrals",510,"riesz_kernel",
   "∃ c : ℝ, 0 < c ∧ ∀ x y : Space, x ≠ y → Integrable (fun z => (‖x-z‖^2 * ‖y-z‖^2)⁻¹) ∧ riesz x y = c / ‖x-y‖",
   "Normalize x-y to a unit vector by translation, rotation and scaling. On radius ≤2 bound by 4(r⁻²+s⁻²), outside by 4r⁻⁴. Positive on an annulus.")
wp(9,"Exchange","Riesz",485,"coulomb_exchange_nonneg",
   "∀ h : Space → ℂ, Measurable h → Integrable (fun p : Space × Space => ‖h p.1‖ * ‖h p.2‖ / ‖p.1-p.2‖) → 0 ≤ coulEx h",
   "Insert riesz_kernel. Tonelli on the absolute integral bounds the triple product, then integrate the squared norm of the convolution. Null diagonal.")
wp(9,"Residual","Newton Exchange",415,"residual_coulomb",
   "∀ φ : Wave, Good φ → ∀ f : OrbH, Vcost (residual φ) (v1 f) ≤ 2 * heProjectedOccupancy φ * nuc1 (v1 f)",
   "At a fixed z apply coulomb_exchange_nonneg to conj(f) χ_z with measurable representatives. Absolute integrability by twice the direct term and AM-GM.")
wp(10,"Variance","SpatialGap RealHeProjectedMoments",380,"centered_variance",
   "∀ φ : Wave, Good φ → (∫ p : Space × Space, (‖p.1‖^2 - 3/4)^2 * ‖φ p.1 p.2‖^2) ≤ 1577/400",
   "Use variance_bound with the spatial gap. The polynomial 2m/(5/7)+(m-3/4)² is increasing for m≥0.")
wp(10,"Isotropy","Rotation Channels",620,"channel_dipole",
   "∀ φ : Wave, Good φ → ∀ v : Orb, wt v → dipC φ v ≤ (m₀ φ/3) * oddSq v + (3/2) * heCrossProjectedR2 φ * ‖v‖^2",
   "Rewrite the channels as P_z φ and √(3/2) Q_z φ. Sign flips and permutations make the three x_j Rφ e0 orthogonal of squared norm m₀/3. Use Bessel on odd v and Cauchy on the rest.")
wp(10,"Reflection","Channels KernelBound",655,"center_reflection",
   "∀ φ : Wave, Good φ → ∀ v : Orb, perp v → wt v → ‖v‖^2 = 1 → centerTerm φ v ≤ 3/4*Tφ φ + Real.sqrt (3/2*heProjectedOccupancy φ) * (Real.sqrt (27/32) + Real.sqrt (3/2*(heOneElectronR4 φ - 3/2*heOneElectronR2 φ + 9/16)))",
   "With H=r²-3/4, J=I-2vv†, use Re⟨Hχ,Jχ⟩. Split the second slot into P_xχ and J Q_xχ. Use ‖⟨e,χ⟩_x‖≤1, ‖⟨He,χ⟩_x‖≤√(27/32)√(3t/2), ‖Q_xχ‖²≤3t/2. Drop (c²-3/2)‖Cv‖².")
wp(10,"ChannelSquare","Channels",645,"distance_expansion",
   "∀ φ : Wave, Good φ → ∀ v : Orb, wt v → ‖v‖^2 = 1 → Ucost 2 φ v = 2*Tφ φ*rSq v + Mθ φ + centerTerm φ v + 2*dipC φ v",
   "Expand d² in direct and wedge squares. Density even by IsHeGroundSpatialSinglet.even. Interpret ⟨r²v,Γv⟩ as ⟨rv,rΓv⟩. Only wt v is available.")
wp(10,"ChannelEstimate","ChannelSquare Reflection Isotropy Variance",435,"channel_estimate",
   "∀ φ : Wave, Good φ → ∀ v : Orb, wt v → perp v → Ucost 2 φ v ≤ 2*Tφ φ*(rSq v + 5/3*‖v‖^2) + 2/3*m₀ φ*oddSq v",
   "Normalize away from zero. Mθ+3m+=m+7m+/2. Bound the four roots by 49/40,15/16,5/2,11/50 and discard the negative trace term.")
wp(11,"Parity","Channels RealHeAngularWeight",480,"parity_multipliers",
   "∀ f : Orb, wt (invB f) ∧ rootB (invB f) = f ∧ (⟪invB f,f⟫_ℂ).re = (⟪invB f,rootB (invB f)⟫_ℂ).re",
   "Split into even and odd parts and use radial multipliers. Show parity components orthogonal with every integrable even weight.")
wp(11,"Compression","ChannelEstimate Parity",515,"channel_compression",
   "∀ φ : Wave, Good φ → ∀ w : Orb, wt w → wt (Q₀ w) ∧ Ucost 2 φ (Q₀ w) ≤ 2*Tφ φ * B2 w",
   "Write w=ae+v_even+v_odd. Absorb the radial cross using 1/3 of even Q mass, leaving 2+3/4-3*(27/32)=7/32. Odd cost is 5/3+13/30=21/10.")
wp(11,"InterpOutput","Parity",530,"interpolation_output",
   "∀ φ : Wave, Good φ → ∀ u v : Orb, wt u → wt v → ∀ s : ℝ, 0 < s → interp s φ (u+v) ≤ Ucost 2 φ u / s^2 + Ucost 0 φ v",
   "At each output coordinate multiply by s²(d²+s²); the difference is |d²u-s²v|². Apply to all linear channels including d=c.")
wp(11,"InterpInput","Parity",415,"interpolation_input",
   "∀ (w : Orb), wt w → ∀ s : ℝ, 0 < s → wt (splitB s w) ∧ wt (w - splitB s w) ∧ B2 (splitB s w) / s^2 + ‖w - splitB s w‖^2 = interpIn s w",
   "Use the exact input split s²/(s²+b²) in each parity. Apply Q only after splitting.")
wp(11,"InterpIntegral","Parity",595,"interpolation_integrals",
   "∀ φ : Wave, Good φ → ∀ w : Orb, wt w → (∫ s in Set.Ioi (0:ℝ), interp s φ w) = Real.pi/2 * Ucost 1 φ w ∧ (∫ s in Set.Ioi (0:ℝ), interpIn s w) = Real.pi/2 * (⟪w,rootB w⟫_ℂ).re",
   "integral_Ioi_inv_one_add_sq at zero and dilation, including d=0. Prove joint measurability and finiteness via Tonelli on nonnegative channels.")
wp(11,"Interpolation","Compression InterpOutput InterpInput InterpIntegral",345,"channel_interpolation",
   "∀ φ : Wave, Good φ → ∀ w : Orb, wt w → Ucost 1 φ (Q₀ w) ≤ 2*Tφ φ * (⟪w,rootB w⟫_ℂ).re",
   "Apply interpolation_output to Q splitB and Q(w-splitB). Use compression on the first and channel_norm plus Q contraction on the second. Integrate over s>0.")
wp(11,"Tangent","Parity",370,"invB_tangent",
   "∀ f : OrbH, nuc1 (v1 f) - corr (v1 f) ≤ (⟪invB (v1 f),v1 f⟫_ℂ).re",
   "The odd tangent uses shift 1/10 and coefficient 1/20. Verify by the factor (d-r)²(d+2r) after clearing positive denominators.")
wp(12,"AngularDensity","OneGap RealHeAngularWeight",630,"angular_h1",
   "∀ f : OrbH, perp (v1 f) → corr (v1 f) ≤ 6/25 * gradSq f",
   "Subtract a fixed smooth compact bump times the orbital overlap divided by its nonzero bump overlap. Do not project smooth approximants by subtracting the cusp e0. Pass real_he3_angular_weight_coercivity to the limit by Hardy and bounded multipliers.")
wp(12,"Reduction","Square Residual Interpolation Tangent",360,"tri_reduction",
   "∀ (φ : Wave) (u : H1), Good φ → Represents u φ → ∀ (η : TriH) (f : OrbH), remOrth u η → perp (v1 f) → gradSq f/2 - 2*Tφ φ*corr (v1 f) + (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ q (addUp u f + η)",
   "Take w=invB f, g=Q₀w. Since f⊥e, the linear gain is 4T Re⟨w,f⟩. Pay at most 2T Re⟨w,f⟩ and combine the nuclear and residual direct terms exactly.")
wp(12,"Coercivity","Reduction AngularDensity Decompose",355,"real_he3_scalar_coercivity",
   "∀ ψ : TriH, alt ψ → ∃ (u : H1) (f : OrbH) (η : TriH), Ground u ∧ perp (v1 f) ∧ remOrth u η ∧ ψ = addUp u f + η ∧ 43/5000 * gradSq f + 7161428250691/1000000000000000 * ‖v3 η‖^2 ≤ q ψ",
   "Use a single witness from real_he_projected_moments. Bound T by 819/800 and E by real_he_22_upper.")
wp(12,"Strict","Coercivity Spin",330,"real_he3_strict_form",
   "∀ F : fermionGraph 3, fermionGraphValue 3 F ≠ 0 → E 2 2 * ‖fermionGraphValue 3 F‖^2 < formEnergy 2 (graphFormVector F)",
   "Each ordered component has nonnegative shifted energy. Equality implies η=0, gradSq f=0 and f=0 by linear_hardy_bound, so all eight vanish.")
wp(13,"Exclusion","Strict RealEigenstate",135,"real_he3_not_hasEigenLeThreshold",
   "¬ HasEigenLeThreshold 2 3",
   "normalized_threshold_eigenstate; apply WeakEigen to F, coulombFormOperator_inner, inner_self_eq_norm_sq_to_K. Equality at threshold is included.")
wp(13,"Bound","Exclusion RealHe4Main",75,"real_he_ionization_bound_le_two",
   "∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N-1) ∧ ¬ HasEigenLeThreshold 2 N",
   "At three use energy_eq_threshold_of_not_hasEigen. For N≥4 invoke real_he_ionization_bound_le_three.")
wp(13,"Main","Bound RealHamiltonian.HeliumBridge RealHeTempleMain",65,"real_he_exact_Nc_eq_two",
   "E 2 2 < E 2 1 ∧ ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N-1) ∧ ¬ HasEigenLeThreshold 2 N",
   "real_he_plus_energy and real_he_22_upper, or real_helium_neutral_binds. Same conjunction as helium_exact_Nc_eq_two.")


def blueprint(lean):
    names={row[1] for row in ROWS}
    def full(s):
        if s in names:
            return "W4Ionization.Unconditional.RealHe7"+s
        base=s if "." in s else "Unconditional."+s
        if not lean.joinpath(*base.split(".")).with_suffix(".lean").is_file():
            raise FileNotFoundError(base)
        return "W4Ionization."+base
    modules=[]
    graph={}
    for i,name,deps,loc,theorem,signature,method in ROWS:
        graph[name]=[s for s in deps if s in names]
        estimates=(30,1.2,6.5) if loc<300 else (65,2.3,8.5) if loc<540 else (105,3.5,10.5)
        modules.append(dict(wp=f"WP-7A{i}",module=full(name),imports=[full(s) for s in deps],
            target="theorem "+theorem+" : "+signature,method=method,
            planned_definitions=[dict(type=t,formula=f) for owner,t,f in SYMBOLS if owner==name],
            estimate=dict(loc=loc,wall_s=estimates[0],rss_anon_gib=estimates[1],vm_hwm_gib=estimates[2])))
    assert len(names)==len(ROWS) and {o for o,_,_ in SYMBOLS}<=names
    order=list(TopologicalSorter(graph).static_order())
    return dict(namespace="W4Ionization.Unconditional",helper_namespace="W4Ionization.Unconditional.ReconHe",
        bridge=BRIDGE, scope=SCOPE, planned_loc=sum(row[3] for row in ROWS), topological_order=list(map(full,order)),
        budget_status="Planning allocations, no timing or memory measurement of future proof bodies.",
        modules=modules)

# The identities here specify which quadratic forms must be proved equal.
# A Greek letter standing for a normalized core always uses the same witness.
BRIDGE = {
    "baseline": {
        "stage5_he3_verify_probe": "Scalar and radial certificates only. The positivity of the restricted remainder, mixed term, and inverse domination were unresolved.",
        "he3_complete_proof": "core_exterior.py compressed distance and full_space.py scalar replay have continuum premises. The ball estimates and source-only sector entries are unnecessary here.",
        "remaining_scope": "Use a direct form on all alternating spatial H¹ triples, bypassing the conditional weighted-removal interface. This route does not establish an independent hmargin.",
        "weighted_removal": "cutState uses truncationMultiplier k. weightMultiplier is truncationMultiplier (2*k+2) times β+Σr_i². The screen cancels by screened_rearrangement.",
        "reused_weight": "V(r)=1/r-1/√(r²+2), odd term |Podd f|²/(20(r²+2)^(3/2)); W_b(r)=24b(3r²+7br+3b²)/(r(4r²+5br+4b²)²) occurs in the one-dimensional comparison only.",
    },
    "A": [
        "d=|x-y|. Let S_n project onto both orders of 1s⊗shell(n) and S_11 onto 1s². Orthogonal complement of their sum costs ≥-17/8.",
        "For ‖u‖=1 in S₂ set t=⟨u,du⟩. Then |⟨v,du⟩|² ≤ ‖v‖² ‖(d-t)u‖² ≤ (45/4-t²)‖v‖² for v in S₃. Use t≤47/15 and the scalar Schur bound.",
        "For g=(5/16)S₂F+(5/144)S₃F, integrate |F-dg|²/d ≥0. No inverse matrix or exact repulsion matrix elements are needed.",
        "H₂ ≥ -35/16 - (29/16) S_11. On the fermion spin space S_11 is the rank-one singlet. Add cΦ to a ground-orthogonal test G with c=-⟨1s²,G⟩/⟨1s²,Φ⟩. Use he_weak_split and E<μ.",
    ],
    "B": [
        "x,y are like spins, z the third coordinate. One ordered mixed-spin representative would require √3 normalization. Summing the eight ordered components directly requires none. The all-like-spin subspace embeds as fully alternating functions.",
        "Let e=e0, P=e e†, Q=I-P, R f(z)=∫conj(φ(x,z)) f(x)dx, A f=(f(x)φ(y,z)−f(y)φ(x,z))/√2, t=‖Q_zφ‖². A†A=I−R†R and ‖Q R†R Q‖≤t. Solve f=Q A†ψ+Q R†R Q f. Then η=ψ−Af obeys Q A†η=0, which allows A†η parallel to e.",
        "For g⊥e, B_g=√2∫conj(g(x))η(x,y,z)dx is orthogonal to φ and ‖B_g‖≤‖g‖ ‖η‖. Dη=√2∫conj(e(y)e(z))η(x,y,z)dy dz is orthogonal to e. Duality gives ‖Dη‖²≤(1−|⟨ee,φ⟩|²)‖η‖²≤2t‖η‖².",
        "Q_iη has core slices orthogonal to φ. For i=x,y use the remainder equation and exchange of x,y. For i=z use antisymmetry in x,y. The latter is a triplet spatial sector. For i=x,y an arbitrary mixed core can contain both sectors.",
        "Let h_i be the hydrogenic form, F=Σ h_i, W_i the repulsion of the pair left after deleting i, H_i=F−h_i+W_i, Rsv=Σ_i (W_i[P_iη]+(2/3)W_i[Q_iη]). Decompose η into P count n with sector masses b_n and free forms F_n. Then q[η]+E‖η‖²−Rsv=Σ_n((1+n)F_n/3+2n b_n/3)+Σ_i H_i[Q_iη]/3.",
        "F_n≥(-3/2−3n/2)b_n. Σ_i H_i[Q_iη]≥μ Σ_n(3−n)b_n. b₂=‖Dη‖² and b₃=0. Hence q[η]≥Rsv+(−9269/3200−E)‖η‖².",
        "Write Lχ(f)=f(x)χ(y,z), Jχ(f)=(Lχ(f)−Lχ(f)∘swap_xy)/√2, d=dxy, Vχ(f)=∫(|Lχ(f)|²+|Jχ(f)|²)/d. Then q[Af]=h[f]+Vφ(f)+(h−E)[Rf]. In the exchange integral use the two-electron equation tested against f(x)conj(Rf(z)).",
        "q(η,Af)=√2⟨η,(1/dxy+1/dxz)Lφ(f)⟩. In the dxz term delete y with √2 η and Lφ(f); in the dxy term delete z with η and Jφ(f). Subtract Lφ(g), Jφ(g) respectively without the inverse distance. Both pairings vanish for g⊥e. Commute P,Q past the surviving pair weight and complete the two squares separately.",
        "Let χ=(φ,Q_zφ/√2), C f=(Rf,Q Rf/√2), U f=(Lχ(f),Jχ(f),C f), D=diag(d,d,10/9), T=1+t/2, A_j(v)=⟨Uv,D^jUv⟩. Then A₀(v)=2T‖v‖². The square loss is Vφ(f)+V_{Q_zφ}(f)/2−4T Re⟨g,f⟩+2 Re⟨Cg,Cf⟩+A₁(g)−(10/9)‖Cg‖².",
        "Since (h−E)[Rf]≥(9/10)‖Cf‖², q[ψ]≥h[f]−V_{Q_zφ}(f)/2+4T Re⟨g,f⟩−A₁(g)+δ‖η‖². The sign of the exchange kernel follows from the Riesz representation. Newton gives V_{Q_zφ}(f)≤2t nuc1(f).",
        "For unit v⊥e of finite r² moment put Γ=C†C, a=3/4, m=‖r_xφ‖², m+=‖r_x Q_z φ‖², m₀=m−m+, Mθ=m+m+/2. Then A₂(v)=2T rSq(v)+2Mθ−2 Re⟨rv,rΓv⟩+2Σ_j‖C(x_j v)‖²+(10/9)²‖Cv‖².",
        "By isotropy Σ_j‖C(x_j v)‖²≤m₀‖Podd v‖²/3+3m+/2. For H=r²−a and J=I−2vv† the centered remainder Mθ−2 Re⟨rv,rΓv⟩+(10/9)²‖Cv‖² equals aT+Re⟨Hχ,Jχ⟩+((10/9)²−2a)‖Cv‖². Operators H,J act in the first coordinate.",
        "Because Je=e and J is unitary, |⟨Hχ,Jχ⟩|≤‖⟨He,χ⟩_x‖ ‖⟨e,χ⟩_x‖+‖Hχ‖ ‖Q_xχ‖. Use ‖⟨e,χ⟩_x‖²≤1−t+t/2≤1, He⊥e, ‖He‖²=27/32, ‖Q_xχ‖²≤3t/2 and ‖Hχ‖²≤(3/2)(2m/(5/7)+(m−a)²).",
        "Thus A₂(v)≤2T(rSq(v)+5‖v‖²/3)+2m₀‖Podd v‖²/3. Split w=ae+v_even+v_odd with v_even⊥e. Completing the P/even square gives A₂(Qw)≤2T‖b w‖² where b is multiplication by √(r²+2) on even and √(r²+21/10) on odd.",
        "For s>0 split w=w₀+w₁ with w₀=s²/(s²+b²)w, w₁=b²/(s²+b²)w. At output distance d use d²|u+v|²/(s²+d²)≤d²|u|²/s²+|v|² with u=UQw₀,v=UQw₁. This is also valid at d=10/9. The integrated right side is ≤2T ⟨w,b²/(s²+b²)w⟩. Tonelli and ∫₀^∞ d²/(s²+d²)ds=πd/2 give A₁(Qw)≤2T⟨w,bw⟩.",
        "Use w=b⁻¹ f, g=Qw in both channels. No commutation of Q with b. The gain is ≥2T⟨f,b⁻¹ f⟩. The odd tangent subtracts 1/(20(r²+2)^(3/2)). Consequently q[ψ]≥gradSq(f)/2−2T corr(f)+δ‖η‖². Extend corr≤(6/25)gradSq from smooth tests by a compact bump correction.",
        "If q vanishes, linear_hardy_bound forces f=0 and η=0. Sum over spins and apply normalized_threshold_eigenstate. Opposite direction of the energy inequality uses real_hvz_mono via energy_eq_threshold_of_not_hasEigen. No uniform gap in the three-electron L² mass is asserted."
    ]
}
