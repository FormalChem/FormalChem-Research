import Phase4AExtraction
import Phase4AInputPacked
namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open Phase4ASource MvPolynomial
noncomputable section
set_option maxRecDepth 10000
private def pairZKeys : List Key := [(0,0),(3,0),(6,0),(2,1),(5,1),(4,2),(3,3),(6,3),(5,4),(6,6)]
def pairZ := extract (sourceOuter treeZ * sourceOuter treeZ) pairZKeys
theorem recoverpairZ : layers pairZ = (sourceOuter treeZ * sourceOuter treeZ) :=
  recover_product (treeGroups treeZ) (treeGroups treeZ) pairZKeys (by decide +kernel) (by decide +kernel)
private theorem linkpairZR0M0 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (0,0)) = _root_.Phase4A.z2aPair0 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 0 0, packedTreeZ] <;> rfl
private theorem linkpairZR0M3 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (3,0)) = _root_.Phase4A.z2aPair1 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 3 0, packedTreeZ] <;> rfl
private theorem linkpairZR0M6 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (6,0)) = _root_.Phase4A.z2aPair2 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 6 0, packedTreeZ] <;> rfl
private theorem linkpairZR1M2 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (2,1)) = _root_.Phase4A.z2aPair3 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 2 1, packedTreeZ] <;> rfl
private theorem linkpairZR1M5 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (5,1)) = _root_.Phase4A.z2aPair4 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 5 1, packedTreeZ] <;> rfl
private theorem linkpairZR2M4 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (4,2)) = _root_.Phase4A.z2aPair5 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 4 2, packedTreeZ] <;> rfl
private theorem linkpairZR3M3 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (3,3)) = _root_.Phase4A.z2aPair6 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 3 3, packedTreeZ] <;> rfl
private theorem linkpairZR3M6 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (6,3)) = _root_.Phase4A.z2aPair7 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 6 3, packedTreeZ] <;> rfl
private theorem linkpairZR4M5 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (5,4)) = _root_.Phase4A.z2aPair8 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 5 4, packedTreeZ] <;> rfl
private theorem linkpairZR6M6 : pack ((sourceOuter treeZ * sourceOuter treeZ).coeff (6,6)) = _root_.Phase4A.z2aPair9 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeZ) (treeGroups treeZ) 6 6, packedTreeZ] <;> rfl
theorem packedpairZ : pairZ.map packGroup = _root_.Phase4A.z2aPairs := by
  simp only [pairZ,extract,pairZKeys,List.map_cons,List.map_nil,packGroup, _root_.Phase4A.z2aPairs,linkpairZR0M0,linkpairZR0M3,linkpairZR0M6,linkpairZR1M2,linkpairZR1M5,linkpairZR2M4,linkpairZR3M3,linkpairZR3M6,linkpairZR4M5,linkpairZR6M6]
private def tripleZKeys : List Key := [(0,0),(3,0),(6,0),(2,1),(5,1),(2,2),(4,2),(5,2),(8,2),(3,3),(4,3),(6,3),(7,3),(9,3),(5,4),(6,4),(8,4),(5,5),(7,5),(8,5),(6,6),(7,6),(9,6),(8,7),(8,8),(9,9)]
def tripleZ := extract (layers pairZ * sourceOuter treeA) tripleZKeys
theorem recovertripleZ : layers tripleZ = (layers pairZ * sourceOuter treeA) :=
  recover_product (pairZ) (treeGroups treeA) tripleZKeys (by decide +kernel) (by decide +kernel)
private theorem linktripleZR0M0 : pack ((layers pairZ * sourceOuter treeA).coeff (0,0)) = _root_.Phase4A.z2a0Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 0 0, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR0M0
private theorem linktripleZR0M3 : pack ((layers pairZ * sourceOuter treeA).coeff (3,0)) = _root_.Phase4A.z2a1Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 3 0, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR0M3
private theorem linktripleZR0M6 : pack ((layers pairZ * sourceOuter treeA).coeff (6,0)) = _root_.Phase4A.z2a2Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 6 0, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR0M6
private theorem linktripleZR1M2 : pack ((layers pairZ * sourceOuter treeA).coeff (2,1)) = _root_.Phase4A.z2a3Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 2 1, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR1M2
private theorem linktripleZR1M5 : pack ((layers pairZ * sourceOuter treeA).coeff (5,1)) = _root_.Phase4A.z2a4Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 5 1, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR1M5
private theorem linktripleZR2M2 : pack ((layers pairZ * sourceOuter treeA).coeff (2,2)) = _root_.Phase4A.z2a5Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 2 2, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR2M2
private theorem linktripleZR2M4 : pack ((layers pairZ * sourceOuter treeA).coeff (4,2)) = _root_.Phase4A.z2a6Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 4 2, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR2M4
private theorem linktripleZR2M5 : pack ((layers pairZ * sourceOuter treeA).coeff (5,2)) = _root_.Phase4A.z2a7Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 5 2, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR2M5
private theorem linktripleZR2M8 : pack ((layers pairZ * sourceOuter treeA).coeff (8,2)) = _root_.Phase4A.z2a8Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 8 2, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR2M8
private theorem linktripleZR3M3 : pack ((layers pairZ * sourceOuter treeA).coeff (3,3)) = _root_.Phase4A.z2a9Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 3 3, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR3M3
private theorem linktripleZR3M4 : pack ((layers pairZ * sourceOuter treeA).coeff (4,3)) = _root_.Phase4A.z2a10Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 4 3, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR3M4
private theorem linktripleZR3M6 : pack ((layers pairZ * sourceOuter treeA).coeff (6,3)) = _root_.Phase4A.z2a11Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 6 3, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR3M6
private theorem linktripleZR3M7 : pack ((layers pairZ * sourceOuter treeA).coeff (7,3)) = _root_.Phase4A.z2a12Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 7 3, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR3M7
private theorem linktripleZR3M9 : pack ((layers pairZ * sourceOuter treeA).coeff (9,3)) = _root_.Phase4A.z2a13Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 9 3, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR3M9
private theorem linktripleZR4M5 : pack ((layers pairZ * sourceOuter treeA).coeff (5,4)) = _root_.Phase4A.z2a14Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 5 4, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR4M5
private theorem linktripleZR4M6 : pack ((layers pairZ * sourceOuter treeA).coeff (6,4)) = _root_.Phase4A.z2a15Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 6 4, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR4M6
private theorem linktripleZR4M8 : pack ((layers pairZ * sourceOuter treeA).coeff (8,4)) = _root_.Phase4A.z2a16Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 8 4, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR4M8
private theorem linktripleZR5M5 : pack ((layers pairZ * sourceOuter treeA).coeff (5,5)) = _root_.Phase4A.z2a17Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 5 5, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR5M5
private theorem linktripleZR5M7 : pack ((layers pairZ * sourceOuter treeA).coeff (7,5)) = _root_.Phase4A.z2a18Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 7 5, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR5M7
private theorem linktripleZR5M8 : pack ((layers pairZ * sourceOuter treeA).coeff (8,5)) = _root_.Phase4A.z2a19Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 8 5, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR5M8
private theorem linktripleZR6M6 : pack ((layers pairZ * sourceOuter treeA).coeff (6,6)) = _root_.Phase4A.z2a20Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 6 6, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR6M6
private theorem linktripleZR6M7 : pack ((layers pairZ * sourceOuter treeA).coeff (7,6)) = _root_.Phase4A.z2a21Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 7 6, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR6M7
private theorem linktripleZR6M9 : pack ((layers pairZ * sourceOuter treeA).coeff (9,6)) = _root_.Phase4A.z2a22Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 9 6, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR6M9
private theorem linktripleZR7M8 : pack ((layers pairZ * sourceOuter treeA).coeff (8,7)) = _root_.Phase4A.z2a23Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 8 7, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR7M8
private theorem linktripleZR8M8 : pack ((layers pairZ * sourceOuter treeA).coeff (8,8)) = _root_.Phase4A.z2a24Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 8 8, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR8M8
private theorem linktripleZR9M9 : pack ((layers pairZ * sourceOuter treeA).coeff (9,9)) = _root_.Phase4A.z2a25Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairZ) (treeGroups treeA) 9 9, packedpairZ, packedTreeA]
  exact eq_of_beq _root_.Phase4A.verifyZ2aR9M9
theorem packedtripleZ : tripleZ.map packGroup = _root_.Phase4A.z2a := by
  simp only [tripleZ,extract,tripleZKeys,List.map_cons,List.map_nil,packGroup, _root_.Phase4A.z2a,linktripleZR0M0,linktripleZR0M3,linktripleZR0M6,linktripleZR1M2,linktripleZR1M5,linktripleZR2M2,linktripleZR2M4,linktripleZR2M5,linktripleZR2M8,linktripleZR3M3,linktripleZR3M4,linktripleZR3M6,linktripleZR3M7,linktripleZR3M9,linktripleZR4M5,linktripleZR4M6,linktripleZR4M8,linktripleZR5M5,linktripleZR5M7,linktripleZR5M8,linktripleZR6M6,linktripleZR6M7,linktripleZR6M9,linktripleZR7M8,linktripleZR8M8,linktripleZR9M9]
private def pairBKeys : List Key := [(0,0),(2,0),(3,0),(4,0),(5,0),(6,0)]
def pairB := extract (sourceOuter treeB * sourceOuter treeB) pairBKeys
theorem recoverpairB : layers pairB = (sourceOuter treeB * sourceOuter treeB) :=
  recover_product (treeGroups treeB) (treeGroups treeB) pairBKeys (by decide +kernel) (by decide +kernel)
private theorem linkpairBR0M0 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (0,0)) = _root_.Phase4A.b3Pair0 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 0 0, packedTreeB] <;> rfl
private theorem linkpairBR0M2 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (2,0)) = _root_.Phase4A.b3Pair1 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 2 0, packedTreeB] <;> rfl
private theorem linkpairBR0M3 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (3,0)) = _root_.Phase4A.b3Pair2 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 3 0, packedTreeB] <;> rfl
private theorem linkpairBR0M4 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (4,0)) = _root_.Phase4A.b3Pair3 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 4 0, packedTreeB] <;> rfl
private theorem linkpairBR0M5 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (5,0)) = _root_.Phase4A.b3Pair4 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 5 0, packedTreeB] <;> rfl
private theorem linkpairBR0M6 : pack ((sourceOuter treeB * sourceOuter treeB).coeff (6,0)) = _root_.Phase4A.b3Pair5 := by
  unfold sourceOuter
  rw [← packed_product_slice (treeGroups treeB) (treeGroups treeB) 6 0, packedTreeB] <;> rfl
theorem packedpairB : pairB.map packGroup = _root_.Phase4A.b3Pairs := by
  simp only [pairB,extract,pairBKeys,List.map_cons,List.map_nil,packGroup, _root_.Phase4A.b3Pairs,linkpairBR0M0,linkpairBR0M2,linkpairBR0M3,linkpairBR0M4,linkpairBR0M5,linkpairBR0M6]
private def tripleBKeys : List Key := [(0,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0)]
def tripleB := extract (layers pairB * sourceOuter treeB) tripleBKeys
theorem recovertripleB : layers tripleB = (layers pairB * sourceOuter treeB) :=
  recover_product (pairB) (treeGroups treeB) tripleBKeys (by decide +kernel) (by decide +kernel)
private theorem linktripleBR0M0 : pack ((layers pairB * sourceOuter treeB).coeff (0,0)) = _root_.Phase4A.b30Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 0 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M0
private theorem linktripleBR0M2 : pack ((layers pairB * sourceOuter treeB).coeff (2,0)) = _root_.Phase4A.b31Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 2 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M2
private theorem linktripleBR0M3 : pack ((layers pairB * sourceOuter treeB).coeff (3,0)) = _root_.Phase4A.b32Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 3 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M3
private theorem linktripleBR0M4 : pack ((layers pairB * sourceOuter treeB).coeff (4,0)) = _root_.Phase4A.b33Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 4 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M4
private theorem linktripleBR0M5 : pack ((layers pairB * sourceOuter treeB).coeff (5,0)) = _root_.Phase4A.b34Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 5 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M5
private theorem linktripleBR0M6 : pack ((layers pairB * sourceOuter treeB).coeff (6,0)) = _root_.Phase4A.b35Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 6 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M6
private theorem linktripleBR0M7 : pack ((layers pairB * sourceOuter treeB).coeff (7,0)) = _root_.Phase4A.b36Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 7 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M7
private theorem linktripleBR0M8 : pack ((layers pairB * sourceOuter treeB).coeff (8,0)) = _root_.Phase4A.b37Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 8 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M8
private theorem linktripleBR0M9 : pack ((layers pairB * sourceOuter treeB).coeff (9,0)) = _root_.Phase4A.b38Part0 := by
  unfold sourceOuter
  rw [← packed_product_slice (pairB) (treeGroups treeB) 9 0, packedpairB, packedTreeB]
  exact eq_of_beq _root_.Phase4A.verifyB3R0M9
theorem packedtripleB : tripleB.map packGroup = _root_.Phase4A.b3 := by
  simp only [tripleB,extract,tripleBKeys,List.map_cons,List.map_nil,packGroup, _root_.Phase4A.b3,linktripleBR0M0,linktripleBR0M2,linktripleBR0M3,linktripleBR0M4,linktripleBR0M5,linktripleBR0M6,linktripleBR0M7,linktripleBR0M8,linktripleBR0M9]
theorem packed_source_coeff (m r : Nat) :
    pack (sourceSquare.coeff (m,r)) =
    _root_.Phase4A.sourceSlice _root_.Phase4A.z2a _root_.Phase4A.b3 _root_.Phase4A.pTiny
      _root_.Phase4A.gap4 m r := by
  have structureEq : sourceSquare = layers tripleZ * layers tripleB -
      (sourceOuter treeP*sourceOuter treeP)*AddMonoidAlgebra.single (0:Nat×Nat) ((X 1:Poly)^4) := by
    rw [recovertripleZ,recovertripleB,recoverpairZ,recoverpairB]
    simp only [sourceSquare,gapFour,layer,pow_succ,pow_zero,one_mul]
    rfl
  have gap : pack ((X (1:Fin 5):Poly)^4) = _root_.Phase4A.gap4 := by
    rw [map_pow]
    change (MvPolynomial.eval _ (X (1:Fin 5):Poly))^4 = _
    rw [MvPolynomial.eval_X]
    decide +kernel
  rw [structureEq,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,map_sub,
    AddMonoidAlgebra.coeff_mul_single_zero,map_mul,gap,
    ← packed_product_slice tripleZ tripleB m r,sourceOuter,
    ← packed_product_slice (treeGroups treeP) (treeGroups treeP) m r,
    packedtripleZ,packedtripleB,packedTreeP]
  rfl
end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
