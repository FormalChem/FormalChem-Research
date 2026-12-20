import Foundation
import ArakiLiebThirring
import FrozenMirror

/-! # Phase-0 `SpecDefeq` gate

Co-imports the frozen `Foundation` and `ArakiLiebThirring` modules together with
the narrow-import mirror `FrozenMirror` and checks, declaration by declaration,
that each of the nine frozen core definitions is *kernel-definitionally* equal
to its mirror copy.

This is the mandatory gate before any Phase 5 proof code: it certifies that the
21-line narrow `Mathlib.*` import set resolves `MatrixOrder`, `ComplexOrder`,
`CFC` and every other type-class instance exactly as the frozen blanket
`import Mathlib` does, so later narrow-import proof modules may state and prove
results about the frozen declarations without any non-`isDefEq` divergence.

Every check below is `rfl`; there is no rewriting, transport or `simp` step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

/-! The mirror declarations are stated with all section variables made explicit,
so the comparison is between fully applied constants. -/

example : @RefinedBMV.Phase5R3.Mirror.wordProd = @RefinedBMV.wordProd := rfl

example : @RefinedBMV.Phase5R3.Mirror.wordSum = @RefinedBMV.wordSum := rfl

example : @RefinedBMV.Phase5R3.Mirror.wordAvg = @RefinedBMV.wordAvg := rfl

example : @RefinedBMV.Phase5R3.Mirror.ConjectureE = @RefinedBMV.ConjectureE := rfl

example : @RefinedBMV.Phase5R3.Mirror.compositions = @RefinedBMV.compositions := rfl

example : @RefinedBMV.Phase5R3.Mirror.kappaKernel = @RefinedBMV.kappaKernel := rfl

example : @RefinedBMV.Phase5R3.Mirror.deltaKernel = @RefinedBMV.deltaKernel := rfl

example : @RefinedBMV.Phase5R3.Mirror.pathWeight = @RefinedBMV.pathWeight := rfl

example : @RefinedBMV.Phase5R3.Mirror.ConjectureL = @RefinedBMV.ConjectureL := rfl

end RefinedBMV.Phase5R3
