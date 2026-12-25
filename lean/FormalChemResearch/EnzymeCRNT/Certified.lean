module

public import FormalChemResearch.EnzymeCRNT.Reflected
public import FormalChemResearch.EnzymeCRNT.Plane65535
public import FormalChemResearch.EnzymeCRNT.Plane65533
public import FormalChemResearch.EnzymeCRNT.Plane65405
public import FormalChemResearch.EnzymeCRNT.Plane49021
public import FormalChemResearch.EnzymeCRNT.Plane49005
public import FormalChemResearch.EnzymeCRNT.Plane47981
public import FormalChemResearch.EnzymeCRNT.Plane48765
public import FormalChemResearch.EnzymeCRNT.Plane47741
public import FormalChemResearch.EnzymeCRNT.Rays65535
public import FormalChemResearch.EnzymeCRNT.Rays65533
public import FormalChemResearch.EnzymeCRNT.Rays65405
public import FormalChemResearch.EnzymeCRNT.Rays49021
public import FormalChemResearch.EnzymeCRNT.Rays49005
public import FormalChemResearch.EnzymeCRNT.Rays47981
public import FormalChemResearch.EnzymeCRNT.Rays48765
public import FormalChemResearch.EnzymeCRNT.Rays47741

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Certificate Certificate.Tree

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem certified65535 (p : Params) (hp : CorePositive p) : (plane65535 p).Certified := by
  intro i j hi hj hb
  have hc := core65535 hp hi hj
  let x := inputs (face65535 p i j)
  exact .inl (tuple65535.ray_of_check x (core_inputs hc) checked65535_all)

theorem certified65533 (p : Params) (hp : CorePositive p) : (plane65533 p).Certified := by
  intro i j hi hj hb
  have hc := core65533 hp hi hj
  let x := inputs (face65533 p i j)
  exact .inl (tuple65533.ray_of_check x (core_inputs hc) checked65533_all)

theorem certified65405 (p : Params) (hp : CorePositive p) : (plane65405 p).Certified := by
  intro i j hi hj hb
  have hc := core65405 hp hi hj
  let x := inputs (face65405 p i j)
  exact .inl (tuple65405.ray_of_check x (core_inputs hc) checked65405_all)

theorem certified49021 (p : Params) (hp : CorePositive p) : (plane49021 p).Certified := by
  intro i j hi hj hb
  have hc := core49021 hp hi hj
  let x := inputs (face49021 p i j)
  exact .inl (tuple49021.ray_of_check x (core_inputs hc) checked49021_all)

theorem certified49005 (p : Params) (hp : CorePositive p) : (plane49005 p).Certified := by
  intro i j hi hj hb
  have hc := core49005 hp hi hj
  let x := inputs (face49005 p i j)
  exact .inl (tuple49005.ray_of_check x (core_inputs hc) checked49005_all)

theorem certified47981 (p : Params) (hp : CorePositive p) : (plane47981 p).Certified := by
  intro i j hi hj hb
  have hc := core47981 hp hi hj
  let x := inputs (face47981 p i j)
  have hn : 0 ≤ value x tuple47981.n :=
    value_nonneg x (core_inputs hc) tuple47981.n (by decide +kernel)
  exact .inr (tuple47981.ray_of_H x (core_inputs hc) checked47981_all hn hb)

theorem certified48765 (p : Params) (hp : CorePositive p) : (plane48765 p).Certified := by
  intro i j hi hj hb
  have hc := core48765 hp hi hj
  let x := inputs (face48765 p i j)
  exact .inl (tuple48765.ray_of_check x (core_inputs hc) checked48765_all)

theorem certified47741 (p : Params) (hp : CorePositive p) : (plane47741 p).Certified := by
  intro i j hi hj hb
  have hc := core47741 hp hi hj
  let x := inputs (face47741 p i j)
  have hn : 0 ≤ value x tuple47741.n :=
    value_nonneg x (core_inputs hc) tuple47741.n (by decide +kernel)
  exact .inr (tuple47741.ray_of_difference x (base := tupleBase.rayH) (core_inputs hc)
    checked47741_all (base_check _ hc) hn hb)
