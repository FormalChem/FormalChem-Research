"""Generate pure Lean lithium shards and their assembly from full_tree_summary.json.

Run with python3 -B after export. The builder uses explicit module names
so the first shard can be calibrated before parallel compilation.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import chain
import json
import math
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "probes/stage5_li5_sos_probe"))
from export_full_tree import Q, SUMMARY, geo, high_grid, legacy

old = legacy.old
OUT = BASE / "lean/W4Ionization/Unconditional"
RAW = "private def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩"
KINDS = dict(p12_legacy="legacyP12", p1_gram="p1Gram", outer="outer", triangle="triangle")


def save(path, source):
    if not path.exists() or path.read_text() != source:
        path.write_text(source)
    print(path.name, len(source.encode()), flush=True)


def pack(values):
    words = [2*x if x >= 0 else -2*x-1 for x in values]
    if any(v >= 2**64 for v in words):
        raise ValueError("64-bit word overflow")
    return hex(sum(v << (64*i) for i, v in enumerate(words)))


def tensor(box, W, rowsU, rowsV, values, codes, floors):
    coords = list(chain.from_iterable(box))
    d = math.lcm(*(x.denominator for x in coords))
    w = pack([int(x*d) for x in coords] + values)
    covers = "[" + ",".join(map(hex, codes)) + "]"
    return f"(.tensorP12 {d} {W} {w} {rowsU} {rowsV} {covers} {pack(floors)})"


def shard(job):
    num, roots, boxes, splits, leaves = job
    legacy.input_grid = high_grid
    name = f"Shard{num:02}"
    ns = f"W4Ionization.Unconditional.Li5Cert.{name}"
    body = ["import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureCore", "",
            "namespace "+ns, "open W4Ionization.Unconditional.Legacy",
            "set_option Elab.async false", "set_option maxRecDepth 100000",
            "set_option maxHeartbeats 0", "", RAW]
    if any(row[0] == "p12_legacy" for row in leaves.values()):
        body.append(legacy.PACKED)
    stats = Counter()

    def tree(p, depth):
        if p in splits:
            axis, cut = splits[p]
            pad = "\n" + "  "*(depth+2)
            return (f"(.split {axis} {old.qlit(cut)}"
                    + pad + tree(p+"0", depth+1) + pad + tree(p+"1", depth+1) + ")")
        kind, *data = leaves[p]
        if kind == "p12_tensor":
            return f"(.leaf {tensor(boxes[p], *data)})"
        stats["legacy"] += 1
        idx = stats["legacy"]
        if kind == "p12_legacy":
            # Same packed corner witness format as the pilot. Only the box
            # type name differs in the standalone pure checker.
            lines = legacy.emit_compact(boxes[p], data[0], idx, stats, "packed")
            body.extend(line.replace(" : Box :=", " : PureBox :=") for line in lines)
            ident = f"compact{idx}Leaf"
        else:
            ident = f"witness{idx}"
            body.append(old.emit_leaf(p, boxes[p], kind, data[0], ident))
        return f"(.leaf (.{KINDS[kind]} {ident}))"

    for j, p in enumerate(roots):
        body.extend(["", f"-- Subtree {p}", f"def box{j} : PureBox := {old.boxlit(boxes[p])}"])
        term = tree(p, 0)
        body.extend([f"noncomputable def tree{j} : MixedTree :=\n  {term}",
                     f"theorem ok{j} : checkMixedTreeAt box{j} tree{j} = true := by decide +kernel"])
    body.extend(["", "end "+ns, ""])
    save(OUT / "Li5Cert" / (name+".lean"), "\n".join(body))


JOIN = """namespace W4Ionization.Unconditional
open W4Ionization.LithiumDianion

namespace Li5Cert
private def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩

private def Good (b : PureBox) : Prop :=
  ∀ r : Fin 5 → ℝ, Monotone r → (toLi5Box b).Mem r → AngularFibreBound r (77 / 2)

private theorem join {b l u : PureBox} (i : I) (cut : Q)
    (lower : Good l) (upper : Good u)
    (hl : pureChild b i cut false = l) (hu : pureChild b i cut true = u) : Good b := by
  intro r hm hr
  rcases li5Box_child_cover _ i (val cut) r hm hr with h | h
  · exact lower r hm (by rwa [← hl, toLi5Box_child])
  · exact upper r hm (by rwa [← hu, toLi5Box_child])
"""
MAIN = """import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureTree
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Main

namespace W4Ionization.Unconditional
open W4Ionization.LithiumDianion

theorem li5_geometry_pure_kernel :
    ∀ r : Fin 5 → ℝ, Monotone r → (∀ i, 0 ≤ r i) →
      W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2) := by
  intro r hm h0
  by_cases h : r 4 ≤ 700
  · apply li5_pure_tree_root_ok r hm
    exact fun i => ⟨by simpa [Li5Box.root] using h0 i,
      by simpa [Li5Box.root] using (hm (show i ≤ 4 by omega)).trans h⟩
  · apply FibreBound.toAngular
    let f : BartaField := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
    refine ⟨f, ?_, ?_⟩
    · intro i
      simp [f]
      positivity
    · intro x n hx hinj _ _
      subst r
      have tail := li5_geometry_tail x hm hinj (le_of_not_ge h)
      simpa [bartaPotential, f, BartaField.constant, BartaField.gamma, BartaField.K, li5Pairs]
        using tail.2.trans tail.1

theorem lithium_ionization_bound_le_four_pure_kernel
    (M : W4Ionization.LithiumDianion.LithiumSpectralModel) :
    ∀ N : ℕ, 5 ≤ N →
      M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | h
  · have hn : ¬ M.HasEigenLeThreshold 5 := by
      intro he
      have hU : ((-374851/50000 : ℚ):ℝ) = -374851/50000 := by norm_num
      have hG : ((77/2 : ℚ):ℝ) = 77/2 := by norm_num
      have impossible := M.weighted_removal (-374851/50000) (77/2)
        (-271/20) (-5053/500) (-173/20) (-9921/1000) (61803/100000)
        (by rw [hU]; exact M.li_anion_upper)
        (fun i => by rw [hU]; exact M.exterior_gap i)
        ⟨by norm_num, by simpa only [li5Theta, show (2*(1-1/2):ℚ)=1 by norm_num]
          using li5_effective_angular⟩
        (by norm_num) (by norm_num) (M.screened_sturm _ li5S0_valid)
        (M.screened_sturm _ li5S1_valid) (M.screened_sturm _ li5S2_valid)
        (M.screened_sturm _ li5P0_valid)
        (fun r hm h0 => by rw [hG]; exact li5_geometry_pure_kernel r hm h0) he
      norm_num [li5Beta] at impossible
    exact ⟨le_antisymm (M.hvz_mono 5 (by decide))
      (le_of_not_gt fun h => hn (M.eigen_of_strict 5 (by decide) h)), hn⟩
  · exact lithium_ionization_bound_le_five M N (by omega)

end W4Ionization.Unconditional
"""


def assembly(data, boxes, roots):
    imports = ["import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5PureSound"]
    imports.extend(f"import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.Li5Cert.Shard{k:02}"
                   for k in range(1, data["K"]+1))
    body = [*imports, "", JOIN]
    joins = 0

    def visit(p):
        nonlocal joins
        if p in roots:
            k, j = roots[p]
            ref = f"Shard{k:02}."
            return f"(checkMixedTreeAt_sound {ref}box{j} {ref}tree{j} {ref}ok{j})"
        axis, cut = data["splits"][p]
        low, high = visit(p+"0"), visit(p+"1")
        joins += 1
        name = "pureRoot" if not p else f"box{joins}"
        if p:
            body.append(f"private def {name} : PureBox := {old.boxlit(boxes[p])}")
        body.extend([f"private theorem node{joins} : Good {name} :=",
                     f"  join {axis} {old.qlit(cut)} {low} {high} rfl rfl", ""])
        return f"node{joins}"

    root = visit("")
    if joins+1 != len(roots):
        raise ValueError("incomplete skeleton")
    body.append(f"""end Li5Cert

theorem li5_pure_tree_root_ok :
    ∀ r : Fin 5 → ℝ, Monotone r → W4Ionization.LithiumDianion.Li5Box.root.Mem r →
      W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2) := by
  intro r hm hr
  exact Li5Cert.{root} r hm (by rwa [toLi5Box_pureRoot])

end W4Ionization.Unconditional
""")
    save(OUT / "Li5PureTree.lean", "\n".join(body))
    save(OUT / "Li5PureMain.lean", MAIN)


def main():
    data = json.loads(SUMMARY.read_bytes())
    splits, leaves = data["splits"], data["leaves"]
    boxes, roots = {}, {}

    def walk(p, box):
        boxes[p] = box
        if p in splits:
            axis, cut = splits[p]
            for i, child in enumerate(geo.split_box(box, axis, Q(cut))):
                walk(p+str(i), child)
        elif p not in leaves:
            raise ValueError(("missing leaf", p))

    walk("", legacy.ROOT)
    if len(boxes) != len(splits)+len(leaves) or data["K"] != len(data["shards"]):
        raise ValueError("bad inventory")
    for k, bucket in enumerate(data["shards"], 1):
        for j, p in enumerate(bucket["roots"]):
            if p in roots:
                raise ValueError("repeated subtree")
            roots[p] = (k, j)

    def jobs():
        for k, bucket in enumerate(data["shards"], 1):
            paths = list(bucket["roots"])
            for p in paths:
                if p in splits:
                    paths.extend([p+"0", p+"1"])
            yield (k, bucket["roots"], {p:boxes[p] for p in paths},
                   {p:splits[p] for p in paths if p in splits},
                   {p:leaves[p] for p in paths if p in leaves})

    (OUT / "Li5Cert").mkdir(exist_ok=True)
    assembly(data, boxes, roots)
    with ProcessPoolExecutor(max_workers=8) as pool:
        list(pool.map(shard, jobs()))


if __name__ == "__main__":
    main()
