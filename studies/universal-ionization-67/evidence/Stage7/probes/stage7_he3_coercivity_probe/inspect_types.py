"""Read-only Lean stdin inspection. No module output or source writes."""
import fcntl
import os
from pathlib import Path
import re
import subprocess
import sys
from blueprint import ROWS,SCOPE,SYMBOLS,blueprint

BASE=Path(__file__).resolve().parents[2]
ROOT=BASE.parents[2]
sys.path.insert(0,str(BASE / "scripts"))
from audit_all_w4 import workspace

EXISTING = [
    "hydrogen_projected_gap_scaled","hydrogenL2_orthonormal",
    "real_he_ground_simple_and_close","real_he_22_upper","real_he_temple_lower",
    "real_he_projected_moments","real_he3_constrained_radial_weight",
    "real_he3_angular_weight_coercivity","real_he_ionization_bound_le_three",
    "real_he_plus_energy","real_helium_neutral_binds","energy_eq_threshold_of_not_hasEigen",
    "normalized_threshold_eigenstate","he3_not_hasEigen_of_screened_margin",
    "W4Ionization.HeliumSharp.block_schur_uniform",
    "W4Ionization.HeliumSharp.shell_compressions_exact"
]


def stitch():
    target={name:sig for _,name,_,_,_,sig,_ in ROWS}
    return """attribute [local irreducible] E H fermionGraph fermionGraphValue
  coulombFormOperator graphFormVector formEnergy
set_option maxHeartbeats 800000 in
theorem exact_of_strict (hs : """ + target["Strict"] + """) :
    """ + target["Main"] + """ := by
  have no : ¬ HasEigenLeThreshold 2 3 := by
    intro h
    obtain ⟨e, he, F, hn, hw⟩ := normalized_threshold_eigenstate h
    rw [Nat.cast_ofNat] at hw
    have hne : fermionGraphValue 3 F ≠ 0 := by
      intro hz
      simp [hz] at hn
    have hq : formEnergy 2 (graphFormVector F) = e * ‖fermionGraphValue 3 F‖ ^ 2 := by
      rw [← coulombFormOperator_inner, hw F, Complex.re_ofReal_mul]
      exact congrArg (e * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (fermionGraphValue 3 F)).symm
    have ht := hs F hne
    rw [hq, hn, mul_one, mul_one] at ht
    exact he.not_gt ht
  constructor
  · rw [real_he_plus_energy]
    exact real_he_22_upper.trans_lt (by norm_num)
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | h
  · exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide) no, no⟩
  exact real_he_ionization_bound_le_three N h
#print axioms exact_of_strict
"""


def lean_input():
    data=blueprint(BASE/"lean/W4Ionization")
    deps={s for m in data["modules"] for s in m["imports"]}-{m["module"] for m in data["modules"]}
    deps.add("W4Ionization.Unconditional.RealHe3WeightedBridge")
    lines=["import "+d for d in sorted(deps)]
    lines+=[SCOPE]
    lines+=["variable ("+sig+")" for owner,sig,f in SYMBOLS]
    # Check that the target expressions elaborate as Prop. Variables stand only
    # for planned definitions. No hypotheses or new declarations of theorems.
    for _,name,_,_,_,sig,_ in ROWS:
        lines.append(f"-- {name}")
        lines.append("#check (show Prop from ("+sig+"))")
    lines.append(stitch())
    lines+=["end W4Ionization.Unconditional.ReconHe","end","open W4Ionization.Unconditional W4Ionization.RealHamiltonian"]
    lines+=["#print axioms "+t for t in EXISTING]
    return "\n".join(lines)+"\n"


def inspect():
    if not sys.dont_write_bytecode:
        raise SystemExit("Use python -B")
    shared=workspace()
    version=(ROOT/"lean-toolchain").read_text().strip().replace("/","--").replace(":","---")
    lean=Path.home()/".elan/toolchains"/version/"bin/lean"
    libs=[BASE/".build",*sorted((shared/".lake/packages").glob("*/.lake/build/lib/lean"))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS="1")
    src=lean_input()
    # Reserve a pre-existing build slot read-only to respect the write whitelist.
    cpus=sorted(os.sched_getaffinity(0))
    for i in range(8):
        path=shared/".lake/build-slots"/f"slot-{i}.lock"
        if not path.is_file():
            continue
        with path.open("r") as fd:
            try:
                fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
            except BlockingIOError:
                continue
            affinity=",".join(str(cpus[(2*i+j)%len(cpus)]) for j in range(2))
            p=subprocess.run(["taskset","-c",affinity,"nice","-n","10",str(lean),"--stdin"],
                             input=src,cwd=ROOT,env=env,text=True,capture_output=True,timeout=240)
            break
    else:
        raise SystemExit("No existing free build slot.")
    if p.returncode:
        lines=p.stdout.splitlines()
        for j,line in enumerate(lines):
            if "error" in line:
                m=re.search(r":(\d+):\d+:",line)
                if m and int(m[1])>0:
                    print(src.splitlines()[int(m[1])-1])
                print("\n".join(lines[j:j+4]))
        print(p.stderr or (p.stdout[:1500] if "error" not in p.stdout else ""))
        raise SystemExit(p.returncode)
    ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",p.stdout)
    if len(ax)!=len(EXISTING)+1:
        raise SystemExit(p.stdout[-3200:])
    for name,items in ax:
        if not set(map(str.strip,items.split(",")))<={"propext","Classical.choice","Quot.sound"}:
            raise SystemExit((name,items))
    print(f"Lean stdin: {len(ROWS)} target types elaborated with local helper symbols.")
    print("Conditional implication from strict three-body form to exact bound: kernel passed.")
    name,items=ax.pop(0)
    assert name.endswith(".exact_of_strict")
    print(f"Existing declarations: {len(ax)}. Axioms within propext, Classical.choice, Quot.sound.")
    return dict(targets_elaborated=len(ROWS),
                conditional_stitch=dict(axioms=list(map(str.strip,items.split(","))),source=stitch()),
                mode="stdin, combined baseline imports, proposed helper symbols are typed local variables",
                existing_axioms={name:list(map(str.strip,items.split(","))) for name,items in ax})


if __name__=="__main__":
    inspect()
