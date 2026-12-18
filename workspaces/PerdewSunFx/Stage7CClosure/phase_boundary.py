"""Emit the exact u=0 collocation certificates for the high-t calibration boxes."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

import phase_check as phase


def source(i, root):
    (row,) = [z for z in phase.cells[i] if z[4] == 0]
    _, j, a, b, c, d, top, rem = row
    assert j == c == 0
    file = json.loads((phase.archive / phase.names[i]).read_text())
    assert file['band'] == phase.data['s']['bands'][i]
    w = file['witnesses'][j]
    values = phase.ordinates(w, top)
    col = sum(values[17*k] << (160*k) for k in range(17))
    words = [sum(v << (160*l) for l, v in enumerate(values[k:k+17]))
             for k in range(0, 289, 17)]
    prices = [v for key in ('yd', 'ys') for v in phase.rat(w[key])]
    out = ['import Stage7CClosure.PhaseOrigin', 'namespace Stage7C.Phase',
           'set_option maxHeartbeats 80000000', 'set_option maxRecDepth 32768',
           f'def data{i} : Edge := ⟨{a},{b},⟨{prices[0]},{prices[1]}⟩,'
           f'⟨{prices[2]},{prices[3]}⟩,0x{col:x}⟩', '']
    proof = 'rfl'
    for k in range(17):
        name = f'node{i}_{k:02}'
        out.append(f'private theorem {name} : onEdge data{i} {k} = true := by decide +kernel')
        proof = f'Bool.and_eq_true_iff.mpr ⟨{proof},{name}⟩'
    out.extend(['', f'theorem origin{i} : each (onEdge data{i}) 17 = true :=',
                f'  {proof}', '', 'end Stage7C.Phase', ''])
    (root / f'PhaseBoundary{i}.lean').write_text('\n'.join(out))
    lines = ','.join(str(F(w[k])) for k in ('sd','yd','ss','ys'))
    terms = ',\n    '.join(f'0x{v:x}' for v in words)
    out = f"""import Stage7CClosure.PhaseData
namespace Stage7C.Phase
set_option maxRecDepth 32768
set_option maxHeartbeats 90000000

def sample{i} : Data :=
  ⟨0,⟨{d},{top},{rem}⟩,{lines},
  #[{terms}]⟩

theorem prices{i} : priceCheck {b} sample{i} = true := by decide +kernel
theorem controls{i} : onNet sample{i}.panel = true := by decide +kernel

end Stage7C.Phase
"""
    (root / f'PhasePrice{i}.lean').write_text(out)
    return f"""theorem samples{i} (i : Fin 17) :
    sample{i}.sample.nodeOK (sample{i}.box {a} {b}) i 16 :=
  edge_sound (fits_sound (by decide +kernel)) origin{i} rfl rfl (by decide +kernel) i

theorem member{i} : sample{i}.box {a} {b} ∈ (band Signed.signed{i}.1.1.1).boxes := by
  exact List.mem_cons_self
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/phase'))
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('enable Python assertions')
    phase.init(args.archive, args.output)
    indices = [100, 125, 132]
    imports = ['import Stage7CClosure.PhaseEdge', 'import Stage7CClosure.PhaseCover']
    for i in indices:
        imports.extend([f'import Stage7CClosure.PhasePrice{i}',
                        f'import Stage7CClosure.PhaseBoundary{i}',
                        f'import Stage7CClosure.SignedBatch{i}'])
    records = [source(i, args.output) for i in indices]
    head = """noncomputable section
namespace Stage7C.Phase
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def fits (e : Edge) (d : Data) :=
  let eq := fun x y : Box => x.lo == y.lo && x.hi == y.hi
  eq e.yd (ofRat d.yd) && eq e.ys (ofRat d.ys) &&
    each (fun k => control d.panel k 0 == control (edgePanel e) k 0) 17

theorem fits_sound {e : Edge} {d : Data} (h : fits e d = true) : e.Fits d.sample := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  have eq {x y : Box} (h : x.lo = y.lo ∧ x.hi = y.hi) : x = y := by
    cases x; cases y; simp_all only
  refine ⟨(eq h.1.1).symm ▸ ofRat_has _,(eq h.1.2).symm ▸ ofRat_has _,?_⟩
  intro k
  have he := beq_iff_eq.mp (each_lt h.2 k.isLt)
  simp only [Data.sample,net,Fin.val_zero,he]
"""
    (args.output / 'PhaseSamples.lean').write_text(
        '\n'.join(imports + ['',head,*records,'end Stage7C.Phase','']))


if __name__ == '__main__':
    main()
