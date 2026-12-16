"""Generate the exact panel, frame and node certificates for the benchmark bands."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

import phase_check as phase


def header(band, suffix=''):
    return f"""
namespace Stage7C.Phase.Vector.Band{band:03}{suffix}
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768
"""


def frame_code(band, a, b, i):
    args = f'{a} {b} {i}'
    s = 'import Stage7CClosure.PhaseChunks\n' + header(band, f'.Row{i:02}') + f"""
def frozen : Frame := freeze% {args}
def packedData : Matrices := matrices% {args}
def clockBox := argT {args}
def reference := restore clockBox packedData

theorem matrices_ok : agrees clockBox packedData = true := by decide +kernel
private theorem screen : sameY frozen reference = true := by decide +kernel
"""
    for k in range(8):
        s += f'private theorem g{k} : sameRow frozen reference {k} = true := by decide +kernel\n'
    s += """
theorem frozen_ok : sameFrame frozen reference = true :=
  Bool.and_eq_true_iff.mpr ⟨screen,eight g0 g1 g2 g3 g4 g5 g6 g7⟩
"""
    if band != 125:
        s += '\ntheorem admissible_ok : admissible frozen.t = true := by decide +kernel\n'
    return s + f'\nend Stage7C.Phase.Vector.Band{band:03}.Row{i:02}\n'


def emit(root, band, groups):
    file = json.loads((phase.archive / phase.names[band]).read_text())
    assert file['band'] == phase.data['s']['bands'][band]
    tag = f'{band:03}'
    data = 'import Stage7CClosure.PhasePanel\n' + header(band)
    cells = {row[1]: row for row in phase.cells[band]}
    a, b = phase.cells[band][0][2:4]
    for i in range(17):
        (root / f'PhaseRow{tag}{i:02}.lean').write_text(frame_code(band, a, b, i))
    for j in (x for group in groups for x in group):
        _, _, lo, hi, c, d, top, rem = cells[j]
        assert (lo, hi) == (a, b)
        witness = file['witnesses'][j]
        values = phase.ordinates(witness, top)
        prices = ','.join(str(F(witness[k])) for k in ('sd', 'yd', 'ss', 'ys'))
        words = [sum(v << (160*l) for l, v in enumerate(values[k:k+17]))
                 for k in range(0, 289, 17)]
        terms = ',\n    '.join(f'0x{x:x}' for x in words)
        data += f"""
def cell{j:02} : Data :=
  ⟨{c},⟨{d},{top},{rem}⟩,{prices},
   #[{terms}]⟩
"""
        k = f'{j:02}'
        lines = f'import Stage7CClosure.PhaseCases{tag}\n' + header(band) + f"""
theorem lines{k} : lines {a} {b} cell{k} = true := by decide +kernel
theorem controls{k} : onNet cell{k}.panel = true := by decide +kernel

end Stage7C.Phase.Vector.Band{tag}
"""
        (root / f'PhaseLine{tag}{k}.lean').write_text(lines)
    (root / f'PhaseCases{tag}.lean').write_text(data + f'\nend Stage7C.Phase.Vector.Band{tag}\n')

    for group, leaves in enumerate(groups):
        parts = []
        for i in range(17):
            row = f'Row{i:02}'
            name = f'PhaseWindow{tag}{group}{i:02}'
            parts.append(name)
            code = (f'import Stage7CClosure.PhaseRow{tag}{i:02}\n'
                    f'import Stage7CClosure.PhaseCases{tag}\n' + header(band, '.' + row) + '\n')
            for j in leaves:
                code += f'check_panel checked{j:02} with frozen cell{j:02} {i}\n'
            (root / f'{name}.lean').write_text(code + f'\nend Stage7C.Phase.Vector.Band{tag}.{row}\n')
        parts += [f'PhaseLine{tag}{j:02}' for j in leaves]
        code = 'import Stage7CClosure.PhasePanelProof\n'
        if band == 125:
            code += 'import Stage7CClosure.PhaseBound125\n'
        code += ''.join(f'import Stage7CClosure.{name}\n' for name in parts)
        code += header(band)
        if band != 125:
            code += f"""
abbrev target (d : Data) := d.box {a} {b}
"""
        for j in leaves:
            k = f'{j:02}'
            code += f'\ntheorem leaf{k} : LeafBound (target cell{k}) := by\n'
            if band == 125:
                code += f'  refine leaf (d := cell{k}) ?_ lines{k} controls{k} ?_\n'
            else:
                code += (f'  refine leaf_of_panel (d := cell{k}) (a := {a}) (b := {b})\n'
                         f'    (at_index {band} (by decide +kernel)) Mass.strip{tag} ?_ '
                         f'lines{k} controls{k} ?_\n')
            code += (f'  · iterate {j} apply List.mem_cons_of_mem\n'
                     '    exact List.mem_cons_self\n  intro hu i\n  fin_cases i\n')
            for i in range(17):
                row = f'Row{i:02}'
                code += (f'  · exact checked_row (d := cell{k}) {i} hu {row}.matrices_ok '
                         f'{row}.frozen_ok\n      {row}.admissible_ok {row}.checked{k}\n')
        code += f'\nend Stage7C.Phase.Vector.Band{tag}\n'
        (root / f'PhaseLeaves{tag}{group}.lean').write_text(code)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--output', type=Path, default=Path('build/phase'))
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('enable Python assertions')
    phase.init(args.archive, args.output)
    for band in (58, 75):
        emit(args.output, band, [[phase.cells[band][0][1]]])
    emit(args.output, 125, [range(1, 5), range(5, 9), range(9, 12), range(12, 15)])


if __name__ == '__main__':
    main()
