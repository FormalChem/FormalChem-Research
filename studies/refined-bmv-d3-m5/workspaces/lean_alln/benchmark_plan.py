"""Generate the engineering timing and allocation manifest from raw Lean runs."""
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
OBJ = HERE / '.olean_alln'
RESULT = HERE.parents[1] / 'evidence/all_n_cubic_complete' / 'all_n_result.json'

def timing(name):
    raw = (OBJ / f'{name}.log').read_text()
    wall, rss = re.search(r'wall=([\d.]+) rss_kib=(\d+) exit=0', raw).groups()
    profile = re.findall(r'^\s*type checking ([\d.]+(?:e[+-]?\d+)?)(ms|s)$', raw, re.M)
    checking = None
    if profile:
        amount, unit = profile[-1]
        checking = float(amount) / (1000 if unit == 'ms' else 1)
    return float(wall), int(rss)/1024, checking

def measured_row(label, scope, modules):
    measurements = [timing(name) for name in modules]
    wall = sum(row[0] for row in measurements)
    rss = max(row[1] for row in measurements)
    profiles = []
    for name, (_, _, checked) in zip(modules, measurements):
        extra = OBJ/f'profile-{name}.log'
        if checked is None and extra.exists():
            checked = timing(f'profile-{name}')[2]
        if checked is not None:
            profiles.append(checked)
    kernel = f'{sum(profiles):.2f}' if len(profiles)==len(modules) else '—'
    return f'| {label} | {scope} | {len(modules)} | {kernel} | {wall:.2f} | {rss:.1f} |' 

def objects(prefix):
    return sorted(p.stem for p in OBJ.glob(prefix + '[0-9]*.olean'))

def write_plan():
    degrees = [1, 2, 3, 6, 8, 10, 14]
    data = {n: timing(f'final-ordered-{n}') for n in degrees}
    roots = {n: n if n%3 == 0 else 3*n for n in range(1,36)}
    table = json.loads(RESULT.read_text())['interior']
    out = [
        '# Lean 4.34.1 kernel benchmark and allocation manifest', '',
        '## Ordered gaps', '',
        'The root degree is m=Rn as in verify_ordered.py. Each case uses one CPU and `decide +kernel`. The calculation forms Z, Q and P, '
        'checks the two exact divisions, a carry bound, the top Q₀ digit and all four coefficient signs. '
        'The homogeneous center is set to one for packing. The real-polynomial bridge is proved separately in `OrderedGapBridge.lean`.', '',
        '| n | root degree m | Lean type checking (s) | process wall (s) | maximum RSS (MiB) |',
        '|---:|---:|---:|---:|---:|']
    for n in degrees:
        wall, rss, checking = data[n]
        out.append(f'| {n} | {roots[n]} | {checking:.4f} | {wall:.2f} | {rss:.1f} |')
    out += ['', '## Uniform interior sample', '',
        '| Selection | Checked arithmetic | Commands | Summed type checking (s) | Summed wall (s) | Maximum RSS (MiB) |',
        '|---|---|---:|---:|---:|---:|']
    out.append(measured_row('100 box positions, β orders 18–27 and q orders 13–22',
                            'rounded power or Bernstein lower bound compared with the enclosure error',
                            ['BoxSample']))
    out.append(measured_row('10 β-strip rows, orders 18–27',
                            'negative controls times rounded axis ratios compared with leader capacities',
                            ['StripSample']))
    rect = [f'RectangleAnchor{i}' for i in [0,1,2,3,4,5,6,7,9,10]] + objects('RectangleGroup') + ['RectangleTotal']
    out.append(measured_row('rectangle (480,115), 75,439 negative monomials and 11 anchors',
                            'integer ceilings, exact subtotals and strict capacity for each anchor', rect))
    axes = objects('UniformAxis')
    if len(axes) == 43:
        out.append(measured_row('2,739 distinct axis comparisons from the strip and rectangle selections',
                                'coupled-integral and degree-raising bounds computed from both exponent tuples, rounded up at 96 bits', axes))
    if (OBJ/'BoxFullSample.olean').exists():
        out.append(measured_row('box (18,13), complete jet and contraction calculation',
            '999 axis jets from their exponents, 23,435 coefficient vectors, both rounding errors, exact packed output and a strict sign',
            ['BoxJetInputs'] + objects('BoxJetCheck') + objects('BoxContraction') + ['BoxFullSample']))
    out += ['', 'Integer polynomial coefficients, anchor assignments and selected orders come from the frozen Python input. '
            'The 100-position sign run starts at the enclosed integer polynomials. '
            'The strip and rectangle capacity rows start at the rounded charges. '
            'The axis row independently recomputes those ratios. '
            'Type-checking counters include separate profiled runs of the same inputs where the timing run omitted profiling. A dash marks an incomplete profiler series. All times exclude queue wait. Summed process wall includes startup, elaboration and kernel checking. '
            'The source-to-polynomial identity and global coverage for the interior remain separate proof obligations.', '',
            '## Allocation', '',
            '| Work | Suggested unit | Number of units |',
            '|---|---|---:|']
    m14 = roots[14]
    bits_at_14 = (16*m14+160)*((8*m14-12)*(8*m14+1)+1)
    bands = {}
    for n,m in roots.items():
        width = 8*m-11 if m<=m14 else max(1,bits_at_14//((16*m+160)*(8*m+1)))
        bands[n] = (width,math.ceil((8*m-11)/width))
    out += [
        f'| Ordered degrees 1–35 | one module through m=42, then bands in the outer gap degree | {sum(count for width,count in bands.values())} projected |',
        f'| Interior box | up to 100 uncovered positions sharing β orders | {math.ceil(table["box"]["pairs"]/100)} for {table["box"]["pairs"]:,} positions |',
        '| β strips | up to 10 contiguous fixed orders | 47 for 462 rows |',
        '| q strips | up to 10 contiguous fixed orders | 11 for 110 rows |',
        f'| Rectangle | one module per small anchor, up to 3,072 terms per part of anchor 8, plus the total | {len(rect)} measured |',
        '', 'For a banded implementation, store factor coefficients as univariate packed rows in the inner '
        'gap. For each requested output band compute all contributing factor-row convolutions. '
        'The width bounds the size of the output object and needs a separate memory measurement for the factor rows. '
        'The measured n=14 packed output sets the reference size.', '',
        '| n | m | maximum v rows per unit | units |',
        '|---:|---:|---:|---:|']
    for n in [14,16,20,25,29,32,35]:
        width,count=bands[n]
        out.append(f'| {n} | {roots[n]} | {width} | {count} |')
    out += ['', '### Time projection', '',
            'Two-point extrapolations of the measured monolithic type-checking counter use '
            'T(m)=T(42)·(m/42)^p. The two calibrations show the sensitivity to the measured range. '
            'Neither model includes band-boundary work or predicts peak memory.', '',
            '| Calibration by root degree | exponent p | sum for all 35 degrees (minutes) |',
            '|---|---:|---:|']
    for n in [8,10]:
        p=math.log(data[14][2]/data[n][2])/math.log(42/roots[n])
        minutes=sum(data[14][2]*(m/42)**p for m in roots.values())/60
        out.append(f'| {roots[n]}, 42 | {p:.2f} | {minutes:.1f} |')
    if (OBJ/'BoxFullSample.olean').exists():
        contraction = sum(timing(m)[2] for m in objects('BoxContraction'))
        pairs = table['box']['pairs']
        out += ['', '### Uniform box arithmetic', '',
                f'The 92 contraction modules for (18,13) used {contraction:.2f} seconds of type checking. '
                f'At that fixed cost, replaying each of the {pairs:,} positions separately would consume '
                f'{pairs*contraction/3600:.0f} serial hours for contraction alone. Higher Taylor orders have different integer sizes. '
                'The 163 planned batches cover the final sign checks only.', '',
                'For a batch with common β order, certify the β-axis jets once. Multiply that packed row by the '
                'shared sparse coefficient table once, including the two error bounds. Reuse the output for '
                'all q columns in the batch. Certify each q-axis jet once per order. Measure this shared '
                'contraction on one full batch before projecting a completion time for the interior.', '',
                'The finite ordered cases still require the two-variable packed arithmetic to imply the '
                'coefficient inequalities of mixedDeriv_of_ordered_gap. For the uniform interior, prove that the sparse '
                'table represents uniformInteriorSquare, connect the enclosed coefficients to rounded_jet_pos, '
                'and combine the box, both strips, the rectangle and the low-order region into a proof for every Taylor index. '
                'The resulting positive-center derivative and the unconditional boundary theorem feed the frozen rectangle implications.']
    out += ['', 'Use independent modules and the shared build queue. Schedule larger ordered degrees alone '
            'until their band working set is measured. For the uniform runs, include the imported libraries '
            'in each worker’s resident-memory allowance. Keep the combined execution ceiling at six CPUs and 8 GiB.', '',
            '## Reproduction', '',
            '- The semantic proof build and axiom audit use `bash studies/refined-bmv-d3-m5/workspaces/lean_alln/verify.sh` from the worktree root.',
            '- `benchmark.sh` replays the measured stages and audits their exported theorems. `kernel_samples.py` emits the uniform comparison inputs and the corresponding Lean modules. '
            '`box_sample.py` emits the independent (18,13) calculation. Both use python-flint 0.9.0.',
            '- Set P to `studies/refined-bmv-d3-m5/workspaces/lean_alln` and set '
            '`LEAN_PATH=$PWD/$P/.olean_alln:$PWD/$P/../lean/.olean_ew`. '
            'The timing command is `CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1 ./scripts/build_queue.sh '
            '/usr/bin/time -f "wall=%e rss_kib=%M exit=%x" lake env lean -o "$P/.olean_alln/M.olean" "$P/.olean_alln/M.lean"`. '
            'Substitute the generated module name for M. Supplemental integer checks can use queued `lean` '
            'with the full search path printed by queued `lake env printenv LEAN_PATH`.',
            '- `verification.log` includes the successful checks and earlier attempts that hit process limits.', '']
    (HERE/'BENCHMARK_PLAN.md').write_text('\n'.join(out))

if __name__ == '__main__':
    write_plan()
