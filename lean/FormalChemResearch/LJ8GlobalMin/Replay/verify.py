"""Independent LJ8 replay. Run with Python 3.10+, NumPy, SciPy and Lean v4.36.0.

python3 -B verify.py /path/to/lj8_certificates_v2 /fresh/external/path \
    --packages /path/to/checkout/.lake/packages -j 16

Only Mathlib and its upstream packages come from the prebuilt package tree.
The shared research modules, each tree proof, batches, final theorem
and audit are rebuilt from source. Use --sample to stop after the sample
trees, skipping the final assembly and audit.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import time

from build import Builder, FLAGS, HERE, ROOT, REPLAY, file_of, stage_base
from generate import COUNTS, census, generate_tree, inventory, order_rows

_FORBIDDEN = ['so' + 'rry', 'so' + 'rryAx', 'ad' + 'mit', 'ax' + 'iom', 'un' + 'safe',
              'implemented' + '_by', 'ex' + 'tern', 'native' + '_decide',
              'ofReduce' + 'Bool', 'trust' + 'Compiler', 'par' + 'tial',
              'C' + 'Simp', 'c' + 'simp', 'allowNon' + 'Modules']
BAD = re.compile(r'\b(' + '|'.join(_FORBIDDEN) + r')\b|' + 'Conjec' + 'tures' + r'\.')


def configure(jobs):
    os.environ.update(CUDA_VISIBLE_DEVICES='', LEAN_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
                      OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    # Bound nested numerical library threads as well as the Lean worker pool.
    allowed = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, allowed[:jobs])


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + '\n')


def sample_masks(sizes):
    # Include the three largest, both trees with incompatible order leaves,
    # two Farkas boxes and examples with empty and nonempty stabilizer chains.
    return [*sorted(sizes, key=sizes.get, reverse=True)[:3], 17830, 0, 1, 26029,
            4221397, 50340231, 8852]


def prepare(root, archive, masks, jobs, stage):
    start = time.monotonic()
    with ProcessPoolExecutor(max_workers=min(12,jobs)) as pool:
        tasks = [pool.submit(generate_tree,root,archive,m) for m in masks]
        trees = [f.result() for f in tasks]
    save(root / f'{stage}_trees.json', trees)
    print(f'{stage} generated={len(trees)} wall_s={time.monotonic()-start:.3f}', flush=True)
    return trees


def scan(root, names):
    total = 0
    for m in names:
        src = file_of(root,m).read_text()
        if bad := BAD.search(src):
            raise ValueError(f'{m}: forbidden construct {bad[0]}')
        total += len(src.splitlines())
    return total


def tree_modules(trees):
    weights, deps = {}, {}
    for info in trees:
        parts = dict(info['parts'])
        weights.update(parts)
        weights[info['root']] = info['weight']
        deps.update({m:set() for m in parts})
        deps[info['root']] = set(parts)
    return deps, weights


def compile_trees(builder, trees):
    deps, weights = tree_modules(trees)
    scan(builder.root, deps)
    return builder.build(deps, priority=lambda m: (-weights[m],m))


def stats(rows):
    return dict(modules=len(rows), cpu_h=sum(r['cpu_s'] for r in rows)/3600,
                peak_KiB=max(r['peak_KiB'] for r in rows),
                olean_bytes=sum(r['olean_bytes'] for r in rows))


def sample(builder, archive, sizes):
    start = time.monotonic()
    trees = prepare(builder.root, archive, sample_masks(sizes), builder.jobs, 'sample')
    metrics = compile_trees(builder, trees)
    result = dict(**stats(metrics.values()), leaves=sum(sizes[t['mask']] for t in trees),
                  masks=[t['mask'] for t in trees],
                  wall_s=time.monotonic()-start, lines=scan(builder.root, metrics))
    save(builder.root / 'sample_report.json', result)
    print('sample', result, flush=True)
    return trees


def audit_final(builder, masks):
    from audit import audit

    root = builder.root
    shutil.copyfile(HERE/'Unconditional.lean.in', file_of(root, REPLAY + 'Unconditional'))
    sources = {'.'.join(path.relative_to(root).with_suffix('').parts)
               for path in (root/'FormalChemResearch').rglob('*.lean')}
    # The audit process imports every tree module at once.  On hosts with the
    # default vm.max_map_count = 65530, loading the .ir/.ir.sig files of all
    # tree shards alongside the Mathlib .olean files would exceed the map
    # limit.  The IR files are code-generation artifacts, not needed to check
    # the kernel environment, so remove them before the audit build.
    for pattern in ('*.ir', '*.ir.sig'):
        for artifact in builder.lib.rglob(pattern):
            artifact.unlink()
    audit(root,sources,masks)
    sources.add('Audit')
    lines = scan(root,sources)
    builder.build({REPLAY + 'Unconditional': set(), 'Audit': {REPLAY + 'Unconditional'}})
    msg = (builder.logs / 'Audit.log').read_text()
    print(msg, flush=True)
    # Lean may wrap the dependency list after a long theorem name.
    normalized = ' '.join(msg.split())
    for target in ('AllNonCandidate.all_1055_non_candidate_excluded',
                   'Unconditional.lj8_global_optimality_and_uniqueness_unconditional',
                   'Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional',
                   'Unconditional.lj9_deletion_bound_v4_unconditional'):
        if (f'{target} trees=1055 runtime_dependencies=0 nonstandard=0 ' not in normalized or
                f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in normalized):
            raise RuntimeError(f'missing Lean dependency audit for {target}')
    return sources, lines, msg


def finish(builder, archive, sizes, trees, start):
    from generate import assemble

    root = builder.root
    masks = census(archive)
    counts = Counter()
    if len(trees) != len(masks) or {r['mask'] for r in trees} != set(masks):
        raise ValueError('missing or duplicate tree')
    for info in trees:
        n = sizes[info['mask']]
        c = info['counts']
        if c.get('split',0) != n-1 or sum(c.values()) != 2*n-1:
            raise ValueError(f"node count for {info['mask']}")
        counts.update(c)
    if counts != COUNTS:
        raise ValueError(counts)
    batches = assemble(root,masks)
    joins = {name:set() for name in batches}
    joins[REPLAY + 'AllNonCandidate'] = set(batches)
    scan(root,joins)
    builder.build(joins)
    sources, lines, msg = audit_final(builder,masks)
    rows = list(map(json.loads,(root/'metrics.jsonl').read_text().splitlines()))
    results = {r['module']:r for r in rows}
    if len(results) != len(rows) or results.keys() != sources:
        raise RuntimeError('build metrics and source inventory disagree')
    for m,r in results.items():
        obj = file_of(builder.lib,m).with_suffix('.olean')
        if r['exit'] or r['olean_bytes'] != obj.stat().st_size:
            raise RuntimeError(f'missing or failed object {m}')
    deps, _ = tree_modules(trees)
    from importlib.metadata import version
    report = dict(status='passed', numpy=version('numpy'), scipy=version('scipy'),
                  time_basis='Linux wait4 per Lean process, wall from source staging through audit',
                  kernel_flags=FLAGS,
                  source_modules=len(sources), lean=builder.version, jobs=builder.jobs,
                  coverage=f'{len(trees)}/{len(masks)}', census_order=masks,
                  nodes=sum(counts.values()), leaves=sum(sizes.values()), counts=dict(counts),
                  tree_shards=len(deps), tree_roots=len(trees), batches=len(batches),
                  tree_lines=scan(root,deps), tree_compile=stats([results[m] for m in deps]),
                  generated_lines=scan(root,{m for m in sources if m.startswith(REPLAY) or m == 'Audit'}),
                  total_lines=lines, **stats(rows), wall_s=time.time()-start,
                  sample=json.loads((root/'sample_report.json').read_text()),
                  forbidden_hits=0, nonstandard=0, runtime_dependencies=0, audit_output=msg)
    save(root/'full_build_report.json',report)
    print('verified',report['coverage'],report['cpu_h'],report['wall_s'],flush=True)


def remaining(builder, archive, sizes, trees, start):
    sampled = {info['mask'] for info in trees}
    rest = [m for m in sorted(sizes,key=sizes.get,reverse=True) if m not in sampled]
    additional = prepare(builder.root,archive,rest,builder.jobs,'remaining')
    compile_trees(builder, additional)
    finish(builder,archive,sizes,trees+additional,start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--sample',action='store_true',help='build only the sample and its dependencies')
    parser.add_argument('--packages',type=Path,default=ROOT/'.lake/packages')
    parser.add_argument('-j',type=int,default=16,choices=range(1,65))
    parser.add_argument('--core-jobs',type=int,choices=range(1,65),
                        help='limit concurrency while compiling shared research sources')
    args = parser.parse_args()
    configure(args.j)
    root = args.output.resolve()
    archive = args.archive.resolve(strict=True)
    if (root.is_relative_to(ROOT) or root.is_relative_to(archive)
            or any((p/'.git').exists() for p in root.parents)):
        raise SystemExit('choose a fresh directory outside the repository and the archive')
    root.mkdir(parents=True,exist_ok=False)
    start = time.time()
    sizes, orders = inventory(archive)
    builder = Builder(root,args.packages,args.j)
    base = stage_base(root,include_assembly=not args.sample)
    scan(root,base)
    builder.build(base, priority=lambda n: (not n.startswith('FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8'), n),
                  limit=args.core_jobs)
    replay(builder,archive,sizes,orders,start,sample_only=args.sample)


def replay(builder,archive,sizes,orders,start,*,sample_only=False):
    root = builder.root
    order_rows(root,orders)
    shutil.copyfile(HERE/'CompactReplay.lean', file_of(root, REPLAY + 'CompactReplay'))
    shutil.copyfile(HERE/'Weights.lean', file_of(root, REPLAY + 'Weights'))
    shared = {REPLAY + 'CompactReplay':set(), REPLAY + 'OrderRows':{REPLAY + 'CompactReplay'},
              REPLAY + 'Weights':{REPLAY + 'OrderRows'}}
    scan(root,shared)
    builder.build(shared)
    trees = sample(builder,archive,sizes)
    if not sample_only:
        remaining(builder,archive,sizes,trees,start)


if __name__=='__main__':
    main()
