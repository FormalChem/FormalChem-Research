"""Physical-row proof layout of the three Phase4ABox rectangles."""
import json
from collections import defaultdict
import re

import bundle_tile_rows as bundles
import compact_input_checks as checks
import fast_column_inputs as columns
from emit_tile_stages import SRC
from make_full_tile import prepare
from make_tile_source_rows import emit as emit_rows
from combine_factor_links import group_p

LOW = 'BoxMargins18To40'
HIGH = 'BoxMargins149To198High'
LAST = 'BoxMargins199To279'
ROOT = 'BoxTile149To198High'
CACHE = SRC / '.olean_box'


def source_rows(tile):
    if tile == LOW:
        emit_rows(tile, 'H', [40], local=True, sample=True)
    if tile == LAST:
        emit_rows(tile, 'P', [279], local=True, sample=True)
        layouts = {}
        for n in 'GHP':
            for r in bundles.ranges(279, n):
                k = r.start
                if k <= (277 if n == 'P' else 276):
                    layouts[f'BoxTile199To279Certified{n}{k}Numbers'] = dict(
                        separate_files=n == 'P' and k in (272, 273, 275, 276, 277),
                        bit_fields=k != 277)
        (CACHE / 'terminal-input-layouts.json').write_text(json.dumps(layouts))
    prepare(tile, 'sources')
    first, stop, width = {LOW: (2, 41, 4), HIGH: (0, 196, 2), LAST: (0, 279, 4)}[tile]
    group_p(tile, first, stop, width, [])
    if tile == LAST:
        q = SRC/'BoxTile199To279QSupport.lean'
        q.write_text(q.read_text().replace(':= by revert i; decide +kernel',
            ':= by\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert i <;> decide +kernel'))


def options(n, i):
    # Reproduce the original mix of direct, streaming and bit-based checks.
    if n == 'P':
        direct = 192 <= i <= 195
        linear = False
        stream = i in (188, 190)
        masked = i >= 36 and i != 188
        bit_norm = 24 <= i <= 191 or i == 196
    else:
        direct = 194 <= i <= 197
        linear = i in (32, 33)
        stream = i in (62, 63)
        masked = i >= 36 and not stream
        bit_norm = i >= 24 and not (direct or linear or stream)
    signed = 'direct' if direct else 'linear' if linear else 'stream' if stream else 'bit'
    return dict(signed=signed, masked=masked, bit_norm=bit_norm,
                packed_total=not (n == 'P' and i in (194, 195) or n == 'H' and i in (196, 197)))


def high_group(task):
    n, rows = task
    k = rows.start
    # The two outermost P rows have their own grid and column replays.
    if n == 'P' and k >= 197:
        return
    head = f'{ROOT}Certified{n}{k}Numbers'
    if n == 'P' and k == 195:
        import raw_grid_replay
        rec = f'{ROOT}SourcePRow{k}'
        raw_grid_replay.emit(HIGH, n, k, rec, head+'Inputs')
        columns.emit(HIGH, n, k, **options(n, k))
    else:
        columns.configure_group(HIGH, n, rows, options=options)
    chain = []
    for i in rows:
        rec = f'{ROOT}Source{n}Row{i}'
        alias = head if len(rows) == 1 else f'{ROOT}Column{n}Row{i}Numbers'
        if n != 'P' and i not in (196, 197) or n == 'P' and i == 192:
            checks.compact(HIGH, n, i, alias)
        if n != 'P' or i not in (193, 194, 195):
            columns.combine_headers(HIGH, n, i, bit_norm=options(n, i)['bit_norm'])
        if n == 'P':
            p_norm(rec)
            for mode, flag in [('Signed','false'),('Major','true')]:
                path = SRC/(rec+'Grid'+mode+'Pack.lean')
                expr = rec+'Raw '+flag
                path.write_text(path.read_text().replace(expr+'+', '('+expr+')+'))
        # Earlier proofs imported the rounding lemma before the row headers.
        for mode in ('Signed', 'Major'):
            path = SRC / (rec+'Column'+mode+'.lean')
            lines = path.read_text().splitlines(keepends=True)
            front = []
            if n == 'P' or i >= 64:
                front = ['BoxBitStream','BoxMaskedColumns']
            if n == 'P':
                front += ['BoxListColumns','BoxStreamingColumn','BoxPackedTotal']
            elif i in (196,197):
                front += ['BoxPackedTotal']
            for module in reversed(front):
                line = 'import '+module+'\n'
                if line in lines:
                    lines.remove(line)
                    lines.insert(0,line)
            path.write_text(''.join(lines))
        bundled = (i <= 193 and i not in (32, 33) or i == 198) if n != 'P' else (i <= 189 or i in (191, 196))
        if bundled:
            users = defaultdict(set)
            for mode in ('Signed', 'Major'):
                for caller in (rec+'Column'+mode, rec+'Grid'+mode+'Pack'):
                    with (SRC/(caller+'.lean')).open() as source:
                        for line in source:
                            if not line.startswith('import '):
                                break
                            users[line.split()[1]].add(caller)
            if not checks.group_grid_columns(rec, n, users):
                raise ValueError('incomplete grid for '+rec)
        if n == 'P' and i == 193:
            from compact_columns import merge_literals
            for mode in ('Signed', 'Major'):
                merge_literals(HIGH, n, i, mode)
        chain += [rec+'NormFromWord', alias]
    exceptions = {'G': (196,), 'H': (194, 196), 'P': (194, 195)}
    if k not in exceptions[n]:
        if chain[-1] != head:
            chain.append(head)
        bundles.combine(head, chain)


def p_norm(rec):
    # The P-factor proofs predate the explicit "change" in norm_from_word.
    path = SRC/(rec+'NormFromWord.lean')
    path.write_text(re.sub(r'  · change [^\n]+\n    rw \[box_norm_with_columns',
                           '  · rw [box_norm_with_columns',path.read_text()))


def outer_inputs():
    from link_row_field import bind
    from norm_from_word import emit as norms
    import raw_grid_replay
    import material_column_replay
    for k, module in [(197, raw_grid_replay), (198, material_column_replay)]:
        base = f'{ROOT}CertifiedP{k}Numbers'
        rec = f'{ROOT}SourcePRow{k}'
        signed, norm, major = module.emit(HIGH, 'P', k, rec, base+'Inputs')
        checked = bind(HIGH, 'P', k, 'signed', signed)
        if k == 198:
            norm = norms(HIGH, 'P', k, rec, checked, rec+'Numbers_signed')
            p_norm(rec)
        else:
            from direct_grid_checks import replace_blocks
            replace_blocks(HIGH, 'P', 197, 'Signed', [32])
        bind(HIGH, 'P', k, 'norms', norm)
        bind(HIGH, 'P', k, 'major', major)


def high_inputs(pool):
    jobs = [(n, r) for n in 'GHP' for r in bundles.ranges(198, n)]
    pool.map(high_group, jobs, chunksize=3)
    outer_inputs()


def main():
    from multiprocessing import get_context
    import os
    workers = max(1, min(8, int(os.environ.get('PHASE4A_GENERATE_JOBS', '4'))))
    # Each rectangle has disjoint row modules. The common matrices shared by
    # the two 192-bit rectangles are emitted before forking those jobs.
    from make_upper_matrix import make
    for n in 'GP':
        make(n, 192)
    with get_context('fork').Pool(min(workers, 3)) as pool:
        pool.map(source_rows, [LAST,HIGH,LOW])
    with get_context('fork').Pool(workers) as pool:
        high_inputs(pool)


if __name__ == '__main__':
    if (SRC.parent/'lean_alln_master').exists():
        raise SystemExit('Use lean_alln_master/generate_all.sh to isolate the build')
    main()
