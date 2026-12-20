"""Recompute F1 convolution certificates without previous build or benchmark data."""
import json
from multiprocessing import get_context
import os
import pickle
import re

import emit_tile_stages as stages
from merged_enclosure import as_int, project, emit_shards
from make_full_tile import KINDS, SHARED_GROUPS
from regenerate_inputs import CACHE, SRC, LOW, HIGH, LAST
from flint import fmpz
import second_fragments
import square_fragments

# On Linux fork shares the (read-only) packed factor arrays between row jobs.
JOBS = max(1, int(os.environ.get('PHASE4A_GENERATE_JOBS', '4')))


def pool(workers=JOBS):
    return get_context('fork').Pool(workers)


def geometry(tile):
    return json.loads((CACHE / (tile+'_planes/layout.json')).read_text())


def point_sets():
    cert = json.loads((SRC.parent/'phase4a_design/certificate_tight_strips.json').read_text())
    points = {int(k): v for k,v in cert['box_rows'].items()}
    # The committed dispatch table chooses which of the two overlapping
    # rectangles handles each column. The omitted corner has an exact proof.
    source = (SRC/'BoxTileColumns.lean').read_text()
    groups = {}
    for band in (LOW, *SHARED_GROUPS, HIGH, LAST):
        tile = band.replace('Margins', 'Tile')
        start = int(re.search(r'def '+tile+r'Cols .*?if (\d+)≤k', source)[1])
        block = source.split('private def '+tile+'ColsRows', 1)[1].split('def '+tile+'Cols ', 1)[0]
        columns = re.findall(r'#\[([0-9, ]*)\]', block)
        groups[band] = {start+i: json.loads('['+v+']') for i,v in enumerate(columns) if v}
    observed = sorted((k,l) for rows in groups.values() for k,ls in rows.items() for l in ls)
    if sorted(observed+[(18,98)]) != sorted((k,l) for k,ls in points.items() for l in ls):
        raise ValueError('box dispatch and canonical rows disagree')
    return groups


def initialize():
    from make_tile_planes import materialize
    CACHE.mkdir(exist_ok=True)
    for tile, k, l, d, bits in [(LOW,40,98,36,128), (HIGH,198,132,40,192), (LAST,279,59,40,192)]:
        data = dict(kmax=k, lmax=l, degree=d, bits=bits)
        (CACHE/(tile+'_points.json')).write_text(json.dumps(data))
    with pool(min(3,JOBS)) as workers:
        workers.map(materialize, [HIGH,LAST,LOW])


def square_coefficients(task):
    k, span, first_full = task
    stop = (k+1)//2
    width, stride, count, radix, inputs, temp = square_data
    indices = range(stride*count)
    def unpack(v):
        return {i//stride*radix+i%stride:c for i,c in project(v,width,indices).items()}
    prefixes = {}
    acc = fmpz(0)
    for i in range(stop):
        acc += inputs[i]*inputs[k-i]
        if i+1 < stop and (i+1 if first_full else stop-i-1) % span == 0:
            prefixes[i+1] = unpack(acc)
    full = 2*acc + (inputs[stop]**2 if k%2 == 0 else 0)
    with (temp/str(k)).open('wb') as out:
        pickle.dump((unpack(full),prefixes),out,protocol=5)


def squares(tile, kind, n, info):
    from split_numeric_row import input_parts
    from tempfile import TemporaryDirectory
    global square_data
    folder = CACHE/(tile+'_planes')
    side = tile.replace('Margins','Tile')+kind+n
    tag = side+'Square'
    K,L,d = (info[name] for name in ('betaCap','qCap','degree'))
    stride, radix = 2*d+1, 3*d+1
    w = info['widths'][kind]
    span = 70 if tile == LAST else (32 if kind == 'Signed' else 31)
    threshold = 41 * 616 * (3*36+1) * 99
    slots = (L+1)*radix
    indices = [q*radix+j for q in range(L+1) for j in range(stride)]
    with (folder/(kind+n+'.bin')).open('rb') as f:
        plane = pickle.load(f)
    # A square needs only 2d+1 lanes per column. The squared absolute
    # coefficient sum bounds every partial product, including negative ones.
    bound = sum(abs(v) for row in plane for v in row.values())**2
    width = (bound.bit_length()+8)//8*8
    inputs = [as_int(row,width) for row in plane]
    del plane
    special = tile==HIGH and n=='P' and kind=='Signed'
    with TemporaryDirectory(dir=folder) as tmp:
        temp = folder / tmp
        square_data = (width,stride,L+1,radix,inputs,temp)
        with pool() as workers:
            workers.map(square_coefficients, [(k,span,special and k==197) for k in reversed(range(K+1))], chunksize=1)
        square_data = None
        def read(k):
            with (temp/str(k)).open('rb') as f:
                return pickle.load(f)
        def rows(out):
            for k in range(K+1):
                row,_ = read(k)
                pickle.dump(int(as_int(row,w) % (fmpz(1) << (w*slots))),out,protocol=5)
                yield row
        with (folder/(kind+n+'Squares.bin')).open('wb') as f:
            stages.rows(tag,w,rows(f))
        parts = input_parts(tile,kind,n+'Square')
        for k in range(K+1):
            if (k+1)*slots*w <= threshold:
                continue
            if special and k == 198:
                square_fragments.emit(tile,n,kind,k)
                continue
            _,partial = read(k)
            prefixes = {i:as_int(row,w) for i,row in partial.items()}
            square_fragments.emit_bounded(tile,n,kind,k,span,parts[k],tag+'Row'+str(k),
                (w,slots,indices,None),grouped=True,prefixes=prefixes,first_full=special and k==197)
        stages.square_checks(side,K,w*slots)
    print('squares',side,flush=True)


def finish_squares(tile):
    from compact_square_checks import compact, wrapper_consumers
    from bundle_tile_rows import combine
    base = tile.replace('Margins','Tile')
    consumers = wrapper_consumers()
    # P197 and the P198 sample were separate proofs before assembly.
    if tile == HIGH:
        consumers[base+'SignedPSquarePieces197'] = set()
    for kind in ('Signed','MajorJet'):
        for n in 'GP':
            compact(tile,kind,n,consumers=consumers)
    for p in SRC.glob(base+'*.lean'):
        suffix = p.stem[len(base):]
        m = re.fullmatch(r'(Signed|MajorJet)([GHPQ])(Square)?Part(\d+)',suffix)
        if m:
            kind, n, square, i = m.groups()
            if not square and n=='P':
                continue
            if tile==HIGH and kind=='Signed' and square and (
                    n=='G' and int(i)<34 or n=='P' and int(i)>=179):
                continue
        elif not re.fullmatch(r'(Signed|MajorJet)[GP]SquarePieces\d+At\d+',suffix):
            continue
        elif tile==HIGH and suffix.startswith('SignedPSquarePieces197At'):
            continue
        text = p.read_text().replace('boxRowLiteral ','boxFlatRow ')
        p.write_text('import BoxFlatRowLiteral\n'+text)
    pieces = {}
    for p in SRC.glob(base+'*SquarePieces*At*.lean'):
        root,index = p.stem.rsplit('At',1)
        if tile==HIGH and 'SignedPSquare' in root:
            continue
        pieces.setdefault(root,[]).append((int(index),p.stem))
    for root, names in pieces.items():
        combine(root+'Finish',[name for _,name in sorted(names)]+[root+'Finish'])
    if tile == LAST:
        # The terminal P input words retained the unbundled proof layout.
        from flat_row_data import rejoin_parts
        families = {}
        for p in SRC.glob(base+'*Part*.lean'):
            if re.fullmatch(base+r'(Signed|MajorJet)([GHQ]|[GP]Square)Part\d+',p.stem):
                tag,i=p.stem.rsplit('Part',1)
                families.setdefault(tag,[]).append((int(i),p))
        groups = []
        for tag, family in families.items():
            block, size = [], 0
            for i,p in sorted(family):
                # The initial signed G-square series used eight-part
                # groups until part 64, then seven until the last group.
                if tag.endswith('SignedGSquare'):
                    split = i in (*range(8,65,8), *range(71,114,7))
                else:
                    split = len(block)==8 or size+p.stat().st_size>15_500_000
                if split:
                    if len(block)>1:groups.append(block)
                    block, size = [], 0
                block.append(p.stem)
                size += p.stat().st_size
            if len(block)>1:groups.append(block)
        rejoin_parts(groups)


def all_stages(tile):
    info = geometry(tile)
    for kind in KINDS:
        if tile==LOW or kind not in ('Signed','MajorJet'):
            stages.emit(tile,kind)
        else:
            for n in 'GHPQ':
                stages.input_rows(tile,kind,n)
            for n in 'GP':
                squares(tile,kind,n,info)
    if tile!=LOW:
        finish_squares(tile)


def route(tile,kind,k):
    """Return the prefix mode and product block size of the original proof."""
    if tile==LAST and kind=='Signed' and k<=274:
        return 'short', (32 if k==274 else 64)
    if tile==HIGH:
        if 165<=k<=174 and not (k==173 and kind=='MajorJet'):
            return 'full',16
        if (kind=='Signed' and k>=97 and k!=108) or (kind=='MajorJet' and k>=151):
            return 'short', (24 if k==175 else 64)
    return None,None


def product_row(task):
    tile,kind,k,cols = task
    info = geometry(tile)
    d = info['degree'] if kind in ('Signed','MajorJet') else 0
    stride,w = 3*d+1,info['widths'][kind]
    mode,span = route(tile,kind,k) if d else (None,None)
    def direct(limit):
        mod = fmpz(1) << ((limit+1)*stride*w)
        word = 0
        for name,_,sq,rows in second_fragments.input_tables(tile,kind)[3]:
            sign = -1 if name=='PSquare' and kind=='Signed' else 1
            word += sign*sum((sq[k-i]%mod)*(rows[i]%mod) for i in range(k+1) if rows[i])%mod
        return word
    if mode:
        limit = max(cols) if mode=='short' else None
        if tile==HIGH and kind=='MajorJet' and k==173:
            # The high-only margin columns are checked by the direct proof.
            limit = 98
        word = second_fragments.emit(tile,kind,k,span,q_limit=limit,return_value=True)
        if limit is not None and max(cols)>limit:
            word = direct(max(cols))
    else:
        word = direct(max(cols))
    indices = [l*stride+j for l in cols for j in range(d+1)]
    data = project(word,w,indices)
    return k,{l:tuple(data.get(l*stride+j,0) for j in range(d+1)) for l in cols}


def output_tables(tile,rows):
    results = {}
    for kind in KINDS:
        second_fragments.input_tables.cache_clear()
        second_fragments.input_tables(tile,kind)
        jobs = [(tile,kind,k,cols) for k,cols in sorted(rows.items(),reverse=True)]
        with pool(JOBS if kind in ('Signed','MajorJet') else min(JOBS,4)) as workers:
            results[kind] = dict(workers.map(product_row,jobs,chunksize=1))
        print('products',tile,kind,flush=True)
    second_fragments.input_tables.cache_clear()
    return results


def margins(tables,rows):
    from merged_enclosure import power_bounds, bernstein_bounds
    for k,ls in sorted(rows.items()):
        for l in ls:
            def get(name):
                return tables[name][k][l]
            cs = get('Signed')
            error = get('UpperNorm')[0]-get('LowerNorm')[0]+get('Mass')[0]-sum(get('MajorJet'))
            if error<0 or (power_bounds(cs)[0]<=error and bernstein_bounds(cs)[0]<=error):
                raise ValueError(('unresolved canonical margin',k,l))
            yield k,l,cs,error


def outputs(tile,groups,tables):
    from emit_tile_outputs import emit, merge_scalar_replays
    from make_tile_points import emit as points
    from make_shared_points import generate
    info = geometry(tile)
    jets = list(margins(tables,groups[tile]))
    emit_shards(tile,info['degree'],info['precision'],info['betaCap'],info['qCap'],jets)
    routes = CACHE/'bounded-prefix-rows'
    routes.mkdir(exist_ok=True)
    for group in ([*SHARED_GROUPS] if tile==HIGH else [tile]):
        base = group.replace('Margins','TileShared' if tile==HIGH else 'Tile')
        for kind in ('Signed','MajorJet'):
            for k,cols in groups[group].items():
                mode,span = route(tile,kind,k)
                if mode=='short':
                    (routes/f'{base}{kind}Replay{k}.json').write_text(json.dumps(dict(q_limit=max(cols),span=span)))
    for kind in KINDS:
        emit(tile,kind,scalar_values=tables[kind],precomputed=True)
    points(tile)
    if tile!=LOW:
        for k in groups[tile]:
            merge_scalar_replays(tile,k)
    if tile==HIGH:
        for kind,values in tables.items():
            with (CACHE/(kind+'.pickle')).open('wb') as out:
                pickle.dump(values,out,protocol=5)
        for group in SHARED_GROUPS:
            items = list(margins(tables,groups[group]))
            (CACHE/(group+'_points.json')).write_text(json.dumps(dict(entries=[(k,l) for k,l,_,_ in items])))
            with (CACHE/'margins.pickle').open('wb') as out:
                pickle.dump((items,[]),out,protocol=5)
            generate(HIGH,group,CACHE,precomputed=True)
        # The first three checked groups used direct weights and the original
        # sign checker. Their neighbors were converted to the packed reader.
        path = SRC/'BoxMarginsShared149To198Part10.lean'
        text = path.read_text().replace('BoxPackedBernstein40','BoxBernsteinWeights40')
        path.write_text(text.replace('box_packed_bernstein_group40','box_bernstein_group40'))
        for part in (11,12):
            path = SRC/f'BoxMarginsShared149To198Part{part}.lean'
            text = path.read_text().replace('BoxPackedBernstein40','BoxJetCheck')
            path.write_text(text.replace('  apply box_packed_bernstein_group40\n',''))


def products(tile,groups):
    rows = dict(groups[tile])
    if tile==HIGH:
        for group in SHARED_GROUPS:
            for k,ls in groups[group].items():
                rows[k] = sorted(rows.get(k,[])+ls)
    outputs(tile,groups,output_tables(tile,rows))


def partitions():
    for i in range(10):
        (SRC/f'BoxPSlice{i}.lean').write_text(f'''import BoxPPartition
namespace RefinedBMV.AllNCubic.Interior
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem box_p_slice_{i} :
    BoxNorm.compactTerms (boxPSlice {i} boxPProducts) = boxPSlice {i} (boxInputP.map BoxAtom.toTerm) := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
''')


def main():
    import subprocess
    import sys
    groups = point_sets()
    partitions()
    initialize()
    for tile in (HIGH,LAST,LOW):
        all_stages(tile)
    # Once the literal layout is fixed the input and output proofs are disjoint.
    with subprocess.Popen([sys.executable,'-B','regenerate_inputs.py']) as inputs:
        for tile in (HIGH,LAST,LOW):
            products(tile,groups)
        if inputs.wait():
            raise SystemExit('Failed to regenerate physical rows')


if __name__=='__main__':
    if (SRC.parent/'lean_alln_master').exists():
        raise SystemExit('Use lean_alln_master/generate_all.sh to isolate the build')
    main()
