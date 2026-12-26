"""Generate ordinary Lean proof terms from the CC BY 4.0 v2 LJ8 data."""
from collections import Counter
from fractions import Fraction
import gzip
from itertools import permutations
import json
from math import ceil, floor
import re

from build import REPLAY, file_of
from geometry import D, EDGES, U, root_box, search

HEADER = """
@[expose] public section

-- Integer certificates adapted from the LJ8 v2 data (CC BY 4.0).
-- Exact Global Optimality and Uniqueness of the Eight-Particle
-- Three-Dimensional Lennard-Jones Cluster, doi:10.5281/zenodo.25583006.
open LJ8SoundnessKernel Pure3DLJ8 Pure3DLJ8.Replay MorseAnd2DLJ.Pilot
namespace AllNonCandidate
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

"""
END = '\nend\nend AllNonCandidate\n'
INSTANCE = dict(n=8, d=3, diameter='24827/10000', U='-396429783843/20000000000',
                r_min='9013/10000', tau='1/4', is_stationary=True, rho=None, potential_kind='lj')
COUNTS = dict(dual=4785, farkas=22, order_infeasible=19, split=3771)
RANGES = ' '.join(f'b{i}' for i in range(28))


def write(root, module, imports, body):
    path = file_of(root, module)
    path.parent.mkdir(parents=True, exist_ok=True)
    head = 'module\n\n' + ''.join(f'public import {m}\n' for m in imports) + '\n'
    path.write_text(head + HEADER + body + END)


def archive_path(archive, mask):
    return archive / 'trees' / f'{mask}.jsonl.gz'


def read_header(stream, mask):
    h = json.loads(next(stream))
    a = h['archive']
    if (h['mask'] != mask or h['instance'] != INSTANCE or a['kind'] != 'exclusion'
            or a['version'] != 1 or a['root'] != 0 or a['manifest']):
        raise ValueError(f'wrong tree header for {mask}')
    return a['node_count'], [tuple(p) for p in h['order']]


def census(archive):
    data = json.loads((archive / 'lj8_census.json').read_text())
    masks = data['other']
    if (len(set(masks)) != 1055 or len(masks) != 1055 or data['candidate'] in masks or
            any(type(m) is not int or not 0 <= m < 2**28 for m in masks) or
            {archive_path(archive,m) for m in masks} != set((archive / 'trees').glob('*.jsonl.gz'))):
        raise ValueError('census and tree inventory disagree')
    return masks


def inventory(archive):
    sizes, orders = {}, set()
    for mask in census(archive):
        with gzip.open(archive_path(archive, mask)) as stream:
            n, order = read_header(stream, mask)
            sizes[mask] = (n+1)//2
            orders.update(order)
    if sum(sizes.values()) != 4826:
        raise ValueError('wrong leaf count')
    return sizes, orders


def q(i):
    a,b = EDGES[i]
    return f'(sqDist X {a} {b})'


def row_name(i,j):
    return f'ordered_{i}_{j}'


def order_rows(root, orders):
    body = ''
    for i,j in sorted(orders):
        form = ','.join(str(int(e==i)-int(e==j)) for e in range(-1,28))
        body += f'''theorem {row_name(i,j)} {{X : Config 8}} (h : {q(j)} ≤ {q(i)}) :
    0 ≤ eval X ⟨{form}⟩ := by
  norm_num [eval]
  linarith only [h]

'''
    write(root, REPLAY + 'OrderRows', [REPLAY + 'CompactReplay'], body)


def maps(p, e):
    a,b = EDGES[e]
    return EDGES.index(tuple(sorted((p[a],p[b]))))


def witnesses(mask, order):
    # Only a single automorphism per comparison is needed. Lean checks both
    # inverse identities, graph preservation and all fixed earlier pivots.
    pivots = list(dict.fromkeys(i for i,j in order))
    earlier = {i: pivots[:k] for k,i in enumerate(pivots)}
    weak = [e for e in range(28) if mask >> e & 1]
    deg = [sum(i in EDGES[e] for e in weak) for i in range(8)]
    missing = set(order)
    found = {}
    if missing:
        for p in permutations(range(8)):
            if any(deg[i] != deg[v] for i,v in enumerate(p)):
                continue
            if not all(mask >> maps(p,e) & 1 for e in weak):
                continue
            for i,j in list(missing):
                if maps(p,i)==j and all(maps(p,k)==k for k in earlier[i]):
                    found[i,j] = p
                    missing.remove((i,j))
            if not missing:
                break
    if missing:
        raise ValueError((mask, missing))
    return pivots, found


def tree_proof(mask, order):
    pivots, found = witnesses(mask, order)
    ps = '[' + ','.join(str(EDGES[i]) for i in reversed(pivots)) + ']'
    text = f'''theorem tree{mask} : Excluded {mask} := by
  intro Y hf hs he hm
  obtain ⟨σ,h,best⟩ := chooseBest Y hm {ps}
  let X := Y ∘ σ
  have free : CollisionFree X := fun _ _ ne => hf _ _ (σ.injective.ne ne)
  have energy : ljEnergy X ≤ U8 := (Pure3DLJ6.energy_perm Y σ).le.trans he
  have root := root_box free (hs.perm σ) energy h
'''
    for n, (i,j) in enumerate(order):
        p = found[i,j]
        b = 'best' + '.1'*(len(pivots)-1-pivots.index(i))
        f = '![' + ','.join(map(str,p)) + ']'
        g = '![' + ','.join(str(p.index(k)) for k in range(8)) + ']'
        text += f'  have h{n} : {q(j)} ≤ {q(i)} := AllNonCandidate.compare h {b} {EDGES[j]} {f} {g} (by decide +kernel)\n'
    text += '  exact node0 (context X free (hs.perm σ) energy)' + ''.join(f' h{n}' for n in range(len(order)))
    return text + '\n    ' + '\n    '.join(f'(root {i} {j} (by decide))' for i,j in EDGES) + '\n'


def balanced(op, terms):
    if len(terms)==1:
        return terms[0]
    mid = len(terms)//2
    sep = '\n    ' if len(terms)>2 else ' '
    return f'({op} {balanced(op,terms[:mid])}{sep}{balanced(op,terms[mid:])})'


def signature(node, box, order):
    params = [f'(h{n} : {q(j)} ≤ {q(i)})' for n,(i,j) in enumerate(order)]
    params.extend(f'(b{i} : Range {a} {b} {q(i)})' for i,(a,b) in enumerate(box))
    groups = [' '.join(params[i:i+4]) for i in range(0,len(params),4)]
    return f'theorem node{node} {{X : Config 8}} (c : Context X)\n    ' + '\n    '.join(groups) + ' : False := '


def weighted_term(term):
    (kind, args), row, w = term
    if kind == 'tensor':
        proof = f'(tensor_ok X {args})'
    else:
        op = 'weightedSquare X' if kind == 'square' else 'weighted'
        proof = f'({op} {w} {args})'
    return proof, row, w


def sum_terms(terms):
    if len(terms) <= 85:
        return balanced('Valid.add', [t[0] for t in terms])
    groups = []
    while len(terms)>65:
        chunk, terms = terms[:56], terms[56:]
        row = [0]*435
        for _, r, w in chunk:
            for k,z in r.items():
                row[k] += z*w
        proof = balanced('Valid.add', [t[0] for t in chunk])
        # Use constructors to avoid overloaded notation on intermediate rows.
        entries = [f'Int.ofNat {x}' if x >= 0 else f'Int.negSucc {-1-x}' for x in row]
        row = '[' + ','.join(entries) + ']'
        groups.append(f'(checkpoint {row} {proof} (by decide +kernel))')
    groups.append(balanced('Valid.add', [t[0] for t in terms]))
    return balanced('Valid.add',groups)


def mark_unused(text):
    head, body = text.split(' : False := ',1)
    used = set(re.findall(r'\b(?:h[0-9]+|b[0-9]+|c)\b',body))
    return re.sub(r'\b(?:h[0-9]+|b[0-9]+|c)\b',
                  lambda m: m[0] if m[0] in used else '_'+m[0], head) + ' : False := ' + body


def leaf(mask, box, order, row):
    node = row['node']
    text = signature(node['node_id'],box,order)
    if node['kind']=='order_infeasible':
        for n,(i,j) in enumerate(order):
            if box[i][1] < box[j][0]:
                return text + f'\n  impossible h{n} b{i} b{j} (by decide +kernel)\n\n', 0
        raise ValueError('consistent order')
    cert = row['certificate']
    if (node['kind'] not in ('dual','farkas') or cert['farkas'] is not (node['kind']=='farkas')
            or node['certificate'] != str(node['node_id']) or
            row['model'] != dict(order_rlt=True,rank_cuts=[],sdp=True)):
        raise ValueError('wrong leaf')
    terms, v, scalars, _ = search(mask, box, order, cert)
    terms = [weighted_term(t) for t in terms]
    text += 'by\n'
    for n,(i,j) in enumerate(order):
        if any(f'(o{n})' in t for t,_,_ in terms):
            text += f'  have o{n} := {row_name(i,j)} h{n}\n'
    text += '  have hg := ' + sum_terms(terms) + '\n'
    for k,((i,j),(c,x,y,cuts)) in enumerate(zip(EDGES,scalars,strict=True)):
        text += f'  have s{k} := scalar ⟨{c},{x},{y},{U},{v}⟩ {cuts} (c.free {i} {j} (by decide)) b{k} (by decide +kernel)\n'
    text += '  exact finish c hg ' + ' '.join(f's{i}' for i in range(28)) + ' (by decide +kernel)\n\n'
    return text, len(terms)


def generate_tree(root, archive, mask):
    imports = [REPLAY + 'Weights']
    base = f'{REPLAY}Tree{mask}'
    counts = Counter()
    seen = set()
    parts = []
    batch, weight = [], 0
    chunks = []
    def flush():
        nonlocal weight
        if batch:
            name = f'{base}.Part{len(parts)}'
            parts.append((name,weight))
            write(root, name, imports, f'namespace M{mask}\n\n' + ''.join(batch) + f'end M{mask}\n')
            batch.clear()
            weight = 0

    with gzip.open(archive_path(archive, mask)) as stream:
        size, order = read_header(stream,mask)
        args = 'c' + ''.join(f' h{k}' for k in range(len(order))) + ' ' + RANGES
        def visit(index, box, depth):
            nonlocal weight
            row = json.loads(next(stream))
            node = row['node']
            if node['node_id'] != index or index in seen or not 0 <= index < size:
                raise ValueError('invalid node')
            seen.add(index)
            counts[node['kind']] += 1
            if node['kind'] == 'split':
                i = node['split_edge']
                a,b = box[i]
                t = Fraction(node['split_value'])*D
                if not a < t < b:
                    raise ValueError('bad split')
                l,h = floor(t),ceil(t)
                left,right = node['children']
                lhs = visit(left,box[:i]+((a,h),)+box[i+1:],depth+1)
                rhs = visit(right,box[:i]+((l,b),)+box[i+1:],depth+1)
                term = f'(Or.elim (overlap {l} {h} (by decide) b{i})\n    (fun b{i} => {lhs})\n    (fun b{i} => {rhs}))'
                if depth%4:
                    return term
                chunks.append(signature(index,box,order)+'\n  '+term+'\n\n')
            else:
                proof, cost = leaf(mask,box,order,row)
                if weight + cost > 700 or len(batch)>=8:
                    flush()
                batch.append(mark_unused(proof))
                weight += cost
            return f'(node{index} {args})'

        visit(0,root_box(mask),0)
        if len(seen)!=size or next(stream,None) is not None:
            raise ValueError('tree coverage mismatch')
        if parts:
            flush()
    body = f'namespace M{mask}\n\n' + ''.join(batch+chunks) + tree_proof(mask,order) + f'end M{mask}\n'
    write(root, base, [m for m,w in parts] or imports, body)
    return dict(mask=mask, counts=dict(counts), parts=parts, root=base, weight=weight)


def assemble(root, masks):
    """One membership proof per batch, then a balanced union of batches."""
    groups = [masks[i:i+40] for i in range(0,len(masks),40)]
    imports, proofs = [], []
    for k, group in enumerate(groups):
        name = f'{REPLAY}Batch{k}'
        proof = 'AllNonCandidate.empty'
        for m in reversed(group):
            proof = f'(AllNonCandidate.cons M{m}.tree{m}\n    {proof})'
        write(root,name,[f'{REPLAY}Tree{m}' for m in group],
              f'theorem batch{k} : Excludes {group} :=\n  {proof}\n')
        imports.append(name)
        proofs.append(f'batch{k}')
    label = f'all_{len(masks)}_non_candidate_excluded'
    body = f'''def nonCandidateMasks : List ℕ := {masks}

theorem excluded_of_hasMask : Excludes nonCandidateMasks :=
  {balanced('AllNonCandidate.append',proofs)}

theorem {label} :
    ∀ m ∈ nonCandidateMasks, ∀ X : Config 8,
      CollisionFree X → Stationary X → ljEnergy X ≤ U8 → weakMask X = m → False := by
  intro m hm X hf hs he h
  apply excluded_of_hasMask m hm X hf hs he
  rw [← h]
  exact has_weakMask X
'''
    write(root,REPLAY + 'AllNonCandidate',imports,body)
    return imports
