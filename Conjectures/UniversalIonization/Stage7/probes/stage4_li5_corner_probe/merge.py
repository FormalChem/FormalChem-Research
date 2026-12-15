"""Run after or alongside forest.py. No external programs or GPU."""
import gzip
import json
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations

from forest import HERE, TIERS, TARGET, Q, geo, sample
from propose import candidates
from support import certify


def tiers(counts):
    return {k:counts[k] for k in TIERS}


def basic(box,grams):
    for kind in ("outer","triangle"):
        bound = geo.bound_zero_barta_q(box,outer=kind=="outer")
        if bound >= TARGET:
            return kind, bound, None
    for path,(sub,fac) in grams:
        mat = geo.gram_matrix_q(fac)
        if not (sub == sorted(set(sub)) and set(sub) <= set(range(5)) and len(sub)>=2
                and fac and all(len(row)==5 for row in fac)
                and all(mat[i][j]>0 for i,j in combinations(sub,2))):
            raise ValueError("bad Gram seed")
        bound = geo.bound_zero_barta_q(box,mat,sub)
        if bound >= TARGET:
            return "p1_gram", bound, path
    return None


def main():
    start = time.monotonic()
    roots,nodes,leaves,frontier = sample()
    # One nearest by tree depth p12 descendant as the initial field.
    seed = {p:p for p,(k,w) in leaves.items() if k=="p12"}
    inner = sorted((p for p in nodes if p not in leaves),key=len,reverse=True)
    for p in inner:
        seed[p] = min((seed[t] for t in (p+"0",p+"1") if seed.get(t)),key=len,default=None)

    @lru_cache(maxsize=256)
    def initial(path):
        if path:
            c = geo.decode_cert(leaves[path][1])
            return c["K"],c["s"],c["U"],c["V"]
        return None

    accepted = {}
    attempted = 0
    for offset in range(0,len(inner),32):
        jobs = []
        for p in inner[offset:offset+32]:
            grams = [(t,leaves[t][1]) for t in (p+"0",p+"1")
                     if t in leaves and leaves[t][0]=="p1_gram"]
            record = basic(nodes[p],grams)
            if record:
                accepted[p] = record
            else:
                jobs.append(p)
        if jobs:
            boxes = [nodes[p] for p in jobs]
            seeds = [initial(seed[p]) for p in jobs]
            for p,(dual,planes) in zip(jobs,candidates(boxes,seeds),strict=True):
                attempted += 1
                bound = certify(nodes[p],dual,planes)
                if bound is not None:
                    accepted[p] = "p12",bound,(seed[p],dual[:2],planes)
        if offset%1024 == 0:
            print(offset,len(accepted),round(time.monotonic()-start,2),flush=True)

    # Recursively replace a whole subtree iff its own box is certified.
    # Descendant merges underneath a certified ancestor are discarded.
    retained, merged = Counter(), {}
    def visit(p):
        if p in accepted:
            merged[p] = accepted[p]
            return Counter([accepted[p][0]])
        if p in leaves:
            retained[leaves[p][0]] += 1
            return Counter([leaves[p][0]])
        return visit(p+"0")+visit(p+"1")
    final = sum((visit(p) for p in roots), Counter())
    before = Counter(k for k,_ in leaves.values())
    info = dict(target=str(TARGET), frontier=frontier, roots=len(roots), nodes=len(nodes),
                original_leaves=len(leaves), internal_nodes=len(inner), original_by_tier=tiers(before),
                p12_attempts=attempted, passing_internal_by_tier=tiers(Counter(k for k,b,d in accepted.values())),
                selected_merges_by_tier=tiers(Counter(k for k,b,d in merged.values())),
                retained_original_by_tier=tiers(retained), post_merge_by_tier=tiers(final),
                post_merge_leaves=sum(final.values()), post_merge_splits=sum(final.values())-len(roots),
                merged_minimum_bound=str(min(b for k,b,d in merged.values())),
                seconds=round(time.monotonic()-start,3),cpu_s=round(time.process_time(),3))
    # Keep an independently replayable list of selected replacements.
    data = json.dumps(merged,default=str,separators=(",",":")).encode()
    (HERE/"merges.json.gz").write_bytes(gzip.compress(data,compresslevel=5,mtime=0))
    (HERE/"counts.json").write_text(json.dumps(info,indent=2)+"\n")
    print(info,flush=True)


if __name__ == "__main__":
    main()
