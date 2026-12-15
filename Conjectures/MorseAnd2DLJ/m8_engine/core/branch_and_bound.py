"""Best-bound exclusion search and streaming, solver-free tree replay."""

from dataclasses import asdict, dataclass, field
from fractions import Fraction as F
import gzip
from hashlib import sha256
import heapq
from io import BytesIO
import json
from math import comb
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from .census import canonical, deletion_bound
from .relaxation_sdp import (OrderInfeasible, _lift_indices, _tensor_entries, check_order,
                             initial_box, make_model, order_chain, replay_certificate,
                             solve, spectral_cuts)
from .schema import (CertArchiveSpec, CertNode, InstanceSpec, assert_dyadic,
                     assert_no_clarabel, tensor_denom)


def _dyadic_between(lo, hi, target):
    if not lo < hi:
        return None
    candidate = F(float(min(hi, max(lo, target))))
    if lo < candidate < hi:
        return candidate
    import math

    middle = float((lo + hi)/2)
    for value in (middle, math.nextafter(middle, float("inf")),
                  math.nextafter(middle, -float("inf"))):
        candidate = F(value)
        if lo < candidate < hi:
            return candidate
    return None


def k_choose_split(model, primal):
    """Score how much each edge's lift repairs negative tensor directions."""
    import numpy as np

    lo, hi = np.asarray(model.box, dtype=float).T
    q = np.clip(primal[:len(lo)], lo, hi) if primal is not None else (lo + hi)/2
    widths = hi-lo
    score = widths.copy()
    if primal is not None:
        d, n = model.instance.d, model.instance.n
        m = len(q)
        pairs = tuple(_lift_indices(m))
        li, lj = zip(*pairs)
        lift = np.asarray([primal[k] for k in model.variables["W"]]) - q[list(li)]*q[list(lj)]
        exact = q[list(li)]*q[list(lj)]
        terms = _tensor_entries(d,n)
        matrix = np.zeros((m,m))
        for (i,j), coeff in zip(pairs,terms):
            matrix[i,j] = matrix[j,i] = sum(a*exact[k] for k,a in coeff)/tensor_denom(d)
        eig, vec = np.linalg.eigh(matrix)
        repair = np.zeros(m)
        for r in np.flatnonzero(eig < -1e-6):
            direction = vec[:,r]
            coef = np.zeros(len(pairs))
            for (i,j), expr in zip(pairs,terms):
                weight = (1+(i != j))*direction[i]*direction[j]/tensor_denom(d)
                for k,a in expr:
                    coef[k] += weight*a
            contributions = np.zeros(m)
            for (i,j), value in zip(pairs,coef*lift):
                if i == j:
                    contributions[i] += value
                else:
                    contributions[i] += value/2
                    contributions[j] += value/2
            repair += -eig[r]*np.maximum(0.,contributions)
        score = .01*widths + repair
        for (i,j), value in zip(pairs,np.abs(lift)):
            score[i] += .04*value/m
            if i != j:
                score[j] += .04*value/m
    for e in sorted(range(len(q)), key=lambda i: (-score[i], -widths[i], i)):
        a,b = model.box[e]
        value = F(float(np.clip(q[e],lo[e]+.18*widths[e],hi[e]-.18*widths[e])))
        cut = _dyadic_between(a,b,value)
        if cut is not None:
            assert_dyadic(cut)
            return e,cut
    return None


def _children(box, edge, cut):
    lo,hi = box[edge]
    if not lo < cut < hi:
        raise ValueError("split does not lie in parent interval")
    left = box[:edge]+((lo,cut),)+box[edge+1:]
    right = box[:edge]+((cut,hi),)+box[edge+1:]
    return left,right


def _invalid_order(box, order):
    return any(lo > hi for lo,hi in box) or any(box[i][1] < box[j][0] for i,j in order)


def _instance_json(instance):
    return {key:str(value) if isinstance(value,F) else value
            for key,value in asdict(instance).items()}


def _read_instance(record):
    values = record.copy()
    for name in ("rho","U","tau","r_min","diameter"):
        if values[name] is not None:
            values[name] = F(values[name])
    if type(values["is_stationary"]) is not bool:
        raise ValueError("invalid instance stationarity")
    return InstanceSpec(**values)


@dataclass(slots=True)
class SearchState:
    instance: InstanceSpec
    mask: int
    order: tuple
    frontier: list = field(default_factory=list)
    nodes: dict = field(default_factory=dict)
    next_id: int = 1

    @classmethod
    def start(cls, instance, mask, *, symmetry=True):
        order = order_chain(instance.n,mask) if symmetry else ()
        return cls(instance,mask,order,[(F(-comb(instance.n,2)),0,initial_box(instance,mask),(),None)])

    def checkpoint(self):
        return {"instance":_instance_json(self.instance),"mask":self.mask,"order":self.order,
                "frontier":[[str(bound),i,[[str(lo),str(hi)] for lo,hi in box],cuts,
                             None if split is None else [split[0],str(split[1])]]
                            for bound,i,box,cuts,split in self.frontier],
                "nodes":self.nodes,"next_id":self.next_id}

    @classmethod
    def restore(cls, record):
        state = cls(_read_instance(record["instance"]),record["mask"],
                    tuple(map(tuple,record["order"])),
                    [(F(a),i,tuple((F(lo),F(hi)) for lo,hi in box),tuple(cuts),
                      None if split is None else (split[0],F(split[1])))
                     for a,i,box,cuts,split in record["frontier"]],
                    {int(i):row for i,row in record["nodes"].items()},record["next_id"])
        check_order(state.instance.n,state.mask,state.order)
        heapq.heapify(state.frontier)
        return state

    def save(self, path):
        path = Path(path)
        with TemporaryDirectory(dir=path.parent) as temporary:
            checkpoint = Path(temporary) / "checkpoint.gz"
            with gzip.open(checkpoint,"wt",encoding="utf-8") as out:
                json.dump(self.checkpoint(),out,separators=(",",":"))
            os.replace(checkpoint,path)

    @classmethod
    def load(cls, path):
        with gzip.open(path,"rt",encoding="utf-8") as source:
            return cls.restore(json.load(source))


def _leaf(node_id,result,options,U):
    cert = result.certificate
    if cert is None or (not cert["farkas"] and result.lower <= U):
        return None
    kind = "farkas" if cert["farkas"] else "dual"
    return {"node":CertNode(node_id,kind,certificate=str(node_id)).to_json(),
            "certificate":cert,"model":options}


def _solve_node(state, box, cuts, *, lp, order_rlt, seconds):
    options = {"sdp":not lp,"order_rlt":order_rlt,"rank_cuts":cuts}
    model = make_model(state.instance,state.mask,box,is_stationary=state.instance.is_stationary,
                       order=state.order,**options)
    result = solve(model,seconds=seconds)
    return model,result,options


def branch_and_bound(state, *, max_nodes=500, seconds_per_node=3, root_lp=True,
                     root_spectral_rounds=4, time_limit=None):
    """Advance a checkpoint. Only exact duals can remove a feasible box."""
    if max_nodes < 0 or seconds_per_node <= 0 or root_spectral_rounds < 0:
        raise ValueError("invalid exclusion budget")
    deadline = float("inf") if time_limit is None else monotonic()+time_limit
    processed = 0
    while state.frontier and processed < max_nodes and monotonic() < deadline:
        item = heapq.heappop(state.frontier)
        inherited,node_id,box,cuts,split = item
        processed += 1
        if _invalid_order(box,state.order):
            state.nodes[node_id] = {"node":CertNode(node_id,"order_infeasible").to_json()}
            continue
        budget = min(seconds_per_node, deadline-monotonic())
        try:
            lower = inherited
            if split is None:
                if node_id == 0 and root_lp:
                    _,root,options = _solve_node(state,box,(),lp=True,order_rlt=False,seconds=budget)
                    leaf = _leaf(node_id,root,options,state.instance.U)
                    if leaf is not None:
                        state.nodes[node_id] = leaf
                        continue
                if monotonic() >= deadline:
                    heapq.heappush(state.frontier,item)
                    break
                model,result,options = _solve_node(state,box,cuts,lp=False,order_rlt=True,
                                                    seconds=min(budget,deadline-monotonic()))
                leaf = _leaf(node_id,result,options,state.instance.U)
                for _ in range(root_spectral_rounds if node_id == 0 else 0):
                    if leaf is not None or monotonic() >= deadline:
                        break
                    proposed = tuple(c for c in spectral_cuts(model,result.primal) if c not in cuts)
                    if not proposed:
                        break
                    cuts = tuple(cuts)+proposed
                    model,result,options = _solve_node(state,box,cuts,lp=False,order_rlt=True,
                                                        seconds=min(budget,deadline-monotonic()))
                    leaf = _leaf(node_id,result,options,state.instance.U)
                if leaf is not None:
                    state.nodes[node_id] = leaf
                    continue
                if result.lower is not None:
                    lower = max(inherited,result.lower)
                split = k_choose_split(model,result.primal)
                if split is None:
                    heapq.heappush(state.frontier,(lower,node_id,box,cuts,None))
                    break
                # Compare the solved box with all other pending bounds before
                # expanding it. The saved proposal makes resume solver-free.
                if node_id and state.frontier and lower > state.frontier[0][0]:
                    heapq.heappush(state.frontier,(lower,node_id,box,cuts,split))
                    continue
            e,cut = split
            ids = state.next_id,state.next_id+1
            children = _children(box,e,cut)
            state.nodes[node_id] = {"node":CertNode(node_id,"split",ids,e,cut).to_json()}
            state.next_id += 2
            for i,child in zip(ids,children):
                heapq.heappush(state.frontier,(lower,i,child,cuts,None))
        except BaseException:
            heapq.heappush(state.frontier,item)
            raise
    return state


def write_exclusion_tree(state, destination):
    if state.frontier or set(state.nodes) != set(range(state.next_id)):
        raise ValueError("tree still has unfinished boxes")
    with gzip.GzipFile(fileobj=destination, mode="wb", filename="",mtime=0) as out:
        header = {"instance":_instance_json(state.instance),"mask":state.mask,"order":state.order,
                  "archive":CertArchiveSpec("exclusion",0,len(state.nodes)).to_json()}

        def emit(row):
            out.write(json.dumps(row,separators=(",",":"),sort_keys=True).encode()+b"\n")

        emit(header)
        stack = [0]
        while stack:
            row = state.nodes[stack.pop()]
            emit(row)
            node = CertNode.from_json(row["node"])
            if node.children:
                stack.extend(reversed(node.children))


def _verify_stream(source, instance, mask):
    with gzip.GzipFile(fileobj=source,mode="rb") as data:
        header = json.loads(data.readline())
        archive = CertArchiveSpec.from_json(header["archive"])
        actual = _read_instance(header["instance"])
        if (instance != actual or header["mask"] != mask or archive.version != 1 or
                archive.kind != "exclusion" or archive.root != 0 or archive.manifest):
            raise ValueError("exclusion archive does not match requested instance and mask")
        order = tuple(map(tuple,header["order"]))
        check_order(instance.n,mask,order)
        stack = [(0,initial_box(instance,mask))]
        counts = {"split":0,"dual":0,"farkas":0,"order_infeasible":0,"psd_leaves":0}
        visited = set()
        for line in data:
            row = json.loads(line)
            node = CertNode.from_json(row["node"])
            if not stack:
                raise ValueError("unexpected trailing exclusion records")
            expected,box = stack.pop()
            if node.node_id != expected or expected in visited or not 0 <= expected < archive.node_count:
                raise ValueError("invalid or duplicate exclusion node")
            visited.add(expected)
            if node.kind == "split":
                if (not 0 <= node.split_edge < len(box) or node.children[0] >= node.children[1]
                        or node.children[0] <= expected or node.certificate is not None):
                    raise ValueError("invalid split node")
                children = _children(box,node.split_edge,node.split_value)
                stack.extend(reversed(tuple(zip(node.children,children))))
            elif node.kind == "order_infeasible":
                if not _invalid_order(box,order) or node.certificate is not None:
                    raise ValueError("box is compatible with its recorded order")
            elif node.kind in ("dual","farkas"):
                if node.certificate != str(node.node_id):
                    raise ValueError("invalid dual certificate reference")
                opts = row["model"]
                if set(opts) != {"sdp","order_rlt","rank_cuts"} or any(
                        type(opts[key]) is not bool for key in ("sdp","order_rlt")):
                    raise ValueError("invalid exclusion model")
                model = make_model(instance,mask,box,is_stationary=instance.is_stationary,order=order,
                                   **opts)
                cert = row["certificate"]
                if cert["farkas"] is not (node.kind == "farkas"):
                    raise ValueError("dual kind does not match its leaf")
                value = replay_certificate(model,cert)
                if node.kind == "dual" and value <= instance.U:
                    raise ValueError("dual energy bound is below the exclusion threshold")
                counts["psd_leaves"] += int(any(any(any(v) for v in block) for block in cert["factors"]))
            else:
                raise ValueError("unsupported exclusion leaf")
            counts[node.kind] += 1
        if stack or len(visited) != archive.node_count:
            raise ValueError("incomplete exclusion archive")
        return counts | {"nodes":len(visited),"failures":0}


def verify_exclusion_tree(source, instance: InstanceSpec, mask: int, *, digest=None):
    assert_no_clarabel()
    if isinstance(source,(str,Path)):
        with Path(source).open("rb") as stream:
            return verify_exclusion_tree(stream,instance,mask,digest=digest)
    if digest is not None:
        h = sha256()
        start = source.tell()
        for block in iter(lambda:source.read(1<<20), b""):
            h.update(block)
        if h.hexdigest() != digest:
            raise ValueError("archive SHA-256 does not match manifest")
        source.seek(start)
    result = _verify_stream(source,instance,mask)
    assert_no_clarabel()
    return result


def exclude_graphs(instance, graphs, subcluster_bounds, *, candidates=(), output_dir=None,
                   states=None, max_nodes=500, seconds_per_node=3, root_lp=True, time_limit=None):
    """Apply vertex deletion, LP, SDP and B&B to each noncandidate graph."""
    output = None if output_dir is None else Path(output_dir)
    if output is not None:
        output.mkdir(parents=True,exist_ok=True)
    states = {} if states is None else states
    result = {}
    manifest = {}
    for mask,aut_order in graphs:
        if canonical(instance.n,mask) != (mask,aut_order):
            raise ValueError("invalid canonical graph or automorphism order")
        if mask in candidates:
            continue
        deletion = deletion_bound(instance.n,mask,instance.tau,subcluster_bounds,aut_order=aut_order)
        if deletion is not None and deletion.certified_lower_bound > instance.U:
            result[mask] = deletion
            continue
        state = states.get(mask)
        if state is None:
            checkpoint = output / f"{mask}.checkpoint.gz" if output is not None else None
            state = SearchState.load(checkpoint) if checkpoint is not None and checkpoint.exists() else (
                SearchState.start(instance,mask))
            states[mask] = state
        if state.instance != instance or state.mask != mask:
            raise ValueError("checkpoint belongs to another exclusion problem")
        branch_and_bound(state,max_nodes=max_nodes,seconds_per_node=seconds_per_node,
                         root_lp=root_lp,time_limit=time_limit)
        if state.frontier:
            if output is not None:
                state.save(output / f"{mask}.checkpoint.gz")
            result[mask] = state
            continue
        name = f"{mask}.json.gz"
        if output is None:
            data = BytesIO()
            write_exclusion_tree(state,data)
            result[mask] = data.getvalue()
            manifest[name] = sha256(result[mask]).hexdigest()
        else:
            with TemporaryDirectory(dir=output) as directory:
                target = Path(directory) / name
                with target.open("wb") as data:
                    write_exclusion_tree(state,data)
                with target.open("rb") as data:
                    h = sha256()
                    for block in iter(lambda:data.read(1<<20),b""):
                        h.update(block)
                    manifest[name] = h.hexdigest()
                os.replace(target,output/name)
            state.save(output / f"{mask}.checkpoint.gz")
            result[mask] = output/name
    if output is not None:
        with TemporaryDirectory(dir=output) as directory:
            inventory = Path(directory)/"manifest.json"
            inventory.write_text(json.dumps({"algorithm":"sha256","archives":manifest},sort_keys=True,indent=2)+"\n",encoding="utf-8")
            os.replace(inventory,output/"manifest.json")
    return result,manifest
