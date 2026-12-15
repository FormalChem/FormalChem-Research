"""Check each final F1 plane against its selected output rows, then join the scalar bounds."""
import argparse
import json
import pickle
from collections import defaultdict
from pathlib import Path
from emit_tile_stages import SRC,has_source_record,module_text,write_module
from merged_enclosure import product,as_int,project
from flint import fmpz


def emit(prefix,kind,*,physical=None,scalar_values=None,precomputed=False):
    physical=physical or prefix
    folder=SRC/".olean_box"/(physical+"_planes")
    meta=json.loads((folder/"layout.json").read_text())
    manifest=json.loads((SRC/".olean_box"/(prefix+"_points.json")).read_text())
    K,L,d=meta["betaCap"],meta["qCap"],meta["degree"]
    w=meta["widths"][kind]
    tile=prefix.replace("BoxMargins","BoxTile")
    tag=physical.replace("BoxMargins","BoxTile")+kind
    replay=tile+kind
    by_row=defaultdict(list)
    for k,l,mod,group,i in manifest["entries"]:by_row[k].append((l,mod,group,i))
    eps=kind in ("Signed","MajorJet")
    stride=3*d+1 if eps else 1
    slots=stride*(L+1)
    args=f"{tag}GSquareRows {tag}HRows {tag}PSquareRows {tag}QRows"
    if prefix==physical:
        write_module(tag+"Output",[tag+"GSquare",tag+"H",tag+"PSquare",tag+"Q","BoxTileEval"],
        [f"def {tag}Output (k : Nat) : Int := boxStageF1 ((1 <<< {w*slots} : Nat):Int) {args} k "+("true" if kind=="Signed" else "false")])
    if kind!="Signed" and scalar_values is None:
        planes={}
        for n in "GHPQ":
            with (folder/(kind+n+".bin")).open("rb") as f:planes[n]=pickle.load(f)
        old=2*d+1 if eps else 1
        inds=[l*old+j for l in range(L+1) for j in range(d+1 if eps else 1)]
        squares=[folder/(kind+n+"Squares.bin") for n in ("G","P")]
        if all(f.is_file() for f in squares):
            modulus=fmpz(1)<<(w*slots)
            tables=[]
            for file,last in zip(squares,("H","Q")):
                with file.open("rb") as f:
                    sq=[fmpz(pickle.load(f)) for _ in range(K+1)]
                right=[as_int({i//old*stride+i%old:c for i,c in r.items() if c},w) for r in planes[last]]
                points=[l*stride+j for l in range(L+1) for j in range(d+1 if eps else 1)]
                out={}
                for k in by_row:
                    word=sum(sq[i]*right[k-i] for i in range(k+1) if right[k-i]) % modulus
                    out[k]={i//stride*old+i%stride:c for i,c in project(word,w,points).items()}
                tables.append(out)
        else:
            tables=[product(planes,a,b,inds,by_row) for a,b in (("G","H"),("P","Q"))]
        del planes
    for k,ls in sorted(by_row.items()):
        imports=[tag+"Output"]
        name=replay+"Replay"+str(k)
        lines=["set_option maxHeartbeats 0","set_option maxRecDepth 40000",""]
        if kind=="Signed":
            imports.extend(sorted({m for l,m,g,i in ls}))
            # Each β row computes the two final products once, for every selected q block.
            checks=[]
            for j,(l,mod,group,i) in enumerate(ls):
                jet=f"(({group}[{i}]?.getD default).2.2)"
                checks.append(f"({l},{jet})")
            lines += [f"def {name}Payload : Array (Nat × BoxIntegerJet) := #["+ ",\n  ".join(checks)+"]",
                      f"theorem {name}_checked : ∀ i : Fin {len(ls)},",
                      f"    let p := {name}Payload[i.val]?.getD default",
                      f"    boxStageBlock {w} {slots} p.1 {stride} {d} ({tag}Output {k}) = boxUnsignedBlock {w} p.2.coeffs ∧",
                      f"      {d} < p.2.coeffs.size ∧ ∀ v ∈ p.2.coeffs.toList,",
                      f"        0 ≤ v + ((1 <<< {w}:Nat):Int)/2 ∧ v + ((1 <<< {w}:Nat):Int)/2 < ((1 <<< {w}:Nat):Int) := by decide +kernel"]
        else:
            expected=[]
            for l,mod,group,i in ls:
                if scalar_values is None:
                    v=sum(x[k].get(l*old+j,0) for x in tables for j in range(d+1 if eps else 1))
                else:
                    v=sum(scalar_values[k][l])
                expected.append(v)
            lines += [f"def {name}Cols : Array Nat := #["+ ", ".join(str(l) for l,_,_,_ in ls)+"]",
                      f"def {name}Values : Array Int := #["+ ", ".join(map(hex,expected))+"]"]
            read=(f"boxStagePrefixSum {w} {slots} l {stride} {d}" if eps else f"boxLane {w} {slots} l")
            lines += [f"theorem {name}_checked : ∀ i : Fin {len(ls)},",
                      f"    let l := {name}Cols[i.val]?.getD 0",
                      f"    {read} ({tag}Output {k}) = {name}Values[i.val]?.getD 0 := by decide +kernel"]
        short_last=(prefix=="BoxMargins199To279" and
                    (2*(max(l for l,*_ in ls)+1)<=L+1 or
                     has_source_record(SRC,"full-width-final-rows",name+".lean")))
        if precomputed and prefix=="BoxMargins199To279":
            short_last = not (kind=="MajorJet" and k==274)
        if eps and (prefix!=physical or short_last):
            from prefix_replay import emit as emit_prefix
            emit_prefix(physical,kind,k,columns=[l for l,*_ in ls],source=name,output=name,
                        source_text=module_text(imports,lines))
        elif prefix==physical and (
                (prefix=="BoxMargins149To198High" and (kind=="Signed" or (kind=="MajorJet" and k!=173)))
                or has_source_record(SRC,"direct-second-replays",name+".lean")):
            from second_fragments import emit as emit_second,link_replay
            if not precomputed:emit_second(physical,kind,k,span=16)
            link_replay(physical,kind,k,source_text=module_text(imports,lines))
        else:
            write_module(name,imports,lines)
    if kind=="Mass" and prefix==physical:
        for k,ls in sorted(by_row.items()):
            names=[tile+m+"Replay"+str(k) for m in ("UpperNorm","LowerNorm","Mass","MajorJet")]
            scalar=tile+'ScalarReplay'+str(k)
            deps=[scalar,names[3]] if (SRC/(scalar+'.lean')).is_file() else names
            imports=deps+sorted({m for _,m,_,_ in ls})
            lines=["set_option maxHeartbeats 0","set_option maxRecDepth 40000",""]
            refs=[group+f"[{i}]?.getD default" for _,_,group,i in ls]
            lines += [f"private def es : Array Int := #["+ ", ".join(f"(({r}).2.2.err)" for r in refs)+"]",
                      f"theorem {tile}Error{k}_checked : ∀ i : Fin {len(ls)},",
                      f"    let rounding := {names[0]}Values[i.val]?.getD 0-{names[1]}Values[i.val]?.getD 0",
                      f"    let tail := {names[2]}Values[i.val]?.getD 0-{names[3]}Values[i.val]?.getD 0",
                      "    0≤rounding ∧ 0≤tail ∧ rounding+tail=es[i.val]?.getD 0 := by decide +kernel"]
            write_module(tile+"Error"+str(k),imports,lines)
    print(tag,len(by_row),len(manifest["entries"]),flush=True)


def merge_scalar_replays(tile,k):
    """Bundle the three scalar convolution checks belonging to the same output row."""
    from bundle_tile_rows import combine
    from emit_tile_stages import write_text_if_changed
    base=tile.replace('BoxMargins','BoxTile')
    leaves=[base+kind+'Replay'+str(k) for kind in ('LowerNorm','UpperNorm','Mass')]
    name=base+'ScalarReplay'+str(k);cache=SRC/'.olean_box'
    paths=[SRC/(leaf+'.lean') for leaf in leaves]
    if not all(path.is_file() for path in paths):
        if not any(path.exists() for path in paths) and (SRC/(name+'.lean')).exists():return name
        raise ValueError(('partial set of scalar replay files',name))
    archive=cache/'separate-scalar-replays';archive.mkdir(exist_ok=True)
    for path in paths:
        saved=archive/path.name
        if saved.exists() and saved.read_bytes()!=path.read_bytes():raise ValueError(path)
    sites=[SRC/(base+tag+str(k)+'.lean') for tag in ('PointRow','Error')]
    edits=[]
    for site in sites:
        if not site.is_file():continue
        text=site.read_text();lines=text.splitlines(keepends=True)
        hits=[i for i,line in enumerate(lines) if line.startswith('import ') and line.split()[1] in leaves]
        if not hits and 'import '+name+'\n' in lines:continue
        if len(hits)!=len(leaves):raise ValueError(('unexpected scalar imports',site))
        save=archive/site.name
        if not save.exists():write_text_if_changed(save,text)
        for i in hits:lines[i]=''
        lines[hits[0]]='import '+name+'\n'
        edits.append((site,''.join(lines)))
    combine(name,leaves)
    for site,text in edits:write_text_if_changed(site,text)
    for path in paths:path.replace(archive/path.name)
    return name


def restore_scalar_groups(tile):
    base=tile.replace('BoxMargins','BoxTile')
    existing={int(src.stem[len(base+'ScalarReplay'):]) for src in SRC.glob(base+'ScalarReplay*.lean')}
    obj=SRC/'.olean_box';candidates={}
    if tile.startswith('BoxMarginsShared') or tile in ('BoxMargins149To198High','BoxMargins199To279'):
        manifest=json.loads((obj/(tile+'_points.json')).read_text())
        for k in {row[0] for row in manifest['entries']}-existing:
            leaves={base+kind+'Replay'+str(k) for kind in ('LowerNorm','UpperNorm','Mass')}
            if all((SRC/(n+'.lean')).is_file() and not (obj/(n+'.olean')).exists() for n in leaves):
                candidates[k]=leaves
    if candidates:
        pending=obj/'build-requests'
        protected={n for f in [*pending.glob('*.running'),*pending.glob('*.json')]
                   for n in json.loads(f.read_text())[1:]}
        new_leaves=set().union(*candidates.values());users=defaultdict(set)
        for file in SRC.glob('*.lean'):
            with file.open() as stream:
                for line in stream:
                    if line.startswith('namespace '):break
                    if line.startswith('import '+base):
                        dep=line.split()[1]
                        if dep in new_leaves:users[dep].add(file.stem)
        for k,leaves in candidates.items():
            sites={base+label+str(k) for label in ('PointRow','Error')}
            if not (leaves&protected) and all(users[n]<=sites for n in leaves):existing.add(k)
    for k in sorted(existing):merge_scalar_replays(tile,k)
    return len(existing)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument('prefix')
    p.add_argument('kind',choices=['Signed','Mass','MajorJet','LowerNorm','UpperNorm'])
    a=p.parse_args()
    if not a.prefix.isidentifier():p.error('invalid module prefix')
    emit(a.prefix,a.kind)
