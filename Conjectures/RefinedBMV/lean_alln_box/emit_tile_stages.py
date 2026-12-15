"""Emit reusable packed inputs and square-row checkpoints under a bounded source size."""
import argparse
import json
import pickle
from pathlib import Path
from tempfile import TemporaryDirectory
from merged_enclosure import as_int, project

SRC=Path(__file__).resolve().parent


def find_source_record(src, archive, filename):
    """Locate an existing local or cold record for reading."""
    cache = src / ".olean_box"
    local = cache / archive / filename
    if local.is_file():
        return local
    records = cache / "unbundled-source-records"
    if records.is_symlink():
        cold = records.resolve().parent / archive / filename
        if cold.is_file():
            return cold
    return None


def has_source_record(src, archive, filename):
    return find_source_record(src, archive, filename) is not None


def module_text(imports,body):
    return "\n".join([*("import "+m for m in imports),"","namespace RefinedBMV.AllNCubic.Interior","",
                   *body,"","end RefinedBMV.AllNCubic.Interior",""])


def write_text_if_changed(target,out):
    if not target.exists() or target.read_text()!=out:
        cache=SRC/".olean_box"
        cache.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=cache) as folder:
            staged=Path(folder)/target.name
            staged.write_text(out)
            if target.is_file():staged.chmod(target.stat().st_mode)
            staged.replace(target)


def write_module(name,imports,body):
    write_text_if_changed(SRC/(name+".lean"),module_text(imports,body))


def rows(tag,width,data):
    modules=[]
    declarations=[]
    names=[]
    size=0
    def flush():
        name=tag+"Part"+str(len(modules))
        write_module(name,["BoxRowLiteral"],declarations)
        modules.append(name)
        declarations.clear()
    for k,entries in enumerate(data):
        n=tag+"Row"+str(k)
        payload=",".join(f"{j}:{v}" for j,v in sorted(entries.items()) if v)
        line=f'def {n} : Int := boxRowLiteral {width} "{payload}"'
        if declarations and size+len(line)>2200000:
            flush()
            size=0
        names.append(n)
        declarations.append(line)
        size+=len(line)+1
    if declarations:flush()
    write_module(tag,modules,[f"def {tag}Rows : Array Int := #["+ ", ".join(names)+"]"])


def input_rows(prefix,kind,factor):
    folder=SRC/".olean_box"/(prefix+"_planes")
    meta=json.loads((folder/"layout.json").read_text())
    d=meta["degree"];eps=kind in ("Signed","MajorJet")
    old=2*d+1 if eps else 1
    stride=3*d+1 if eps else 1
    with (folder/(kind+factor+".bin")).open("rb") as f:rr=pickle.load(f)
    packed=[{i//old*stride+i%old:c for i,c in r.items() if c} for r in rr]
    tag=prefix.replace("BoxMargins","BoxTile")+kind+factor
    rows(tag,meta["widths"][kind],packed)
    return packed

def square_checks(name,K,digits):
    sq=name+"Square"
    for start in range(0,K+1,8):
        group=sq+"Check"+str(start//8)
        imports=[name,sq,"BoxStageData"]
        body=["set_option maxRecDepth 40000","set_option maxHeartbeats 0","",
              f"private def m : Int := (1 <<< {digits} : Nat)",""]
        for i in range(start,min(K+1,start+8)):
            measured=sq+"Sample"+str(i)
            proof="by decide +kernel"
            if not (SRC/(measured+".lean")).exists():measured=sq+"Pieces"+str(i)
            if (SRC/(measured+".lean")).exists():
                imports.append(measured)
                proof=measured+"_checked"
            elif (SRC/(sq+"Pieces"+str(i)+"Numbers.lean")).exists():
                numeric=sq+"Pieces"+str(i)+"Numbers"
                if "BoxPlainSquareSound" not in imports:imports.append("BoxPlainSquareSound")
                imports.append(numeric)
                proof=(f"box_square_part_finish m {name}Rows {i} (boxPlainSquareSlice {name}Rows {i} 0 {(i+1)//2}) "
                       f"_ (box_plain_square_mod ..) {sq}Pieces{i}_finish")
            body += [f"theorem {group}_{i} : ({sq}Rows[{i}]?.getD 0)%m =",
                     f"    boxSquareRow m {name}Rows {i} := {proof}",""]
        write_module(group,imports,body)


def emit(prefix,kind):
    folder=SRC/".olean_box"/(prefix+"_planes")
    meta=json.loads((folder/"layout.json").read_text())
    K,L,d=meta["betaCap"],meta["qCap"],meta["degree"]
    width=meta["widths"][kind]
    eps=kind in ("Signed","MajorJet")
    old=2*d+1 if eps else 1
    stride=3*d+1 if eps else 1
    modulus=1<<(width*stride*(L+1))
    tag=prefix.replace("BoxMargins","BoxTile")+kind
    for factor in "GHPQ":
        packed=input_rows(prefix,kind,factor)
        name=tag+factor
        if factor not in ("G","P"):continue
        inputs=[as_int(r,width) for r in packed]
        indices=[l*stride+j for l in range(L+1) for j in range(2*d+1 if eps else 1)]
        def square_rows(stream):
            for k in range(K+1):
                word=sum(inputs[i]*inputs[k-i]*(1 if 2*i==k else 2) for i in range(k//2+1))%modulus
                pickle.dump(int(word),stream,protocol=5)
                coeff=project(word,width,indices)
                assert (int(as_int(coeff,width))-int(word))%modulus==0
                yield coeff
        sq=name+"Square"
        word_file=folder/(kind+factor+"Squares.bin")
        partial=word_file.with_suffix(".building")
        with partial.open("wb") as stream:
            rows(sq,width,square_rows(stream))
        partial.replace(word_file)
        square_checks(name,K,width*stride*(L+1))
        print(name, "source and",K+1,"square rows",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("tile")
    p.add_argument("kind",choices=["Signed","MajorJet","LowerNorm","UpperNorm","Mass"])
    args=p.parse_args()
    if not args.tile.isidentifier() or not args.tile.isascii():p.error("invalid tile")
    emit(args.tile,args.kind)
